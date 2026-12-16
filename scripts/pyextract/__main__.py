"""``python -m scripts.pyextract``: translate ``src/`` into ``spec/PyExtracted/``.

    uv run python -m scripts.pyextract              # all of src/
    uv run python -m scripts.pyextract logic.tiers  # some modules (and only what they reach)
    uv run python -m scripts.pyextract --check      # fail if the committed Lean is stale

Writes one Lean file per Python module (an import cycle becomes one file), ``manifest.json``
(every function: translated or the reason it is not, its signature, its source hash) and
``spec/EXTRACTION-STATUS.md``: the blockers ranked by how many functions each one keeps out.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys
import traceback
from pathlib import Path
from typing import Any

from .frontend import ROOT, SRC, load
from .instances import INSTANCE, build_instances
from .lean import (
    FnResult,
    FnTranslator,
    Translator,
    TypeResult,
    Unsupported,
    _owner,
    lean_name,
    lean_str,
)

OUT = ROOT / "spec" / "PyExtracted"
STATUS = ROOT / "spec" / "EXTRACTION-STATUS.md"


def translate_const(tr: Translator, full: str) -> FnResult:
    stmt, var = tr.consts[full]
    mod = tr.func_module[full]
    res = FnResult(full, mod, stmt.line, stmt.end_line or stmt.line, False, kind="const")
    saved, tr.uses = tr.uses, res.uses_types
    try:
        if var.type is None:
            raise Unsupported("untyped-const", full)
        ft = FnTranslator(tr, None, res)  # type: ignore[arg-type]
        ft.assigned = set()
        ft.const_name = full  # type: ignore[attr-defined]
        lt = tr.ty(var.type, full)
        res.ret = lt
        if ft.is_ext_const(var):
            # An outside object made at import (`re.compile(...)`): readers see a handle.
            res.kind = "outside-global"
            res.lean = ""
            res.ok = True
            return res
        if full in tr.mutated_consts:
            # A module container some function changes (a registry filled at import): module
            # state, not a constant; readers see its value now, from the world's globals.
            res.kind = "global"
            res.state = True
            res.lean = ""
            res.ok = True
            tr.env_consts.add(full)
            return res
        t = ft.expr_as(stmt.rvalue, lt)
        if t.mon:
            # Computed at import by outside calls: an input, read from the world's globals.
            res.kind = "global"
            res.lean = ""
            res.ok = True
            tr.env_consts.add(full)
            return res
        res.lean = f"def {lean_name(full)} : {lt.lean()} :=\n  {t.code}\n"
        res.ok = True
    except Unsupported as e:
        res.reason = str(e)
        res.reason_key = e.key
    except Exception as e:  # noqa: BLE001 - a translator bug must not stop the run
        res.reason = f"translator-error: {type(e).__name__}: {e}"
        res.reason_key = "translator-error"
    finally:
        tr.uses = saved
    return res


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="pyextract")
    ap.add_argument("modules", nargs="*")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--out", default=str(OUT))
    args = ap.parse_args(argv)

    # Full Python is desugared into the core first (spec/CORE.md); mypy types the result.
    from .desugar import OUT as DESUGARED
    from .desugar import spans, write_tree
    write_tree()
    prog = load(args.modules or None, DESUGARED)
    tr = Translator(prog)
    wanted_mods = set(prog.trees)

    items: dict[str, FnResult] = {}
    for full in sorted(tr.consts):
        if tr.func_module[full] in wanted_mods:
            items[full] = translate_const(tr, full)
    # Translated again while the set of shared container fields grows (lean.py, shared_fields): a
    # field one function holds an alias to changes how every function touching it is translated.
    first = True
    while first or tr.shared_grew:
        first, tr.shared_grew = False, False
        for done in [k for k in tr.fn_results if k in tr.funcs]:
            tr.fn_results.pop(done)
        for full in sorted(tr.funcs):
            if tr.func_module[full] not in wanted_mods:
                continue
            f = tr.funcs[full]
            if _owner(f) is not None and f.info.fullname in tr.classes and \
                    any(b.fullname == "typing.Protocol" for b in f.info.mro) and f.is_trivial_body:
                continue
            try:
                items[full] = tr.translate_function(full)
            except Exception as e:  # noqa: BLE001
                if os.environ.get("PYEXTRACT_TRACE"):
                    traceback.print_exc()
                r = FnResult(full, tr.func_module[full], f.line, f.end_line or f.line, False,
                             reason=f"translator-error: {type(e).__name__}: {e}", reason_key="translator-error")
                items[full] = r
                tr.fn_results[full] = r


    # Line ranges and source hashes from the original `src/`: the translation reads the desugared
    # tree, but every definition is reported, checked and linked where it is written.
    import hashlib

    orig_text = {m: p.read_text(encoding="utf-8") for m, p in prog.originals.items()}
    orig_spans = {m: spans(t) for m, t in orig_text.items()}
    import re as _re

    from .desugar import load_linemap

    linemap = load_linemap()
    for r in items.values():
        rel = str(prog.originals[r.module].relative_to(SRC)) if r.module in prog.originals else ""
        lm = linemap.get(rel)
        if lm and r.reason:
            r.reason = _re.sub(r"line (\d+)", lambda m, lm=lm: f"line {lm.get(int(m.group(1)), int(m.group(1)))}", r.reason)
    for full, r in items.items():
        sp = orig_spans.get(r.module, {}).get(full[len(r.module) + 1:])
        if sp is not None:
            r.line, r.end_line = sp
            body = "\n".join(orig_text[r.module].splitlines()[sp[0] - 1: sp[1]])
            if r.source_sha:
                r.source_sha = hashlib.sha256(body.encode()).hexdigest()[:16]

    types: dict[str, TypeResult] = {}
    for full in sorted(tr.classes):
        if tr.func_module[full] in wanted_mods:
            types[full] = tr.translate_type(full)
    for full, tres in list(tr.type_results.items()):
        types.setdefault(full, tres)

    # Closure: a function is in only if everything it calls, every type it uses and every class
    # instance it calls through is in (an instance needs its class's dunders, so this alternates).
    changed = True
    while changed:
        changed = False
        insts = build_instances(tr, items, types)
        for r in items.values():
            if r.ok and r.uses_instances - set(insts):
                c = sorted(r.uses_instances - set(insts))[0]
                r.ok = False
                r.reason = f"calls through {c}'s Py.PyObject instance, which is not generated"
                r.reason_key = "instance-blocked"
                r.blocker = c  # type: ignore[attr-defined]
                changed = True
        for r in items.values():
            if not r.ok:
                continue
            for c in sorted(r.calls):
                if c not in items or not items[c].ok:
                    r.ok = False
                    why = "not in the extracted set" if c not in items else items[c].reason_key
                    r.reason = f"calls {c} ({why})"
                    r.reason_key = "calls-blocked"
                    r.blocker = c  # type: ignore[attr-defined]
                    changed = True
                    break
            if r.ok:
                for u in sorted(r.uses_types):
                    if u not in types or not types[u].ok:
                        r.ok = False
                        r.reason = f"uses type {u}"
                        r.reason_key = "type-blocked"
                        r.blocker = u  # type: ignore[attr-defined]
                        changed = True
                        break
        for t in types.values():
            if t.ok:
                for u in sorted(t.uses_types):
                    if u not in types or not types[u].ok:
                        t.ok = False
                        t.reason = f"field type {u}"
                        t.reason_key = "type-blocked"
                        changed = True

    # The function table: a function that calls a callable value takes it, and so does every
    # function that calls one of those (Builtins.lean, Py.Funcs).
    changed = True
    while changed:
        changed = False
        for r in items.values():
            if r.ok and not r.needs_funcs and any(items[c].needs_funcs for c in r.calls if c in items):
                r.needs_funcs = True
                changed = True
    for full, r in items.items():
        if r.ok and r.needs_funcs:
            r.lean = r.lean.replace(f"def {lean_name(full)} ", f"def {lean_name(full)} [Py.Funcs] ", 1)

    insts = build_instances(tr, items, types)
    files = emit(tr, items, types, insts)
    files.update(emit_funcs(items))
    lean_file = {}
    for path, text in files.items():
        for full, r in items.items():
            if r.ok and f"def {lean_name(full)} " in text:
                lean_file[full] = f"spec/PyExtracted/{path}"
    files.update(emit_harness(items, insts))
    manifest = build_manifest(items, types, files, lean_file)
    manifest["instances"] = sorted(insts)
    status = build_status(items, types)

    # Everything goes under --out (the status file too, unless it is the default): a partial run
    # into another directory leaves spec/ alone.
    out = Path(args.out).resolve()
    status_path = STATUS if out == OUT.resolve() else out / "EXTRACTION-STATUS.md"
    if args.check:
        stale = []
        for path, text in files.items():
            p = out / path
            if not p.exists() or p.read_text() != text:
                stale.append(path)
        old = json.loads((out / "manifest.json").read_text()) if (out / "manifest.json").exists() else None
        if old != json.loads(json.dumps(manifest)):
            stale.append("manifest.json")
        if stale:
            print("pyextract: stale (rerun `uv run python -m scripts.pyextract`):", *stale[:20], sep="\n  ")
            return 1
        print("pyextract: up to date")
        return 0

    out.mkdir(parents=True, exist_ok=True)
    keep = {"Prelude.lean", "Unicode.lean", "Object.lean", "Builtins.lean"}  # hand-written: the runtime
    for p in out.rglob("*.lean"):
        rel = str(p.relative_to(out))
        if rel not in files and rel not in keep:
            p.unlink()
    for path, text in files.items():
        p = out / path
        p.parent.mkdir(parents=True, exist_ok=True)
        if not p.exists() or p.read_text() != text:
            p.write_text(text)
    (out / "manifest.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    status_path.write_text(status)
    ok = sum(1 for r in items.values() if r.ok)
    print(f"pyextract: {ok}/{len(items)} definitions translated "
          f"({sum(1 for t in types.values() if t.ok)}/{len(types)} types); see {status_path}")
    return 0


# --------------------------------------------------------------------------- emission

def emit(tr: Translator, items: dict[str, FnResult], types: dict[str, TypeResult],
         insts: dict[str, tuple[str, set[str]]] | None = None) -> dict[str, str]:
    """Group declarations into files by module, merging import cycles, in dependency order."""
    decl_mod: dict[str, str] = {}
    deps: dict[str, set[str]] = {}
    for full, r in items.items():
        if r.ok:
            decl_mod[full] = r.module
            deps[full] = set(r.calls) | set(r.uses_types) | {u + INSTANCE for u in r.uses_instances}
    for full, t in types.items():
        if t.ok:
            decl_mod[full] = t.module
            deps[full] = set(t.uses_types)
    inst_code: dict[str, str] = {}
    for full, (code, ds) in (insts or {}).items():
        key = full + INSTANCE
        decl_mod[key] = types[full].module
        deps[key] = set(ds)
        inst_code[key] = code

    mod_deps: dict[str, set[str]] = collections.defaultdict(set)
    for d, ds in deps.items():
        for x in ds:
            if x in decl_mod and decl_mod[x] != decl_mod[d]:
                mod_deps[decl_mod[d]].add(decl_mod[x])
    mods = sorted(set(decl_mod.values()))
    comp = scc(mods, mod_deps)
    group_of = {m: min(c) for c in comp for m in c}
    groups: dict[str, list[str]] = collections.defaultdict(list)
    for d, m in decl_mod.items():
        groups[group_of[m]].append(d)

    files: dict[str, str] = {}
    for g, decls in sorted(groups.items()):
        imports = sorted({group_of[decl_mod[x]] for d in decls for x in deps[d]
                          if x in decl_mod and group_of[decl_mod[x]] != g})
        dset = set(decls)
        dcomp = scc(sorted(decls), {d: deps[d] & dset for d in decls})
        order = topo_sccs(dcomp, {d: deps[d] & dset for d in decls})
        units: list[tuple[list[str], str]] = []  # each SCC of declarations and its Lean text
        for c in order:
            body: list[str] = []
            if len(c) == 1 and c[0] in types:
                units.append((c, types[c[0]].lean))
                continue
            if len(c) == 1 and c[0] in inst_code:
                units.append((c, inst_code[c[0]]))
                continue
            fns = [items[d] for d in c]
            recursive = len(c) > 1 or c[0] in deps[c[0]]
            if any(d in types for d in c):
                for d in c:
                    if d in types:
                        types[d].ok = False
                        types[d].reason = "recursive type"
                continue
            if recursive and any(r.gen_loop for r in fns):
                # A loop over a generator in the group: `partial def` (see FnResult.gen_loop).
                body.append("mutual\n" if len(c) > 1 else "")
                for r in fns:
                    body.append(_partial(r.lean))
                if len(c) > 1:
                    body.append("end\n")
            elif recursive:
                body.append("mutual\n" if len(c) > 1 else "")
                for r in fns:
                    body.append(r.lean.rstrip("\n") + "\npartial_fixpoint\n")
                if len(c) > 1:
                    body.append("end\n")
            else:
                body.append(fns[0].lean)
            units.append((c, "\n".join(body)))
        modules_line = f"-- {', '.join(sorted(m for m in mods if group_of[m] == g))}"
        base = module_file(g)
        if sum(t.count("\n") for _, t in units) <= SPLIT_LINES:
            files[base.replace(".", "/") + ".lean"] = _lean_file(imports, [t for _, t in units], modules_line)
            continue
        # A large group (an import cycle of many modules) in parts: each SCC at its dependency level
        # (one past the deepest it needs), each level cut into parts of about SPLIT_LINES lines.
        # Parts of a level need nothing of each other, so they compile side by side; each imports
        # just the parts (and other groups) its declarations need, so a change rebuilds what
        # depends on it. The group's own file imports every part: what others import stays.
        unit_of = {d: i for i, (c, _) in enumerate(units) for d in c}
        level: list[int] = []
        for c, _ in units:
            below = [level[unit_of[x]] for d in c for x in deps[d] if x in unit_of and unit_of[x] < len(level)]
            level.append(1 + max(below, default=-1))
        parts: list[list[int]] = []
        for lv in sorted(set(level)):
            cur: list[int] = []
            size = 0
            for i in (i for i in range(len(units)) if level[i] == lv):
                n = units[i][1].count("\n")
                if cur and size + n > PART_LINES:
                    parts.append(cur)
                    cur, size = [], 0
                cur.append(i)
                size += n
            if cur:
                parts.append(cur)
        part_of = {i: k for k, us in enumerate(parts) for i in us}
        names = [f"{base}.Part{k:02d}" for k in range(len(parts))]
        for k, us in enumerate(parts):
            ds = [d for i in us for d in units[i][0]]
            ext = sorted({group_of[decl_mod[x]] for d in ds for x in deps[d]
                          if x in decl_mod and group_of[decl_mod[x]] != g})
            own = sorted({names[part_of[unit_of[x]]] for d in ds for x in deps[d]
                          if x in unit_of and part_of[unit_of[x]] != k})
            files[names[k].replace(".", "/") + ".lean"] = _lean_file(
                [module_file(e) for e in ext] + own, [units[i][1] for i in us], modules_line, raw=True)
        files[base.replace(".", "/") + ".lean"] = (
            "/- Generated by `scripts/pyextract` — an import cycle's modules, in parts. -/\n"
            + "".join(f"import PyExtracted.{n}\n" for n in names) + f"\n{modules_line}\n")
    # A module merged into another's file (an import cycle) keeps a file of its own name, which
    # imports the merged one: what proofs and other files name stays stable as cycles come and go.
    for m in mods:
        g = group_of[m]
        if g != m:
            files[module_file(m).replace(".", "/") + ".lean"] = (
                f"/- Generated by `scripts/pyextract` — `{m}` is in `{g}`'s file (an import cycle). -/\n"
                f"import PyExtracted.{module_file(g)}\n")
    root = ["/- Generated by `scripts/pyextract` — every extracted module. -/"]
    root += [f"import PyExtracted.{module_file(g)}" for g in sorted(groups)]
    files["All.lean"] = "\n".join(root) + "\n"
    return files


#: The builtin `Py.PyObject` instances the tests check against CPython: test name -> Lean type.
DATA_MODEL_TYPES = {"str": "String", "int": "Int", "bool": "Bool", "float": "Float",
                    "list_int": "(List Int)", "list_str": "(List String)", "opt_str": "(Option String)",
                    "pair": "(Int × String)", "list_opt_int": "(List (Option Int))",
                    "dict_str_int": "(Py.Dict String Int)"}
#: Dunder -> arity.
DATA_MODEL_OPS = {"repr": 1, "str": 1, "bool": 1, "len": 1, "eq": 2, "lt": 2}


#: A generated file past this many lines is cut into parts (emit, emit_funcs, emit_harness): one
#: file per part keeps each compile small and lets the parts build side by side.
SPLIT_LINES = 1500
#: The size of each part a split file is cut into (lines): small, so a level's parts build side by
#: side and a change rebuilds only the parts that import its own.
PART_LINES = int(os.environ.get("PYEXTRACT_PART_LINES", "200"))


def _lean_file(imports: list[str], bodies: list[str], modules_line: str, raw: bool = False) -> str:
    """A generated file of extracted declarations: the runtime, its imports, the declarations.
    `imports` are group names (their module_file), or (`raw`) module names under PyExtracted."""
    header = ["/- Generated by `scripts/pyextract` from `src/` — do not edit. -/",
              "import PyExtracted.Prelude", "import PyExtracted.Object", "import PyExtracted.Builtins"]
    header += [f"import PyExtracted.{i if raw else module_file(i)}" for i in imports]
    header += ["", "set_option linter.unusedVariables false", "set_option maxRecDepth 4096", "", modules_line, ""]
    return "\n".join(header) + "\n".join(bodies)


def _some_arm(arm: str) -> str:
    """`  | "f" => e` as `  | "f" => some (e)`: one arm of a part that answers whether it has `f`."""
    head, expr = arm.split(" => ", 1)
    return f"{head} => some ({expr})"


def _chunked(name: str, arms: list[str], fallback: str, size: int = 250) -> list[str]:
    """`name0`, `name1`, …: one `match` each of at most `size` arms (one with every arm is too much
    for Lean's compiler), each falling through to the next and the last to `fallback`."""
    parts = [arms[i:i + size] for i in range(0, len(arms), size)] or [[]]
    out: list[str] = []
    # The last first: Lean needs each defined before the one that falls through to it.
    for i, part in reversed(list(enumerate(parts))):
        nxt = f"{name}{i + 1} fn args oracle heap globals" if i + 1 < len(parts) else fallback
        out += [f"def {name}{i} (fn : String) (args : Array Json) (oracle : List Py.Answer) "
                   "(heap : List Py.Obj)",
                   "    (globals : List (String × Py.Value)) :",
                   "    Except String Json :=",
                   "  match fn with",
                   *part,
                   f"  | _ => {nxt}",
                   ""]
    return out


def data_model_arms() -> list[str]:
    """``obj.<op>.<type>``: one dunder of one builtin instance, for tests/model/test_extracted.py."""
    calls = {"repr": "Py.__repr__", "str": "Py.__str__", "bool": "Py.__bool__", "len": "Py.len",
             "eq": "Py.__eq__", "lt": "Py.__lt__"}
    arms = []
    for t, lt in DATA_MODEL_TYPES.items():
        for op, n in DATA_MODEL_OPS.items():
            binds = "; ".join(f"let a{i} ← arg (α := {lt}) args {i}" for i in range(n))
            call = calls[op] + "".join(f" a{i}" for i in range(n))
            arms.append(f'  | "obj.{op}.{t}" => do {binds}; pure (runM ({call}) oracle heap globals)')
    return arms


def class_model_arms(classes: list[str]) -> list[str]:
    """``obj.<op>.<class>``: the generated instance of a ``src/`` class, one dunder at a time."""
    calls = {"repr": "Py.__repr__", "str": "Py.__str__", "bool": "Py.__bool__", "len": "Py.len",
             "eq": "Py.__eq__"}
    arms = []
    for full in classes:
        for op, call in calls.items():
            n = 2 if op == "eq" else 1
            binds = "; ".join(f"let a{i} ← arg (α := {lean_name(full)}) args {i}" for i in range(n))
            args = "".join(f" a{i}" for i in range(n))
            arms.append(f'  | "obj.{op}.{full}" => do {binds}; pure (runM ({call}{args}) oracle heap globals)')
    return arms


def _decode_arg(i: int, t: Any) -> str:
    """A table call's argument `i` as the parameter's type. A container parameter held by value
    reads a heap container it is given (a reference the caller holds) as what it holds now."""
    a = f"(args.getD {i} Py.Value.none)"
    if t.kind in ("list", "dict", "opt", "tuple"):
        a = f"(← Py.deref {a})"
    return f"let a{i} ← (Py.fromValue {a} : Py.M {t.lean()})"


def _partial(lean: str) -> str:
    """The function's own `def` (after any lifted ones before it) as a `partial def`."""
    lines = lean.rstrip("\n").split("\n")
    for i in range(len(lines) - 1, -1, -1):
        if lines[i].startswith("def "):
            lines[i] = "partial " + lines[i]
            break
    return "\n".join(lines) + "\n"


def emit_funcs(items: dict[str, FnResult], size: int = 40) -> dict[str, str]:
    """The function table (Builtins.lean, Py.Funcs): every translated function by its qualified
    name, its arguments decoded from values and its result encoded; the wrong number of arguments
    is CPython's TypeError. One `partial def` per chunk of arms, mutually recursive (a table entry
    may itself call through the table)."""
    arms = []
    specs: list[str] = []
    # Only functions some translated code names as a value can be called through the table.
    wanted = {f for r in items.values() if r.ok for f in r.fn_values}
    for full, r in sorted(items.items()):
        if full not in wanted:
            continue
        if not r.ok or r.kind in ("global", "outside-global", "const") or r.generator or \
                r.ret is None or not r.lean.lstrip().startswith("def "):
            continue
        if (r.varargs or r.varkw or r.kwonly) and r.param_spec is None:
            continue  # (called only bound by its parameters, which need their defaults as values)
        if r.param_spec is not None:
            specs.append(f'  | "{full}" => some ({lean_str(full[len(r.module) + 1:])}, {r.param_spec})')
        n = len(r.params)
        decode = "; ".join(_decode_arg(i, t)
                           for i, (_, t) in enumerate(r.params))
        call = lean_name(full) + "".join(f" a{i}" for i in range(n))
        body = (decode + "; " if decode else "") + f"let __r ← {call}; pure (Py.toValue __r)"
        arms.append(f'  | "{full}" => if args.length != {n} then '
                    f'Py.builtinRaise "TypeError" "{full.rsplit(".", 1)[-1]}() takes {n} arguments" '
                    f"else do {body}")
    for _full, r in sorted(items.items()):
        if not r.ok:
            continue
        for lname, ptys, _ret in r.lifted:
            n = len(ptys)
            decode = "; ".join(_decode_arg(i, t)
                               for i, t in enumerate(ptys))
            call = lname + "".join(f" a{i}" for i in range(n))
            body = (decode + "; " if decode else "") + f"let __r ← {call}; pure (Py.toValue __r)"
            arms.append(f'  | "{lname}" => if args.length != {n} then '
                        f'Py.builtinRaise "TypeError" "<lambda>() takes {n} arguments" else do {body}')
            if lname in r.lifted_specs:
                q, spec = r.lifted_specs[lname]
                specs.append(f'  | "{lname}" => some ({lean_str(q)}, {spec})')
    # Generator objects (Py.newGenObj): each such generator function's generator, by name.
    gen_arms = []
    wanted_gen = {f for r in items.values() if r.ok for f in r.gen_values}
    for full, r in sorted(items.items()):
        if full not in wanted_gen or not r.ok or not r.generator:
            continue
        n = len(r.params)
        decode = "; ".join(_decode_arg(i, t)
                           for i, (_, t) in enumerate(r.params))
        call = lean_name(full) + "".join(f" a{i}" for i in range(n))
        g = f"(Py.GenR.map Py.toValue Py.toValue ({call}))" if r.generator_returns else \
            f"(Py.Gen.toGenR (Py.Gen.map Py.toValue ({call})))"
        gen_arms.append(f'  | "{full}" => if args.length != {n} then none else some ⟨fun k b => do '
                        f'{decode + "; " if decode else ""}{g}.run k b⟩')
    # The arms in parts, a file each: a part answers a name it has (`some`), given the table as
    # `F` for the calls its functions make through it, so the parts need nothing of each other and
    # build side by side. Funcs.lean ties the knot: `call0` asks each part in turn.
    parts = [arms[i:i + size] for i in range(0, len(arms), size)] or [[]]
    files: dict[str, str] = {}
    for i, part in enumerate(parts):
        files[f"Table/Call{i:02d}.lean"] = "\n".join([
            "/- Generated by `scripts/pyextract` — part of the function table (Funcs.lean). -/",
            "import PyExtracted.All", "", "set_option maxHeartbeats 0", "", "namespace Py.Table", "",
            f"def part{i:02d} (F : Py.Funcs) (n : String) (args : List Py.Value) : Option (Py.M Py.Value) :=",
            "  letI : Py.Funcs := F", "  match n with", *(_some_arm(a) for a in part), "  | _ => none", "",
            "end Py.Table", ""])
    out = ["/- Generated by `scripts/pyextract` — the function table: every translated function by name. -/",
           "import PyExtracted.All", *(f"import PyExtracted.Table.Call{i:02d}" for i in range(len(parts))), "",
           "set_option maxHeartbeats 0", "", "namespace Py.Table", "",
           "/-- Each table function's parameters, for binding a call by Python's rules (Py.bindArgs). -/",
           "def params (n : String) : Option (String × List Py.Param) :=", "  match n with", *specs, "  | _ => none", "",
           "mutual",
           "partial def call0 (n : String) (args : List Py.Value) : Py.M Py.Value :=",
           "  let F : Py.Funcs := ⟨call0, params, gen0⟩",
           "  match [" + ", ".join(f"part{i:02d}" for i in range(len(parts))) + "].findSome? (fun p => p F n args) with",
           "  | some m => m",
           '  | none => Py.builtinRaise "TypeError" s!"\'{n}\' is not a function this model can call"', "",
           "partial def gen0 (n : String) (args : List Py.Value) : Option (Py.GenR Py.Value Py.Value) :=",
           "  letI : Py.Funcs := ⟨call0, params, gen0⟩",
           "  match n with", *gen_arms, "  | _ => none", "",
           "end", "", "end Py.Table", "", "instance : Py.Funcs := ⟨Py.Table.call0, Py.Table.params, Py.Table.gen0⟩", ""]
    files["Funcs.lean"] = "\n".join(out)
    return files


def emit_harness(items: dict[str, FnResult], insts: dict[str, Any] | None = None,
                 size: int = 150) -> dict[str, str]:
    """``py-extracted``: JSON lines in, the extracted function's result (or raise) out."""
    arms = []
    for full, r in sorted(items.items()):
        if not r.ok or r.kind in ("global", "outside-global"):
            continue
        if not r.params and ":= do" not in r.lean and not r.generator:
            arms.append(f'  | "{full}" => pure (Json.mkObj [("ok", Lean.toJson {lean_name(full)}), ("trace", Json.arr #[])])')
            continue
        binds = "; ".join(f"let a{i} ← arg args {i}" for i in range(len(r.params)))
        call = lean_name(full) + "".join(f" a{i}" for i in range(len(r.params)))
        if r.ret is not None and r.ret.kind == "iter" and not r.generator:
            # An iterator returned: its items, taken to the end (as the tests take Python's).
            el = r.ret.args[0].lean()
            call = (f"(do let __v ← {call}; let __g := Py.Value.iterGen __v; "
                    f"Py.Gen.toList (Py.Gen.take 100 (Py.Gen.mapM (fun __x => (Py.fromValue __x : Py.M {el})) __g)))")
        elif r.ret is not None and (r.ret.kind == "cref" or (r.ret.kind == "list" and r.ret.args and
                                                             r.ret.args[0].kind == "cref")):
            # References returned (alias_returns): what they hold, as the declared type (as Python's
            # result is compared).
            inner = r.ret.args[0] if r.ret.kind == "cref" else r.ret.args[0].args[0]
            ty = f"(Option {inner.lean()})" if r.ret.kind == "cref" and r.ret.pyname == "opt" else \
                inner.lean() if r.ret.kind == "cref" else f"(List {inner.lean()})"
            call = f"(do let __v ← {call}; let __d ← Py.deref (Py.toValue __v); (Py.fromValue __d : Py.M {ty}))"
        elif r.generator and r.generator_returns:
            # Run to its end: the items it yields, then the value it returns.
            call = f"Py.GenR.toListR ({call})"
        elif r.generator:
            call = f"Py.Gen.toList ({call})"  # a generator, run to its end: the items it yields
        arms.append(f'  | "{full}" => do {binds + "; " if binds else ""}pure (runM ({call}) oracle heap globals)')
    base = [
        "/- Generated by `scripts/pyextract` — the differential-test entry point's helpers. -/",
        "import PyExtracted.All",
        "import PyExtracted.Funcs",
        "import PyExtracted.Object",
        "",
        "open Lean",
        "",
        "namespace Py.Harness",
        "",
        "/-- Run against the replayed answers; report the result and every outside call made. -/",
        "def runM {α} [ToJson α] (m : Py.M α) (oracle : List Py.Answer) (heap : List Py.Obj)",
        "    (globals : List (String × Py.Value)) : Json :=",
        "  match Py.run m { oracle := oracle, heap := heap.toArray, globals := globals } with",
        '  | none => Json.mkObj [("diverge", true)]',
        "  | some (r, w) =>",
        '    let trace := ("trace", Json.arr (w.trace.map toJson))',
        '    let heap := ("heap", Json.arr (w.heap.map toJson))',
        '    let cast := ("cast_failed", toJson w.castFailed)',
        '    let castWhat := ("cast_what", toJson w.castWhat)',
        '    let globs := ("globals", Json.mkObj (w.globals.map fun (n, v) => (n, toJson v)))',
        "    match r with",
        '    | .ok v => Json.mkObj [("ok", toJson v), trace, heap, cast, castWhat, globs]',
        '    | .error e => Json.mkObj [("raise", e.cls), ("msg", e.msg), trace, heap, cast, castWhat, globs]',
        "",
        "def arg {α} [FromJson α] (args : Array Json) (i : Nat) : Except String α :=",
        "  fromJson? (args.getD i Json.null)",
        "",
        "end Py.Harness",
        "",
    ]
    files = {"Harness/Base.lean": "\n".join(base)}
    # The functions' arms in parts, a file each, answering a name they have (`some`): the parts
    # need nothing of each other and build side by side; Main asks each in turn.
    parts = [arms[i:i + size] for i in range(0, len(arms), size)] or [[]]
    for i, part in enumerate(parts):
        files[f"Harness/Dispatch{i:02d}.lean"] = "\n".join([
            "/- Generated by `scripts/pyextract` — part of the differential-test entry point (Main.lean). -/",
            "import PyExtracted.Harness.Base", "", "open Lean", "", "namespace Py.Harness", "",
            f"def part{i:02d} (fn : String) (args : Array Json) (oracle : List Py.Answer) (heap : List Py.Obj)",
            "    (globals : List (String × Py.Value)) : Option (Except String Json) :=",
            "  match fn with", *(_some_arm(a) for a in part), "  | _ => none", "",
            "end Py.Harness", ""])
    names = ", ".join(f"part{i:02d}" for i in range(len(parts)))
    files["Main.lean"] = "\n".join([
        "/- Generated by `scripts/pyextract` — the differential-test entry point. -/",
        "import PyExtracted.Harness.Base",
        *(f"import PyExtracted.Harness.Dispatch{i:02d}" for i in range(len(parts))),
        "",
        "open Lean",
        "",
        "namespace Py.Harness",
        "",
        "/-- The builtin `Py.PyObject` instances, one dunder at a time. -/",
        *_chunked("dispatchObj", [*data_model_arms(), *class_model_arms(sorted(insts or {}))],
                  'throw s!"unknown function {fn}"'),
        "def dispatch0 (fn : String) (args : Array Json) (oracle : List Py.Answer) (heap : List Py.Obj)",
        "    (globals : List (String × Py.Value)) : Except String Json :=",
        f"  match [{names}].findSome? (fun p => p fn args oracle heap globals) with",
        "  | some r => r",
        "  | none => dispatchObj0 fn args oracle heap globals",
        "",
        "partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do",
        "  let line ← stdin.getLine",
        "  if line.isEmpty then return",
        "  let out : Json := match Json.parse line with",
        '    | .error e => Json.mkObj [("error", e)]',
        "    | .ok j =>",
        '      let oracle : List Py.Answer := (j.getObjValAs? (List Py.Answer) "oracle").toOption.getD []',
        '      match j.getObjValAs? String "fn", j.getObjValAs? (Array Json) "args" with',
        "      | .ok fn, .ok args =>",
        '        let heap : List Py.Obj := (j.getObjValAs? (List Py.Obj) "heap").toOption.getD []',
        '        let globals : List (String × Py.Value) :=',
        '          (j.getObjValAs? (List (String × Py.Value)) "globals").toOption.getD []',
        "        match dispatch0 fn args oracle heap globals with",
        "        | .ok r => r",
        '        | .error e => Json.mkObj [("error", e)]',
        '      | _, _ => Json.mkObj [("error", "expected {fn, args}")]',
        "  stdout.putStrLn out.compress",
        "  stdout.flush",
        "  loop stdin stdout",
        "",
        "end Py.Harness",
        "",
        "def main : IO Unit := do",
        "  Py.Harness.loop (← IO.getStdin) (← IO.getStdout)",
        "",
    ])
    return files


def module_file(mod: str) -> str:
    return "Src." + ".".join(p.capitalize() if p[0] != "_" else "U" + p for p in mod.split("."))


def scc(nodes: list[str], edges: dict[str, set[str]]) -> list[list[str]]:
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    on: set[str] = set()
    out: list[list[str]] = []
    counter = [0]
    sys.setrecursionlimit(100000)

    def strong(v: str) -> None:
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for w in sorted(edges.get(v, ())):
            if w not in index:
                if w in edges or w in nodes:
                    strong(w)
                    low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            out.append(sorted(comp))

    for v in nodes:
        if v not in index:
            strong(v)
    return out


def topo_sccs(comps: list[list[str]], edges: dict[str, set[str]]) -> list[list[str]]:
    # Tarjan emits SCCs in reverse topological order of the condensation: dependencies first.
    return comps


# --------------------------------------------------------------------------- reports

def build_manifest(items: dict[str, FnResult], types: dict[str, TypeResult], files: dict[str, str],
                   lean_file: dict[str, str] | None = None) -> dict:
    fns = {}
    table_fns = {f for r in items.values() if r.ok for f in r.fn_values if f in items and items[f].ok}
    for full, r in sorted(items.items()):
        e: dict = {"module": r.module, "line": r.line, "end_line": r.end_line, "ok": r.ok}
        if r.ok:
            e["lean"] = lean_name(full)
            if lean_file and full in lean_file:
                e["lean_file"] = lean_file[full]
            e["params"] = [[n, t.json()] for n, t in r.params]
            e["ret"] = r.ret.json() if r.ret else None
            e["source_sha"] = r.source_sha
            flagged = sorted(set(re.findall(r'castError "((?:[^"\\]|\\.)*)"', r.lean or "")))
            if flagged:
                e["flags"] = flagged  # steps reached here that the model flags as not modelled
            if r.partial_loop:
                e["while_loop"] = True
            if r.generator:
                e["generator"] = True
            if r.generator_returns:
                e["generator_returns"] = True
            if r.ret is not None and r.ret.kind == "iter" and not r.generator:
                e["iterator"] = True
            if r.state:
                e["state"] = True
            if r.stub:
                e["stub"] = True
            if r.is_method_of:
                e["method_of"] = r.is_method_of
            e["kind"] = r.kind
            calls = set(r.calls)
            if r.needs_funcs:
                # A call through the table may reach any function named as a value: the tests
                # give the globals and stand-ins those need too.
                calls |= table_fns
            if calls:
                e["calls"] = sorted(calls)
            if r.ext:
                e["ext"] = r.ext
            if r.ext_globals:
                e["ext_globals"] = r.ext_globals
            if r.globals_read:
                e["globals"] = sorted(r.globals_read)
            if r.globals_written:
                e["globals_written"] = sorted(r.globals_written)
            if r.kwonly:
                e["kwonly"] = r.kwonly
            if r.varargs:
                e["varargs"] = r.varargs
            if r.varkw:
                e["varkw"] = r.varkw
            if r.inout:
                e["inout"] = r.inout
            if r.returns_self:
                e["returns_self"] = True
        else:
            e["reason"] = r.reason
            e["reason_key"] = r.reason_key
            if getattr(r, "blocker", None):
                e["blocked_by"] = r.blocker
        fns[full] = e
    tys = {}
    for full, t in sorted(types.items()):
        e = {"module": t.module, "ok": t.ok, "kind": t.kind}
        if t.ok:
            e["lean"] = lean_name(full)
            if t.kind == "enum":
                e["members"] = [[k, v] for k, v in t.enum_members]
            else:
                e["fields"] = [[k, ft.json()] for k, ft in t.fields]
        else:
            e["reason"] = t.reason
        tys[full] = e
    return {"functions": fns, "types": tys}


def build_status(items: dict[str, FnResult], types: dict[str, TypeResult]) -> str:
    total = len(items)
    ok = sum(1 for r in items.values() if r.ok)
    direct = collections.Counter(r.reason_key for r in items.values() if not r.ok and r.reason_key not in
                                 ("calls-blocked", "type-blocked"))
    # How many functions each root blocker keeps out, through the call graph.
    root_of: dict[str, str] = {}

    def root(full: str, seen: set[str]) -> str:
        if full in root_of:
            return root_of[full]
        r = items.get(full)
        if r is None:
            return "not-extracted:" + full
        if r.ok:
            return ""
        if r.reason_key in ("calls-blocked", "type-blocked"):
            b = getattr(r, "blocker", "")
            if b in seen:
                return "cycle"
            if b in items:
                k = root(b, seen | {full})
            elif b in types:
                k = "type:" + (types[b].reason_key or "blocked")
            else:
                k = "not-extracted:" + b
        else:
            k = r.reason_key
        root_of[full] = k
        return k

    transitive = collections.Counter(root(f, set()) for f, r in items.items() if not r.ok)
    by_mod = collections.defaultdict(lambda: [0, 0])
    for r in items.values():
        by_mod[r.module][1] += 1
        if r.ok:
            by_mod[r.module][0] += 1
    lines = ["# Python → Lean extraction status", "",
             "Generated by `uv run python -m scripts.pyextract`; see `spec/EXTRACTION.md` for the design.", "",
             f"**{ok} / {total}** definitions (functions, methods, module constants) translate mechanically; "
             f"**{sum(1 for t in types.values() if t.ok)} / {len(types)}** classes.", "",
             "## What blocks the rest", ""]
    if transitive:
        lines += ["Each untranslated definition is charged to the root construct that keeps it out (following "
                  "calls to untranslated functions). Fix from the top.", "",
                  "| Blocker | Definitions kept out | Directly |", "|---|---:|---:|"]
        for k, n in transitive.most_common():
            lines.append(f"| `{k}` | {n} | {direct.get(k, 0)} |")
        lines.append(f"| **Total** | **{sum(transitive.values())}** | "
                     f"**{sum(direct.get(k, 0) for k in transitive)}** |")
    else:
        lines.append("Nothing: every definition translates.")
    # What a translated definition may still reach that the model does not follow: a step that
    # flags the example as not modelled (Value.castError; the differential tests set it aside).
    flags = collections.Counter()
    for r in items.values():
        if r.ok and r.lean:
            for m in re.findall(r'castError "((?:[^"\\]|\\.)*)"', r.lean):
                flags[m] += 1
    lines += ["", "## Not modelled at run time", "",
              "A translated definition can still reach a step the model does not follow. It is then flagged "
              "(`Py.Value.castError`) rather than given a meaning, and the differential tests set that "
              "example aside. The runtime (`Prelude.lean`, `Builtins.lean`) flags further cases of its own.",
              "", "| Step flagged in generated code | Sites |", "|---|---:|"]
    for m, n in flags.most_common():
        lines.append(f"| {m} | {n} |")
    lines += [f"| **Total** | **{sum(flags.values())}** |"]
    lines += ["", "## By module", ""]
    open_mods = {m: v for m, v in by_mod.items() if v[0] < v[1]}
    done_mods = {m: v for m, v in by_mod.items() if v[0] == v[1]}
    for title, mods in (("Still to finish", open_mods), ("Complete", done_mods)):
        if not mods:
            continue
        lines += [f"### {title} ({len(mods)} modules)", "", "| Module | Translated | Of |", "|---|---:|---:|"]
        for m, (a, b) in sorted(mods.items()):
            lines.append(f"| `{m}` | {a} | {b} |")
        lines += [f"| **Total** | **{sum(a for a, _ in mods.values())}** | **{sum(b for _, b in mods.values())}** |", ""]
    return "\n".join(lines).rstrip("\n") + "\n"


if __name__ == "__main__":
    raise SystemExit(main())
