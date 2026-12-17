"""A squarified treemap layout (Bruls, Huizing and van Wijk, 2000), for the report.

`squarify` places weighted items in a rectangle so each tile's area is proportional to its weight
and tiles stay as close to square as the weights allow; `layout` applies it level by level to a
tree of nested dicts.
"""

from __future__ import annotations

from typing import Any

Rect = tuple[float, float, float, float]  # x, y, w, h


def _worst(row: list[float], side: float) -> float:
    s = sum(row)
    if not s or not side:
        return float("inf")
    return max(max(side * side * r / (s * s), (s * s) / (side * side * r)) for r in row)


def squarify(weights: list[float], rect: Rect) -> list[Rect]:
    """Tiles for `weights` (largest first works best) filling `rect`, in the input order."""
    x, y, w, h = rect
    total = sum(weights)
    if total <= 0 or w <= 0 or h <= 0:
        return [(x, y, 0.0, 0.0) for _ in weights]
    scale = w * h / total
    areas = [v * scale for v in weights]
    out: list[Rect] = []
    i = 0
    while i < len(areas):
        side = min(w, h)
        row = [areas[i]]
        j = i + 1
        while j < len(areas) and _worst(row + [areas[j]], side) <= _worst(row, side):
            row.append(areas[j])
            j += 1
        s = sum(row)
        if w >= h:  # lay the row down the left edge
            cw = s / h if h else 0
            cy = y
            for a in row:
                ch = a / cw if cw else 0
                out.append((x, cy, cw, ch))
                cy += ch
            x, w = x + cw, w - cw
        else:  # along the top edge
            rh = s / w if w else 0
            cx = x
            for a in row:
                cw2 = a / rh if rh else 0
                out.append((cx, y, cw2, rh))
                cx += cw2
            y, h = y + rh, h - rh
        i = j
    return out


def layout(node: dict[str, Any], rect: Rect, depth: int = 0, pad: tuple[float, ...] = (0, 16, 1)) -> None:
    """Give `node` and its descendants a `rect`: `children` share the parent's tile, inset by
    `pad[depth]` (a header strip on top for the levels that label their tiles)."""
    node["rect"] = rect
    kids = node.get("children") or []
    if not kids:
        return
    x, y, w, h = rect
    p = pad[min(depth, len(pad) - 1)]
    head = p if p > 4 else 0
    inner = (x + (1 if head else p), y + head, max(0.0, w - (2 if head else 2 * p)),
             max(0.0, h - head - (1 if head else 2 * p)))
    kids.sort(key=lambda k: -k["weight"])
    for k, r in zip(kids, squarify([k["weight"] for k in kids], inner), strict=True):
        layout(k, r, depth + 1, pad)
