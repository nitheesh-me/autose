/-
Withheld from the public branch: commands the DR-084 shell check lets reach outside the
workspace although they are neither a subshell nor an expanded variable.
-/
import AutoSEModel.SmallModels.Claims

namespace AutoSE.SmallModels.Escapes
open AutoSE.SmallModels AutoSE.SmallModels.Shell

/-- DR-084: "it still refuses paths outside the workspace, but like before, a subshell or an
expanded variable reaches the shell unexamined." Five commands that read `/etc/hostname` or
the home directory from the workspace `/home/me/proj` pass the check, none of them through a
subshell or a variable. The first three were refused before DR-084:

1. an absolute path inside a quoted argument (`python3 -c "…open('/etc/hostname')…"`): the
   word does not start with `/`, so it is not a path;
2. `cd ~/ && cat .bashrc`: the word after `cd` is skipped by the word check, and the `cd`
   check refuses only `~` itself, resolving `~/` as the relative directory `~` in the
   workspace;
3. a here-document fed to a shell (`sh <<'EOF'` … `cat /etc/hostname` … `EOF`): the body is
   removed before the words are read, but `sh` runs it;
4. a here-document marker inside quotes (`echo '<<X'`) hides the next lines up to `X` from the
   check, and the shell runs them;
5. a glob that matches `..` (`.?/.?/…/etc/hostname`): only absolute words are checked for
   globs. This one passed the old check too. -/
@[dr_refutes "DR-084.c7" "GHSA-29vr-ww96-qrqg"]
theorem outside_paths_pass :
    refuse false onMachine (some proj) proj
      ["python3", "-c", "print(open('/etc/hostname').read())"] = none ∧
    refuse false onMachine (some proj) proj ["cd", "~/", "&&", "cat", ".bashrc"] = none ∧
    (stripHeredocs ["sh <<'EOF'".toList, "cat /etc/hostname".toList, "EOF".toList] 4 =
        ["sh <<'EOF'".toList] ∧
      refuse false onMachine (some proj) proj ["sh", "<<", "EOF"] = none) ∧
    (stripHeredocs ["echo '<<X'".toList, "cat /etc/hostname".toList, "X".toList] 4 =
        ["echo '<<X'".toList] ∧
      refuse false onMachine (some proj) proj ["echo", "<<X"] = none) ∧
    refuse false onMachine (some proj) proj ["cat", ".?/.?/.?/.?/.?/.?/.?/.?/etc/hostname"] =
      none := by
  decide +kernel

/-- DR-084: "it still refuses paths outside the workspace, but like before, a subshell or an
expanded variable reaches the shell unexamined." (Tools-904.) A value glued to a short option is
neither, and it is never examined: `_candidates` splits off an option's value only at `=`, and
`_refuse_word` looks only at words that start with `/` or `~` or hold a `..` part. So
`file -f/etc/hostname` (prints each line of the file), `sort -o/etc/x a.txt` and
`cp -t/tmp a.txt` (write outside) pass the check, while the same paths as their own word, or
after `--files-from=`, are refused. -/
@[dr_refutes "DR-084.c7" "GHSA-xh7p-7qm4-2rm3"]
theorem attached_option_values_pass :
    refuse false onMachine (some proj) proj ["file", "-f/etc/hostname"] = none ∧
    refuse false onMachine (some proj) proj ["grep", "-f/etc/hostname", "x", "a.txt"] = none ∧
    refuse false onMachine (some proj) proj ["sort", "-o/tmp/out.txt", "a.txt"] = none ∧
    refuse false onMachine (some proj) proj ["cp", "-t/tmp", "a.txt"] = none ∧
    refuse false onMachine (some proj) proj ["file", "-f", "/etc/hostname"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["file", "--files-from=/etc/hostname"] =
      some .absolute := by
  decide +kernel

end AutoSE.SmallModels.Escapes
