#!/usr/bin/env bash
# Run from any directory. Dependencies must already be installed by Lake.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
temp_dir=$(mktemp -d)
trap 'rm -rf "$temp_dir"' EXIT
python_exec="${PYTHON:-python3}"
lean --version
lake --version
"$python_exec" - <<'PY'
import pathlib, re, json
root=pathlib.Path(".")
imports=set(re.findall(r'^public import (QMC\.\w+)$', (root/'QMC.lean').read_text(),re.M))
mods={"QMC."+f.stem for f in (root/"QMC").glob("*.lean")}
if not mods or imports!=mods:
    raise SystemExit("Source modules differ from root imports: "+str(mods^imports))
for p in [root/"QMC.lean", *sorted((root/"QMC").glob("*.lean"))]:
    if re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe)\b',p.read_text()):
        raise SystemExit(f"Check unexpected proof shortcut or declaration in {p}")
print(f"PASS  {len(mods)} library modules imported by QMC.lean, no prohibited tokens in their sources")
print("Pinned mathlib",next(p['rev'] for p in json.loads((root/'lake-manifest.json').read_text())['packages'] if p['name']=='mathlib'))
PY
lake build
lake env lean Audit.lean
lake env lean Verification/Index.lean > "$temp_dir/index.txt"
"$python_exec" Verification/references.py "$temp_dir/index.txt" "$temp_dir"
cmp "$temp_dir/References.lean" Verification/References.lean
cmp "$temp_dir/References.md" Verification/References.md
lake env lean Verification/References.lean > "$temp_dir/types.txt" || { cat "$temp_dir/types.txt"; exit 1; }
echo 'PASS  all manuscript declarations elaborate'
"$python_exec" Verification/exact_grid.py
"$python_exec" Verification/exact_words.py
if [[ "${REPLAY:-1}" == "1" ]]; then
  LEAN_NUM_THREADS=2 lake env leanchecker --verbose QMC
  echo 'PASS  Lean kernel replay of QMC and all QMC submodules'
fi
echo 'PASS  verification completed'
