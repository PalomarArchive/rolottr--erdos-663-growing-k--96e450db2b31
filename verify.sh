#!/usr/bin/env bash
# Standalone verification: source scan + Lean build + Challenge/Solution check +
# axiom audit + Python witness verifier + paper check.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"

if ! command -v lake >/dev/null 2>&1; then
  if [ -n "${ELAN_HOME:-}" ] && [ -x "$ELAN_HOME/bin/lake" ]; then
    export PATH="$ELAN_HOME/bin:$PATH"
  elif [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi
command -v lake >/dev/null 2>&1 || { echo "verify.sh: lake not found in PATH or ELAN_HOME" >&2; exit 1; }

export PYTHONDONTWRITEBYTECODE=1
PY="$(command -v python3)"

echo "== 1. Source scan (module headers, line counts, forbidden tokens) =="
"$PY" - <<'PYEOF'
import pathlib, re, sys

root = pathlib.Path(".")
lean_files = sorted(
    p for p in root.rglob("*.lean")
    if ".lake" not in p.parts and ".git" not in p.parts
)
if not lean_files:
    sys.exit("source scan: no .lean files found")

errors = []
for f in lean_files:
    if f.is_symlink():
        errors.append(f"{f}: symlink .lean files are forbidden")
        continue
    raw = f.read_text(encoding="utf-8")
    lines = raw.splitlines()
    if len(lines) > 10000:
        errors.append(f"{f}: exceeds 10,000-line cap ({len(lines)} lines)")
    if f.name == "Challenge.lean" and (len(lines) > 1000 or len(raw.encode("utf-8")) > 100 * 1024):
        errors.append(f"{f}: exceeds Challenge 1,000-line / 100 KiB limit")

    # Strip ordinary leading block/line comments (not /-! module docstrings) to check `module` header.
    stripped = raw
    while True:
        stripped = stripped.lstrip()
        if stripped.startswith("--"):
            stripped = stripped.split("\n", 1)[1] if "\n" in stripped else ""
        elif stripped.startswith("/-") and not stripped.startswith("/-!"):
            end = stripped.find("-/")
            if end == -1:
                break
            stripped = stripped[end + 2:]
        else:
            break
    if not re.match(r"^module\b", stripped):
        errors.append(f"{f}: missing Lean 4 `module` header")

    code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    forbidden = [r"\badmit\b", r"\bnative_decide\b", r"\bunsafe\b", r"^\s*axiom\s", r"\bsorryAx\b"]
    if f.name != "Challenge.lean":
        forbidden.append(r"\bsorry\b")
    else:
        sorry_matches = re.findall(r"\bsorry\b", code)
        if len(sorry_matches) != 1:
            errors.append(f"{f}: expected exactly 1 deliberate Challenge sorry stub, found {len(sorry_matches)}")
    for tok in forbidden:
        if re.search(tok, code, re.M):
            errors.append(f"{f}: forbidden token {tok}")

if errors:
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)
print(f"source scan OK ({len(lean_files)} .lean files: all have `module`, <= 10,000 lines, zero forbidden tokens)")
PYEOF

echo "== 2. lake build (Erdos663, Solution, Challenge) =="
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT
lake build Erdos663 Solution 2>&1 | tee "$BUILD_LOG"
if grep -Eq "(error|warning):" "$BUILD_LOG"; then
  echo "verify.sh: lake build Erdos663 Solution reported errors or warnings" >&2
  exit 1
fi
lake build Challenge 2>&1 | tee "$BUILD_LOG"
if grep -Eq "error:" "$BUILD_LOG"; then
  echo "verify.sh: lake build Challenge reported errors" >&2
  exit 1
fi

echo "== 3. Challenge vs Solution type-equality check =="
lake env lean --stdin <<'LEANEOF'
import Lean

open Lean in
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let cEnv ← importModules #[{ module := `Challenge }] {}
  let sEnv ← importModules #[{ module := `Solution }] {}
  let decl := `Erdos663.erdos_663.variants.growing_k
  let some cInfo := cEnv.find? decl | throw <| IO.userError s!"Challenge missing {decl}"
  let some sInfo := sEnv.find? decl | throw <| IO.userError s!"Solution missing {decl}"
  if cInfo.levelParams != sInfo.levelParams then
    throw <| IO.userError s!"Level params mismatch: {cInfo.levelParams} vs {sInfo.levelParams}"
  if cInfo.type != sInfo.type then
    throw <| IO.userError s!"Type mismatch between Challenge and Solution for {decl}"
  IO.println s!"Challenge/Solution check OK: {decl} levelParams & Expr types are syntactically identical"
LEANEOF

echo "== 4. Axiom audit (lake env lean Audit.lean) =="
AUDIT_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG" "$AUDIT_LOG"' EXIT
lake env lean Audit.lean > "$AUDIT_LOG" 2>&1
cat "$AUDIT_LOG"
"$PY" - "$AUDIT_LOG" <<'PYEOF'
import re, sys
out = open(sys.argv[1]).read()
if re.search(r":\d+:\d+: (error|warning)", out):
    sys.exit("audit: errors or warnings in Audit.lean")
for tok in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
    if tok in out:
        sys.exit(f"audit: forbidden axiom {tok}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
for name, ax in rows:
    extra = {a.strip() for a in ax.split(",") if a.strip()} - allowed
    if extra:
        sys.exit(f"audit: {name} uses {sorted(extra)}")
required = {
    "Erdos663.erdos_663.variants.growing_k",
    "Erdos663.erdos_663_growing_k_false",
    "Erdos663.erdos_663_of_growing_k",
    "Erdos663Prep.witness",
}
missing = sorted(required - {n for n, _ in rows})
if missing:
    sys.exit(f"audit: missing required declarations {missing}")
print(f"audit OK ({len(rows)} declarations, axioms within {sorted(allowed)})")
PYEOF

echo "== 5. Independent Python witness verifier =="
"$PY" scripts/verify_663_witness.py

echo "== 6. Paper artifacts check =="
test -f paper/erdos663_growing_k.tex
test -f paper/erdos663_growing_k.pdf
test -f paper/references.bib
echo "paper artifacts OK (paper/erdos663_growing_k.tex, paper/erdos663_growing_k.pdf, paper/references.bib)"

echo "VERIFY_OK"
