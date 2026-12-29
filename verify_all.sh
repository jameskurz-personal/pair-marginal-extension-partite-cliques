#!/usr/bin/env bash
# James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675
#
# Runs every check in the release. The Lean lane and the document lane are
# independent and run side by side, with one worker thread each.
#
# Lake Comparator needs bubblewrap, which exists only on Linux. Elsewhere set
# COMPARATOR_NO_SANDBOX=1 to run it on these local sources without a sandbox.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 SOURCE_DATE_EPOCH=1798502400
mkdir -p tmp
export TMPDIR="$root/tmp"
logs="$(mktemp -d "$TMPDIR/check.XXXXXX")"
echo "Run logs in $logs"
for tool in lean lake python3.12 tectonic; do
  command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
done

record() {
  local file="$logs/$1.log"
  shift
  "$@" >"$file" 2>&1 || { cat "$file" >&2; echo "Failed: $*" >&2; exit 1; }
  if grep -Eiq '(^|[[:space:]])(warning|error|fatal):|overfull |underfull |missing character:' "$file"; then
    cat "$file" >&2
    echo "Diagnostics found in $file" >&2
    exit 1
  fi
  echo "passed  $*"
}

compare() {
  local file="$logs/comparator.log" flags=()
  if ! command -v bwrap >/dev/null; then
    if [[ "${COMPARATOR_NO_SANDBOX:-0}" != 1 ]]; then
      echo "SKIPPED lake comparator (no bubblewrap, see the note in verify_all.sh)"
      return
    fi
    flags=(--inadvisably-no-sandbox)
  fi
  lake comparator ${flags[@]+"${flags[@]}"} >"$file" 2>&1 || {
    cat "$file" >&2; echo "Comparator failed" >&2; exit 1; }
  echo "passed  lake comparator ${flags[*]-}"
}

lean_lane() (
  cd lean
  record lean lean --version
  grep -Fq 'version 4.37.0,' "$logs/lean.log"
  record lake lake --version
  record build lake build --wfail
  record axioms lake env lean Audit.lean
  record replay lake env leanchecker -v Pair
  record interfaces lake build --wfail PalomarChallenge PalomarSolution
  compare
)

document_lane() (
  record polynomials python3.12 -B scripts/verify_polynomials.py
  record tectonic-version tectonic --version
  record tectonic tectonic --keep-logs paper/paper.tex
  mv paper/paper.log "$logs/paper.log"
)

lean_lane & lean_pid=$!
document_lane & document_pid=$!
status=0
wait "$lean_pid" || status=1
wait "$document_pid" || status=1
[[ $status == 0 ]] || { echo "A check failed" >&2; exit 1; }
record checks python3.12 -B scripts/check_receipts.py "$logs"
cat "$logs/checks.log"
echo "All checks passed."
