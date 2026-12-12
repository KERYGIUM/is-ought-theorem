#!/usr/bin/env bash
# Rebuild the project and extract the `#print axioms` report from the build output.
#
#   scripts/axiom-audit.sh          print the current audit
#   scripts/axiom-audit.sh --check  fail if docs/axiom-audit.txt is out of date
#
# The build itself already fails if any audited theorem uses a non-standard axiom
# (`#assert_standard_axioms` in HumesLaw/Axioms.lean). This script only keeps the
# human-readable copy in docs/ in sync.
set -euo pipefail
cd "$(dirname "$0")/.."

# Force Axioms.lean to be re-elaborated so its messages appear in the output.
touch HumesLaw/Axioms.lean
log="$(lake build 2>&1)"

audit="$(printf '%s\n' "$log" | python3 -c '
import re, sys
text = sys.stdin.read()
# Each message starts with "info: <file>:<line>:<col>: " and may wrap onto further lines.
msgs = re.findall(r"^info: HumesLaw/Axioms\.lean:\d+:\d+: (.*?)(?=^\S)", text + "\n.", re.S | re.M)
for m in msgs:
    print(" ".join(m.split()))
')"

if [[ "${1:-}" == "--check" ]]; then
  if diff <(printf '%s\n' "$audit") docs/axiom-audit.txt; then
    echo "axiom audit is up to date ($(printf '%s\n' "$audit" | wc -l) theorems)"
  else
    echo "docs/axiom-audit.txt is out of date; regenerate with: scripts/axiom-audit.sh > docs/axiom-audit.txt" >&2
    exit 1
  fi
else
  printf '%s\n' "$audit"
fi
