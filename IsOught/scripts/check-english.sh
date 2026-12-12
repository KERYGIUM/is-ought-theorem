#!/usr/bin/env bash
# Check that every English sentence attached to a definition in HumesLaw/Barrier/Core.lean
# (written there as  English: “...”) appears word for word in the summary and in the
# translation table. Whitespace differences, such as line wrapping, are ignored.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I - HumesLaw/Barrier/Core.lean docs/summary.md docs/translation-table.md <<'PY'
import re, sys
lean, *docs = sys.argv[1:]
norm = lambda t: " ".join(t.split())
sentences = [norm(m) for m in re.findall(r"English: “(.*?)”", open(lean).read(), re.S)]
if not sentences:
    sys.exit("no English sentences found in " + lean)
bad = 0
for d in docs:
    text = norm(open(d).read())
    for s in sentences:
        if s not in text:
            print(f"MISSING in {d}: {s}")
            bad += 1
print(f"{len(sentences)} sentences checked against {len(docs)} documents: "
      + ("OK" if not bad else f"{bad} missing"))
sys.exit(1 if bad else 0)
PY
