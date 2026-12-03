#!/usr/bin/env bash
# All repository checks: Lean build and axioms, the Agda layer, and the blueprint site.
#   usage: scripts/check.sh            (needs lake on PATH, and Agda 2.8.0 for the Agda part)
set -euo pipefail
cd "$(dirname "$0")/.."
echo "== Lean build"
lake build
if grep -rnE "\bsorry\b|^axiom |\badmit\b" SRFormal/; then echo "FOUND sorry/axiom/admit"; exit 1; fi
echo "== Lean axioms"
out=$(lake env lean scripts/Axioms.lean)
bad=$(echo "$out" | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$|does not depend on any axioms" || true)
if [ -n "$bad" ]; then echo "NON-STANDARD AXIOMS:"; echo "$bad"; exit 1; fi
echo "$(echo "$out" | wc -l) results, axioms within {propext, Classical.choice, Quot.sound}"
echo "== Agda (--cubical --safe)"
bash agda/build.sh
echo "== Axiom ledger (generated from the build; must match the committed files)"
python3 scripts/ledger.py --check
echo "== Blueprint (names resolve, site up to date)"
python3 scripts/blueprint.py --check
echo "all checks passed"
