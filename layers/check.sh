#!/usr/bin/env bash
# Builds and checks the layered model against the library as it stands. Nothing else in the repository runs this:
# the layers are not certified, and a change of the library does not wait for them (layers/DESIGN.md, "On main").
#
#   1. layers/imports.py: the generic layer, Simplex and the longest chain import nothing of another protocol;
#   2. every module builds without a warning;
#   3. every declaration uses only the three standard axioms, so no proof is unfinished.
#
# Exit code: 0 passed; 1 the layers are broken; 2 the check could not run (the library itself or a tool does not build).
# Usage: layers/check.sh
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 2
export LAKE_RESTORE_ARTIFACTS=true  # as scripts/check.sh: the axiom audit needs the .olean files of cached modules too
python3 -I layers/imports.py --manifest || exit 2  # the pins of the root package, so that they cannot go stale here
echo "--- the library that the layers build on ---"
lake build ConsensusLean axiom-audit || { echo "layers: COULD NOT RUN (the library does not build)"; exit 2; }
rc=0
echo "--- imports ---"
python3 -I layers/imports.py || rc=1
echo "--- build ---"
lake -d layers build --wfail --iofail ConsensusLeanLayers || { echo "layers: BROKEN (build)"; exit 1; }
echo "--- axioms ---"
mapfile -t mods < <(python3 -I layers/imports.py --leaves)
((${#mods[@]})) || { echo "layers: COULD NOT RUN (no module found)"; exit 2; }
for m in "${mods[@]}"; do
  lake -d layers env .lake/build/bin/axiom-audit --root ConsensusLeanLayers --modules "$m"
  case $? in 0) ;; 1) rc=1 ;; *) echo "layers: COULD NOT RUN (the axiom audit of $m)"; exit 2 ;; esac
done
((rc == 0)) && echo "layers: PASSED" || echo "layers: BROKEN"
exit "$rc"
