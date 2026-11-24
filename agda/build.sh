#!/usr/bin/env bash
# Check the Agda development of SRFormal with --cubical --safe.
#
#   usage: agda/build.sh [FILE.agda ...]
#          (default: SRFormal/All.agda and SRFormal/AllCohesion.agda if present, else every file;
#           the cohesive layer adds --cohesion, which is compatible with --safe)
#
# Requirements: Agda 2.8.0 on PATH (or AGDA=/path/to/agda), and git for the first run.
# The script fetches agda/cubical at tag v0.9 into agda/.deps/cubical, writes a private
# libraries file, and checks each file. Checking fails if a file has a postulate, an unsafe
# pragma or a hole, because the library file sets --safe.
set -euo pipefail
cd "$(dirname "$0")"
AGDA="${AGDA:-agda}"
export LC_ALL="${LC_ALL:-C.UTF-8}"
CUBICAL_TAG=v0.9
DEPS=.deps
mkdir -p "$DEPS"
if [ ! -d "$DEPS/cubical" ]; then
  git clone -q --depth 1 --branch "$CUBICAL_TAG" https://github.com/agda/cubical "$DEPS/cubical"
fi
echo "$PWD/$DEPS/cubical/cubical.agda-lib" > "$DEPS/libraries"
echo "$PWD/srformal.agda-lib" >> "$DEPS/libraries"
"$AGDA" --version
if grep -rnE "^\s*postulate\b|\{-# (TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK)" SRFormal; then
  echo "FOUND postulate or unsafe pragma"; exit 1
fi
if [ "$#" -gt 0 ]; then files=("$@"); elif [ -f SRFormal/All.agda ]; then
  files=(SRFormal/All.agda); [ -f SRFormal/AllCohesion.agda ] && files+=(SRFormal/AllCohesion.agda);
else mapfile -t files < <(find SRFormal -name '*.agda' | sort); fi
for f in "${files[@]}"; do
  echo "== checking $f"
  "$AGDA" --library-file="$DEPS/libraries" "$f"
done
echo "all files checked with --cubical --safe --guardedness (and --cohesion for SRFormal/AllCohesion.agda)"
