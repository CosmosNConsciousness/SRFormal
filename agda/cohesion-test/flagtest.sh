#!/usr/bin/env bash
# Stage 12 survey: which Agda flag combinations accept the flat modality ♭ (FlatTest.agda) and the
# crisp-split comultiplication δ (FlatSplit.agda). Run from agda/cohesion-test. Agda 2.8.0.
set -u
export LC_ALL=C.UTF-8
LIB="--library-file=../.deps/libraries"
run() {  # run <file> <flags...>
  local f=$1; shift
  rm -rf _build
  # standalone runs ignore agda/srformal.agda-lib (whose flags would otherwise apply)
  case " $* " in *" -l "*) : ;; *) set -- --no-libraries "$@" ;; esac
  local out
  out=$(timeout 1200 agda "$@" "$f" 2>&1 | grep -v '^ *Checking' | grep -o 'error: \[[A-Za-z]*\]' | head -1)
  printf '| `%s` | `%s` | %s |\n' "$f" "$(echo "$*" | sed 's/--no-libraries //; s/--library-file=[^ ]* //')" "${out:-OK}"
}
echo '| file | flags | result |'
echo '|---|---|---|'
run FlatTest.agda         --cohesion
run FlatTest.agda         --cohesion --safe
run FlatTest.agda         --without-K --cohesion --safe
run FlatTest.agda         --cubical --cohesion --safe
run FlatTest.agda         --cubical --guardedness --cohesion --safe
run FlatSplit.agda        --flat-split
run FlatSplit.agda        --without-K --flat-split
run FlatSplit.agda        --flat-split --safe
run FlatSplit.agda        --without-K --flat-split --safe
run FlatSplit.agda        --cubical --flat-split
run FlatSplit.agda        --cubical --flat-split --safe
run FlatCubical.agda      --cubical --cohesion --safe
run FlatSplitCompute.agda --cubical --flat-split
run CrispParam.agda       --cubical --cohesion --safe
run FlatSplitLib.agda     --cubical --guardedness --cohesion --safe $LIB -l cubical-0.9 -i .
run FlatSplitLib.agda     --cubical --guardedness --flat-split $LIB -l cubical-0.9 -i .
