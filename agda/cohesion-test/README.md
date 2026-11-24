# cohesion-test: Stage 12 flag tests (survey only)

These files test which Agda 2.8.0 flags accept the flat modality ♭. They are not part of
`SRFormal/All.agda` or `build.sh`. Run `./flagtest.sh` from this directory to reproduce the table
in [`docs/CohesivePlan.md`](../../docs/CohesivePlan.md) §1.1.

- `FlatTest.agda` (19 lines): ♭ as a data type with a crisp field, its counit ε, ♭-induction,
  and ♭ on crisp maps.
- `FlatSplit.agda`: the comultiplication δ : ♭A → ♭♭A on crisp arguments (needs `--flat-split`).
- `FlatCubical.agda`: ε commutes with `transp` and `hcomp` under `--cubical`.
- `FlatSplitCompute.agda`: δ computes on `transp` and on the empty-system `hcomp` under
  `--cubical --flat-split`.
- `CrispParam.agda`: crisp ♭-induction as a module parameter, which gives δ under `--safe`.
- `FlatSplitLib.agda`: importing agda/cubical under `--cohesion` (works) and `--flat-split` (fails).
- `ReuseCards.agda`: a `--cubical --safe --guardedness --cohesion` module importing the Stage 8–11
  modules and `Cubical.HITs.Nullification`. Check it with
  `agda --cubical --safe --guardedness --cohesion --library-file=../.deps/libraries -i . -i .. ReuseCards.agda`.
