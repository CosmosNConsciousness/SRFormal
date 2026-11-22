# SRFormal — the homotopy layer in Cubical Agda (Stage 8)

This directory holds the homotopy-theoretic statements of P1 and P3 that Mathlib cannot reach:
- loop spaces of the circle, Eilenberg–MacLane spaces and their deloopings;
- the suspension isomorphism;
- identity types read as 2-loops.

They are proved in Cubical Agda on top of the agda/cubical library. The Lean development in the
rest of the repository is unaffected.

## Versions

| Component | Version | Notes |
|---|---|---|
| Agda | 2.8.0 | The version cubical v0.9's CI uses. Built from Hackage with GHC 9.4.7. |
| agda/cubical | v0.9 (tag) | Fetched by `build.sh` into `agda/.deps/cubical` (git-ignored). |

## The guarantee: `--cubical --safe --guardedness`

Every file starts with `{-# OPTIONS --cubical --safe --guardedness #-}`, and
`srformal.agda-lib` sets the same flags.
- **`--safe` is the analogue of the Lean axiom check.** It rejects `postulate`, unsafe pragmas
  (`TERMINATING`, `NO_POSITIVITY_CHECK`, …) and every other unsafe option, in the file and in
  everything it imports. agda/cubical v0.9 is itself compiled with `--safe`.
- **Holes are errors** in batch mode, so a file that checks has no unfinished goals.
- **`--guardedness`** is required because cubical v0.9 is compiled with it. It is a safe option:
  it permits guarded coinduction, checked by Agda.

`build.sh` also greps for `postulate` and for unsafe pragmas, as a second line of defence.

## Building

```bash
export PATH=/path/to/agda-2.8.0/bin:$PATH
agda/build.sh
```

With no arguments the script checks every file under `agda/SRFormal`. With arguments it checks
the files given, relative to `agda/`, e.g. `agda/build.sh SRFormal/Feasibility.agda`. The first
run fetches cubical and checks the library modules that are imported. Later runs reuse the
interface files.

## Installing Agda 2.8.0 (as done in this environment)

```bash
apt-get install -y ghc cabal-install zlib1g-dev libncurses-dev
cabal update
cabal install Agda-2.8.0 --installdir=/opt/agda/bin --install-method=copy
```

Ubuntu 24.04's cabal-install 3.8.1 needs two changes to `~/.cabal/config` before `cabal update`:
- the Hackage URL must be `https://` (the default is `http://`);
- the bootstrap root keys must be current. The built-in list predates Hackage's key rotation, so
  set `root-keys` to the six key IDs in https://hackage.haskell.org/root.json, with
  `key-threshold: 3`.

Newer cabal releases do not need the second change.

## Statement cards

Agda results get statement cards in `agda/cards/`, numbered from **80** on, continuing the Lean
cards 00–79. The format is that of the Lean cards (see `cards/TEMPLATE.md`):
- the paper statement in plain language;
- the Agda statements;
- the library results used;
- "Differences from the paper";
- the sign-off line.

"Checked with `--cubical --safe --guardedness`" takes the place of the axiom line.

## Contents

| File | Content |
|---|---|
| `SRFormal/Feasibility.agda` | The feasibility check: the library's ΩS¹ ≃ ℤ, with winding and n ↦ loopⁿ |
| `SURVEY.md` | Which statements of P1 and P3 the library makes provable, before any proof |
| `cards/TEMPLATE.md` | The card format |
