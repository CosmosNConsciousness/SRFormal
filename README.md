# SRFormal

A Lean 4 / Mathlib formalization of part of the *Spectral Realization* series (papers P1–P9).
The series develops a framework in which physical structure is generated step by step from a
directed causal syntax and is then extracted by a procedure called Spectral Realization.

## What is formalized

This repository formalizes the **syntax** of the framework: the categorical structures that
organize the generation step, in an abstract setting (an arbitrary monoidal or cartesian
monoidal category V and an object D in place of the base topos and the formal disk).

- **The directed bordism category Bord^dir_1 and its freeness.** Bord^dir_1 is symmetric
  monoidal, its point x has End(x) ≅ (ℕ, +, 0), the causal step f is not invertible, and x has no
  duals. It is the free symmetric monoidal category on one object with one endomorphism:
  evaluation at (x, f) is an equivalence of categories.
- **The pass category 𝒟** (the discrete monoidal category on (ℕ, +, 0)), and its monoidal
  equivalence with End(x). Also the absence of closed causal curves.
- **The dagger.** Bord^dir_1 carries a dagger, and every dagger fixes the causal step f.
- **The generative functor Λ : 𝒟 → V and its input.** Λ is strong monoidal and fixed by Λ(x).
  The input is a step map out of D at each step, with its Yoneda reading.
- **Runs and their indices.** Composition of runs goes to concatenation of indices, and to ⊗ of
  lengths in 𝒟.
- **The classifiers and the tower of slices.** The classifier of a word is the product of its
  letters, with the comparison μ an isomorphism. The tower maps are the product projections.
  Slices along the tower come with composition ⊣ pullback and composition isomorphisms.
- **The lax evaluation.** The external product of slices is lax monoidal for concatenation, with
  pentagon and triangle laws. It is not essentially surjective.

All proofs build with **no `sorry`** and depend only on the standard axioms **`propext`,
`Classical.choice` and `Quot.sound`** (checked by `scripts/Axioms.lean`).

- [`docs/PaperMap.md`](docs/PaperMap.md) maps each paper statement to its Lean names, and lists
  what is *not* formalized.
- [`cards/`](cards) holds one signed statement card per result: the paper statement in plain
  language, the Lean statement, and every difference between them.

## Building

- Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml` / `lake-manifest.json`).
- `lake exe cache get` downloads prebuilt Mathlib. Then run `lake build`.
- Axiom check: `lake env lean scripts/Axioms.lean`.

## Stages

### Stage 1: the directed bordism category Bord^dir_1 (P3 §5)

| File | Content |
|---|---|
| `SRFormal/Bord/Basic.lean`, `Monoidal.lean` | Definition 5.1 (skeletal), symmetric monoidal structure |
| `SRFormal/Bord/Theorems.lean` | Theorems 1, 2, 3, 5 |
| `SRFormal/Free/*.lean` | Theorem 4 (freeness): existence, uniqueness, and the equivalence `StrongSymFun C ≌ EndoPair C` |

### Stage 1b, part A: syntax, closed curves, dagger

| File | Content |
|---|---|
| `SRFormal/Bord/Syntax.lean` | The syntax category 𝒟 and the monoidal equivalence 𝒟 ≃ End(x) (P3 Prop 5.3(i)) |
| `SRFormal/Bord/ClosedCurves.lean` | No closed causal curves (P3 Cor 5.5(ii)) |
| `SRFormal/Bord/Dagger.lean` | The dagger exists, and every dagger fixes f (P3 Cor 5.5(iv), re-posed) |

### Stage 1b, part B: the generative functor and its input

| File | Content |
|---|---|
| `SRFormal/Free/TensorPow.lean` | Tensor powers `X^{⊗n}` and their comparison maps in any monoidal category |
| `SRFormal/Generative/Lambda.lean` | B1: Λ : 𝒟 ⥤ V, strong monoidal, unique given Λ(1) ≅ D |
| `SRFormal/Generative/Step.lean` | B2: step specifications and their Yoneda reading |
| `SRFormal/Generative/Runs.lean` | B3: runs, indices (composition ↦ concatenation), lengths (composition ↦ ⊗ in 𝒟) |
| `SRFormal/Generative/Classifier.lean` | B4: classifier of a word, laxator is an iso, active classifier, compatible steps, validity |

### Stage 2: the tower and the lax evaluation

| File | Content |
|---|---|
| `SRFormal/Tower/TowerMaps.lean` | C1: tower maps `active l ⟶ active k`, the strict functor `ℕᵒᵖ ⥤ V`, and the tower map as product projection |
| `SRFormal/Tower/Slices.lean` | C2: slices `Over (active k)`, composition ⊣ pullback, composition isos and their coherence (composition side), iterated slice |
| `SRFormal/Tower/LaxEvaluation.lean` | C3: external product, associativity/unit isos, the monoidal total category (pentagon, triangle), not essentially surjective in `Type` |
