# SRFormal
Formalizing the Spectral Realization Framework in Lean 4 with Mathlib.

- Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml` / `lake-manifest.json`).
- Build: `lake exe cache get` (prebuilt Mathlib), then `lake build`.
- Axiom check: `lake env lean scripts/Axioms.lean`.
- Statement cards (paper ↔ Lean, for sign-off): `cards/`.

## Stage 1: the directed bordism category Bord^dir_1 (P3 §5)

| File | Content |
|---|---|
| `SRFormal/Bord/Basic.lean`, `Monoidal.lean` | Definition 5.1 (skeletal), symmetric monoidal structure |
| `SRFormal/Bord/Theorems.lean` | Theorems 1, 2, 3, 5 |
| `SRFormal/Free/*.lean` | Theorem 4 (freeness): existence, uniqueness, and the equivalence `StrongSymFun C ≌ EndoPair C` |

## Stage 1b, part A: syntax, closed curves, dagger

| File | Content |
|---|---|
| `SRFormal/Bord/Syntax.lean` | The syntax category 𝒟 and the monoidal equivalence 𝒟 ≃ End(x) (P3 Prop 5.3(i)) |
| `SRFormal/Bord/ClosedCurves.lean` | No closed causal curves (P3 Cor 5.5(ii)) |
| `SRFormal/Bord/Dagger.lean` | The dagger exists, and every dagger fixes f (P3 Cor 5.5(iv), re-posed) |

## Stage 1b, part B: the generative functor and its input

| File | Content |
|---|---|
| `SRFormal/Free/TensorPow.lean` | Tensor powers `X^{⊗n}` and their comparison maps in any monoidal category (moved out of the symmetric-only files) |
| `SRFormal/Generative/Lambda.lean` | B1: Λ : 𝒟 ⥤ V, strong monoidal, unique given Λ(1) ≅ D |
| `SRFormal/Generative/Step.lean` | B2: step specifications and their Yoneda reading |
| `SRFormal/Generative/Runs.lean` | B3: runs, indices (composition ↦ concatenation), lengths (composition ↦ ⊗ in 𝒟) |
| `SRFormal/Generative/Classifier.lean` | B4: classifier of a word, laxator is an iso, active classifier, compatibility, validity |

## Stage 2: the tower and the lax evaluation

| File | Content |
|---|---|
| `SRFormal/Tower/TowerMaps.lean` | C1: tower maps `active l ⟶ active k` and the strict functor `ℕᵒᵖ ⥤ V` |
| `SRFormal/Tower/Slices.lean` | C2: slices `Over (active k)`, composition ⊣ pullback, composition isos, iterated slice |
| `SRFormal/Tower/LaxEvaluation.lean` | C3: external product, associativity/unit isos, not essentially surjective in `Type` |
