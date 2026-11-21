# Paper-to-Lean map

This file maps each paper statement that the repository covers to its Lean formalization. It
contains no new mathematics: every row is taken from a signed statement card in
[`cards/`](../cards). The card is the authoritative account of what the Lean says. The
"difference" column is a one-line summary of the card's "Differences from the paper" section.

Paper numbering follows the series as the cards cite it. P1, P2 and P3 are in this repository
under [`papers/`](../papers): P1 [`SpectralRealization-corrected.tex`](../papers/SpectralRealization-corrected.tex),
P2 [`CausalFactorizationAlgebras.tex`](../papers/CausalFactorizationAlgebras.tex), P3
[`CausalTopologicalQuantumFieldTheory.tex`](../papers/CausalTopologicalQuantumFieldTheory.tex).
P1, P2, P3 and P4 locations refer to the versions of 21 November 2026.

All Lean names are in the namespace `SRFormal`. Every listed result builds with no `sorry`
and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(`lake env lean scripts/Axioms.lean`).

## P3 — Causal Topological Quantum Field Theory (§5)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper |
|---|---|---|---|---|
| P3 Def 5.1 | Bord^dir_1: objects are finite sets of points x^{⊗n}; a morphism is a bijection of the points with a path length for each; composition composes bijections and adds lengths; ⊗ is disjoint union; the symmetry is the block swap. | `BordDir`, `BordDir.Hom`, `BordDir.instMonoidalCategory`, `BordDir.instSymmetricCategory` — `Bord/Basic.lean`, `Bord/Monoidal.lean`; `BordDir.x`, `BordDir.f`, `BordDir.xPow`, `BordDir.xPow_eq` — `Bord/Theorems.lean` | [0](../cards/00-definition-BordDir.md) | Skeletal presentation: one object ⟨n⟩ for each n (equivalent to finite sets of points). |
| P3 Prop 5.3(i), first clause | End(x) ≅ (ℕ, +, 0) as monoids, with fᵏ ↦ k. | `BordDir.endEquiv`, `BordDir.endEquiv_f_pow`, `BordDir.end_x_eq_f_pow` — `Bord/Theorems.lean` | [1](../cards/01-End-x-is-N.md) | (ℕ, +, 0) appears as Mathlib's `Multiplicative ℕ`. |
| P3 Prop 5.3(i), second half | The syntax category 𝒟 is monoidally equivalent to End(x) viewed as a discrete monoidal category, with x^{⊗n} ↦ fⁿ and ⊗ ↦ composition. | `Syntax`, `EndDisc`, `syntaxEquiv`, `syntaxEquiv_functor_obj`, `syntaxEquiv_functor_monoidal`, `syntaxEquiv_inverse_monoidal`, `syntaxEquiv_isMonoidal`, `EndDisc.tensorObj_asHom` — `Bord/Syntax.lean` | [6](../cards/06-syntax-category.md) | 𝒟 is the discrete category itself (not its nerve); its objects are the numbers n. |
| P3 Prop 5.3 (⊗ of 𝒟 is composition), applied to runs | The length of a composite run is the ⊗ of the lengths in 𝒟, i.e. the composite path in Bord^dir_1. | `runLength`, `runLength_comp`, `runLength_comp_bord` — `Generative/Runs.lean` | [11](../cards/11-runs-indices.md) | Lengths are equalities of objects of the discrete category 𝒟. |
| P3 Prop 5.3(ii); Cor 5.5(i) | f has no inverse, and End(x) is not a group. | `BordDir.f_not_isIso`, `BordDir.isUnit_end_x_iff`, `BordDir.end_x_not_group` — `Bord/Theorems.lean` | [2](../cards/02-f-not-invertible.md) | "Not a group" means no group structure with the same underlying monoid. |
| P3 Prop 5.3(iii) | Hom(x^{⊗m}, x^{⊗n}) is empty when m ≠ n. | `BordDir.isEmpty_hom_xPow`, `BordDir.isEmpty_hom_of_ne` — `Bord/Theorems.lean` | [3](../cards/03-no-duals.md) | Proved by counting points, not by the causal-geometry argument. |
| P3 Cor 5.5(iii) | Hom(𝟙, y ⊗ x) is empty for every y, so there is no coevaluation and x has no left or right dual. | `BordDir.isEmpty_hom_unit_tensor_x`, `BordDir.isEmpty_hom_unit_x_tensor`, `BordDir.isEmpty_exactPairing_left`, `BordDir.isEmpty_exactPairing_right`, `BordDir.isEmpty_hasLeftDual_x`, `BordDir.isEmpty_hasRightDual_x` — `Bord/Theorems.lean` | [3](../cards/03-no-duals.md) | "Dual" is Mathlib's `ExactPairing`; both left and right duals are excluded. |
| P3 Cor 5.5(ii) | There is no closed causal curve: End(𝟙) is the identity alone, and nothing creates points from, or annihilates them into, the empty set. | `BordDir.end_unit_eq_id`, `BordDir.isEmpty_hom_unit_xPow`, `BordDir.isEmpty_hom_xPow_unit` — `Bord/ClosedCurves.lean` | [7](../cards/07-no-closed-curves.md) | Immediate from the combinatorial definition, which has no components without endpoints. |
| P3 Cor 5.5(iv), as re-posed in the Stage 1b brief | Bord^dir_1 carries a dagger with f† = f and σ† = σ⁻¹, and every dagger fixes f (and each fⁿ). | `DaggerStructure`, `BordDir.dagger`, `BordDir.dagger_f`, `BordDir.dagger_perm`, `BordDir.dagger_tensor`, `BordDir.dagger_braiding`, `BordDir.endDagger_f`, `DaggerStructure.dag_f`, `DaggerStructure.dag_f_pow` — `Bord/Dagger.lean` | [8](../cards/08-dagger.md) | Re-posed: the literal "no dagger" is false; uniqueness pins down f, not the whole dagger. |
| P3 Prop 5.4; Cor 5.6, first sentence | Bord^dir_1 is free: evaluation at (x, f) is an equivalence between strong symmetric monoidal functors Bord^dir_1 → 𝒞 and pairs (X, e : X → X). Each pair extends, uniquely up to monoidal isomorphism compatible with the given F(x) ≅ X. | `StrongSymFun`, `EndoPair`, `ev`, `ev_isEquivalence`, `freenessEquivalence`, `extension_unique_at_x` — `Free/Equivalence.lean`; `extension_exists`, `extension_unique`, `extensions_iso` — `Free/Theorem4.lean` | [4](../cards/04-freeness.md) | Z(x) is 𝟙 ⊗ X, so existence and compatibility with j go through the left unitor. |
| P3 Cor 5.6, eq. (automaton) | For every such functor Z, Z(fⁿ) = Z(f)ⁿ. | `BordDir.map_f_pow` — `Bord/Theorems.lean` | [5](../cards/05-Z-f-pow.md) | Holds for every functor, not only strong symmetric monoidal ones. |

## P1 — the generative functor, runs, classifiers and the tower

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper |
|---|---|---|---|---|
| P1 §2.1 (definition of 𝒟) | The syntax category 𝒟 has objects x^{⊗n}, only identity morphisms, and ⊗ given by addition. | `Syntax`, `Syntax.tensorObj_as`, `Syntax.tensorUnit_as` — `Bord/Syntax.lean` | [6](../cards/06-syntax-category.md) | P1 is not in the repository; the definition follows the brief and P3's description. |
| P1 §2.1 (Λ) | Λ : 𝒟 → V sends x^{⊗n} to 𝔻ⁿ, is strong monoidal, and is fixed by its value Λ(x) = 𝔻. | `Lambda`, `Lambda_obj`, `Lambda.monoidal`, `Lambda_one`, `lambda_exists`, `lambdaIso`, `lambda_unique` — `Generative/Lambda.lean`; tensor powers `FreeSym.T`, `FreeSym.μ` — `Free/TensorPow.lean` | [9](../cards/09-lambda.md) | V is any monoidal category and D any object; Λ(n) = D^{⊗n}, and Λ(1) ≅ D via the left unitor. |
| P1 §2.1 (the input) | Each step is a map from the formal disk into a classifier; such a map is a point of the functor of maps out of 𝔻 (Yoneda). | `StepSpec`, `StepSpec.ofRule`, `hom_eq_coyoneda_obj`, `stepSpecEquivElements`, `stepMapEquivNatTrans` — `Generative/Step.lean` | [10](../cards/10-step-input.md) | `StepSpec` lets each step land in any object; landing in the active classifier is `CompatibleSteps` (card 12). |
| P1 §2.1 (each step lands in the classifier active at that step) | The input chooses, at each step, a map from 𝔻 into the classifier in force at that step. | `active`, `active_eq`, `CompatibleSteps`, `CompatibleSteps.toStepSpec`, `StepSpec.toCompatibleSteps` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | Compatibility is data (a chosen map), not an equality of objects. |
| P1 §2.1 (runs and indices) | A run from step k to step l has as index the word of classifiers entering at steps k+1, …, l, and a run followed by a run has the concatenated index. | `word`, `word_trans`, `runIndex`, `runIndex_comp`, `indexFunctor` — `Generative/Runs.lean` | [11](../cards/11-runs-indices.md) | The index functor lands in the reversed free monoid (Mathlib's composition order); state 0 is the base, and `entry 0` is never read. |
| P1 eq. (laxator); P1 Def 2.4 | The classifier of a word is the product of its letters, and the comparison μ from the product of two classifiers to the classifier of the concatenation is an equivalence. | `clsList`, `clsMu`, `cls`, `cls.monoidal`, `cls_μ`, `cls_μ_isIso` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | "Equivalence" becomes "isomorphism" (a 1-category); cartesianness is not used in the proofs. |
| P1 Rem 2.1.1; P1 §2.4.3 | An obstruction at step k forces a classifier to enter at step k+1, and classifiers may also enter silently. | `Valid` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | A definition only: the obstruction is an arbitrary predicate and is not computed. |
| P1 §2.4.3 (tower map) | The projection onto the classifier reached is the tower map. | `towerStep`, `tower`, `towerMap`, `towerMap_succ`, `towerMap_refl`, `towerMap_comp`, `towerMap_eq_proj` — `Tower/TowerMaps.lean` | [13](../cards/13-tower-maps.md) | Defined step by step and identified with the projection ∏word(0,l) → ∏word(0,k) through an equality of words. |
| P1 §2.2 (the tower of slices) | The slices 𝓔_dSt ← 𝓔_{ω₁} ← ⋯ along the tower, with composition along each tower map left adjoint to pullback, and composition isomorphisms. | `slice`, `sliceProj`, `slicePullback`, `sliceAdj`, `sliceProjRefl`, `slicePullbackRefl`, `sliceProjComp`, `slicePullbackComp`, `sliceProjComp_assoc`, `sliceProjComp_id_left`, `sliceProjComp_id_right` — `Tower/Slices.lean` | [14](../cards/14-tower-of-slices.md) | Slices of V, not of a topos; coherence is proved for composition but not for pullback. |
| P1 §2.4.3 (iterated slice) | 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′, where A′ is the new classifier over the old one. | `nextLevel`, `sliceSuccEquiv` — `Tower/Slices.lean` | [14](../cards/14-tower-of-slices.md) | Mathlib's iterated-slice equivalence, applied to the slices of V. |

## P4 — Thm 8.1 (the classifier and the lax evaluation)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper |
|---|---|---|---|---|
| P4 Thm 8.1, first part | At each promotion, the classifier of the new level is the product of its factors (the laxator μ is an equivalence). | `cls_μ_isIso`, `activeSuccIso` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | On classifier words only, without Π and Γ. |
| P4 Thm 8.1, second part (lax, coherent) | Evaluation ω ↦ (the slice over cls ω) is lax monoidal for concatenation via the external product, associatively and unitally up to coherent isomorphism. | `Lev`, `levMap`, `levUnit`, `extProd`, `extProdAssoc`, `extProdLeftUnit`, `extProdRightUnit`, `Tot`, `Tot.monoidal`, `Tot.tensorObj_X`, `Tot.associator_hom_top`, `Tot.associator_hom_base`, `Tot.pentagon`, `Tot.triangle` — `Tower/LaxEvaluation.lean` | [15](../cards/15-lax-evaluation.md) | Explicit data plus isomorphisms (Mathlib's Cat is strict); the pentagon and triangle are stated in the total category. |
| P4 Thm 8.1, proof | The external product is not essentially surjective, so the evaluation is lax but not strong. | `boolLetter`, `w1`, `diagObj`, `extProd_not_essSurj` — `Tower/LaxEvaluation.lean` | [15](../cards/15-lax-evaluation.md) | One example in V = Type (the diagonal Bool → Bool × Bool), not a claim about every pair of words. |

## What is not formalized

Stated plainly, the repository does **not** formalize:

- **The base topos 𝓔_dSt and the formal disk 𝔻.** They appear only as an abstract category V
  (monoidal, or cartesian monoidal with pullbacks) and an object D of V. No topos and no étale
  structure is formalized.
- **Π, Γ, the hexagon, and Spectral Realization itself.** The classifier and the lax evaluation
  are formalized on classifier words only.
- **Obstructions and their computation.** `Valid` takes the obstruction as an arbitrary
  predicate. The relational obstruction, i.e. when the laxator fails to be invertible on the data
  the tower has accumulated, is not formalized.
- **The nodes and the physics (P5–P9).** This includes the physical identifications in P3
  Cor 5.6 (the state space, the Spectral Realization pass, 𝒪ₙ).
- **P9 Appendix A.**
- **The coherence of pullback between slices** (card 14). The associativity and unit laws of
  the composition isomorphisms are proved for composition with the tower maps (`sliceProjComp`)
  but not for pullback (`slicePullbackComp`).

Further items that the cards mark as not formalized or out of scope:

- The causal-geometry readings in P3 (caps and cups running from future to past, monotonicity),
  and the sentence "the Cobordism Hypothesis does not determine Z_CTQFT" (cards 3, 7). The
  corresponding facts are proved combinatorially.
- The wreath-product description Hom(x^{⊗n}, x^{⊗n}) ≅ ℕ ≀ Sₙ (card 0).
- The O(2)-dagger of Mueller [Def 3.7, Thm 4.2] (card 8). Also not claimed: that the dagger of
  card 8 is the only dagger on all of Bord^dir_1.
- An equivalence of categories "strong monoidal functors 𝒟 → V ≃ objects of V", and the
  compatibility of the Λ-isomorphism with the given Λ(1) ≅ D (card 9). Only uniqueness up to
  monoidal isomorphism is proved.
- The tower of slices as a single functor or pseudofunctor into Cat (card 14). It is given level
  by level.
- A lax monoidal functor into Cat in Mathlib's strict sense (card 15). It does not exist here.
  The coherence is given in the total category instead.
- Parallel instances above cosmology (out of scope in the Stage 1b brief).
- The rest of the original roadmap, not started: U(1) gauge theory on the directed cycle graph C_N
  (P1 §4), the strong deformation retract and the homological perturbation lemma (P2 Thm 6.19,
  6.35), the Higgs doublet (P5 Prop 6.1), and the Agda track (P1 Prop 2.2, P3 Lemma 3.2,
  Thm 3.5, P5 Lemma 2.2, Thm 5.1, Prop 4.1, Thm 6.7).
