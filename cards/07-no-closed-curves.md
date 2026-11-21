# Card 7 — No closed causal curves

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Corollary 5.5(ii) (`cor:no-inverse`).

**Lean file:** `SRFormal/Bord/ClosedCurves.lean`

## Paper statement (plain language)

Bord^dir_1 contains no closed causal curve: every morphism runs from past to future, so no
composite of morphisms returns to its own past.

## Lean statements

```lean
theorem end_unit_eq_id (φ : 𝟙_ BordDir ⟶ 𝟙_ BordDir) : φ = 𝟙 _
instance : Unique (𝟙_ BordDir ⟶ 𝟙_ BordDir)                      -- End(𝟙) is a singleton
theorem isEmpty_hom_unit_xPow {n : ℕ} (hn : 1 ≤ n) : IsEmpty (𝟙_ BordDir ⟶ xPow n)
theorem isEmpty_hom_xPow_unit {n : ℕ} (hn : 1 ≤ n) : IsEmpty (xPow n ⟶ 𝟙_ BordDir)
```

## Which statement is which

* **The closed-curve statement is `end_unit_eq_id`** (End(𝟙) = {id}). A closed causal curve is a
  bordism with no boundary, i.e. a morphism from the empty set 𝟙 to itself other than the
  empty bordism. There is none.
* **`isEmpty_hom_unit_xPow`** (nothing is created from the empty set) is the coevaluation half
  of **Cor 5.5(iii)**, already proved in card 3 as Hom(𝟙, y ⊗ x) = ∅. It is restated here for
  every x^{⊗n} with n ≥ 1. A cup is the case n = 2.
* **`isEmpty_hom_xPow_unit`** (nothing is annihilated) is the evaluation (cap) counterpart. The
  paper places caps in Cor 5.5(iii) as well; the earlier card proved only the coevaluation
  side, because that alone excludes duals.

## Differences from the paper

1. **Proof route.** The paper argues that every morphism runs from past to future. In the
   combinatorial definition (card 0), a morphism ⟨0⟩ → ⟨0⟩ is a bijection of the empty set with
   no paths. Circles, i.e. components without endpoints, are excluded by the definition itself.
   So the theorem is immediate. What the Lean proof checks is that the definition has no room
   for them.
2. **"No composite returns to its own past" is a statement about End(𝟙).** A loop through
   nonempty boundaries, such as a morphism x → x, is not a closed curve in this sense. Those
   are the paths fᵏ, which do not close up. Card 2 shows that none of them is invertible.

**Sign-off:** ☐ approved ☐ changes requested
