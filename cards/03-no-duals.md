# Card 3 — No morphisms change the number of points; x has no duals

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Proposition 5.3(iii); Corollary 5.5(iii) (`cor:no-inverse`).

**Lean file:** `SRFormal/Bord/Theorems.lean`

## Paper statement (plain language)

Hom(x^{⊗m}, x^{⊗n}) is empty when m ≠ n. In particular Hom(𝟙, y ⊗ x) is empty for every
object y. So there is no coevaluation, and x has no left or right dual.

## Lean statements

```lean
theorem isEmpty_hom_xPow {m n : ℕ} (h : m ≠ n) : IsEmpty (xPow m ⟶ xPow n)
theorem isEmpty_hom_unit_tensor_x (y : BordDir) : IsEmpty (𝟙_ BordDir ⟶ y ⊗ x)
theorem isEmpty_hom_unit_x_tensor (y : BordDir) : IsEmpty (𝟙_ BordDir ⟶ x ⊗ y)
theorem isEmpty_exactPairing_left  (y : BordDir) : IsEmpty (ExactPairing y x)
theorem isEmpty_exactPairing_right (y : BordDir) : IsEmpty (ExactPairing x y)
theorem isEmpty_hasLeftDual_x  : IsEmpty (HasLeftDual x)
theorem isEmpty_hasRightDual_x : IsEmpty (HasRightDual x)
```

## Differences from the paper

1. **What "dual" means in Lean.** We use Mathlib's standard notions. `ExactPairing X Y`
   consists of an evaluation Y ⊗ X ⟶ 𝟙 and a coevaluation 𝟙 ⟶ X ⊗ Y satisfying the zigzag
   identities. `HasLeftDual x` and `HasRightDual x` say an exact pairing (ᘁx, x) or (x, xᘁ)
   exists. We show none exists because the coevaluation already cannot exist; the zigzag
   identities are never needed.
2. **Both sides are covered.** A left dual needs 𝟙 ⟶ y ⊗ x, which is the paper's statement. A
   right dual needs 𝟙 ⟶ x ⊗ y. Both Hom-sets are proved empty.
3. **Proof route.** The paper argues from causal geometry: a cap or cup would run from a
   future boundary to a past one. The Lean proof uses the counting argument the paper
   attributes to Cor 5.5(iii): every morphism preserves the number of points, and
   0 ≠ (number of points of y) + 1. The geometric reading is not formalized.
4. **Not formalized.** Cor 5.5(ii) (no closed causal curve), Cor 5.5(iv) (not closed under
   orientation reversal), and the sentence "the Cobordism Hypothesis does not determine
   Z_CTQFT". None of these was in the Stage 1 brief.

**Sign-off:** ☐ approved ☐ changes requested
