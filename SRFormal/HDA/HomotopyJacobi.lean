/-
Stage 21, M5 (card 141): the arity-3 L∞ relation on P2's own inputs.

P2 Thm "The brackets" (iii): the Jacobiator of `ℓ₂` on `α⊗X, f⊗Y, g⊗Z` is
`¼ α (d f)(d g) ⊗ [[Y,Z],X]` (card 74, `jacobiator_edge`). In the lattice L∞ structure (cards 136,
140, 141) it is cancelled by the cubic vertex: with the polarized Bernoulli vertex
`ℓ₃(A₁, A₂, c) = (1/12)([A₁,[A₂, d c]] + [A₂,[A₁, d c]])` (`1/12 = B₂/2!`, card 133's `vertex3`
polarized), and graded antisymmetry `ℓ₃(u, v, ℓ₁ w) = −ℓ₃(u, ℓ₁ w, v)`,
  `Jac(u, v, w) = ℓ₃(u, ℓ₁ w, v) − ℓ₃(u, ℓ₁ v, w)`,
the homotopy Jacobi identity `Jac + ℓ₃(u, ℓ₁ v, w) + ℓ₃(u, v, ℓ₁ w) = 0` (on `C_N`, `ℓ₁ u = 0` and
`ℓ₃(u, v, w) = 0`: no 2-cells, and the gauge generator is linear in the ghost). With any other cubic
coefficient the identity fails.
-/
import SRFormal.HDA.Brackets

namespace SRFormal.HDA.Precubical

variable (P : Precubical) {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

variable (K) in
/-- the polarized cubic vertex with coefficient `b` (Bernoulli: `b = 1/12`) -/
def l3 (b : K) (A₁ A₂ : P.X 1 → L) (c : P.X 0 → L) : P.X 1 → L :=
  fun e => b • (⁅A₁ e, ⁅A₂ e, P.d0 c e⁆⁆ + ⁅A₂ e, ⁅A₁ e, P.d0 c e⁆⁆)

theorem d0_pure (g : P.X 0 → K) (Z : L) (e : P.X 1) :
    P.d0 (P.pure K g Z) e = P.d0 g e • Z := by
  simp [d0, pure, sub_smul]

/-- the two ℓ₃ terms on pure tensors -/
theorem l3_diff (b : K) (α : P.X 1 → K) (f g : P.X 0 → K) (X Y Z : L) (e : P.X 1) :
    P.l3 K b (P.pure K α X) (P.d0 (P.pure K g Z)) (P.pure K f Y) e -
      P.l3 K b (P.pure K α X) (P.d0 (P.pure K f Y)) (P.pure K g Z) e =
      ((3 : K) * b * α e * P.d0 f e * P.d0 g e) • ⁅⁅Y, Z⁆, X⁆ := by
  have hJ := lie_jacobi X Y Z
  have sk : ∀ u v : L, ⁅u, v⁆ = -⁅v, u⁆ := fun u v => by rw [← lie_skew u v]
  have e1 : ⁅⁅Y, Z⁆, X⁆ = -⁅X, ⁅Y, Z⁆⁆ := sk _ _
  have e2 : ⁅X, ⁅Z, Y⁆⁆ = -⁅X, ⁅Y, Z⁆⁆ := by rw [sk Z Y, lie_neg]
  have e3 : ⁅Y, ⁅X, Z⁆⁆ = -⁅Y, ⁅Z, X⁆⁆ := by rw [sk X Z, lie_neg]
  simp only [l3, pure, d0_pure, smul_lie, lie_smul, e1, e2, e3, smul_add, smul_neg, smul_smul]
  linear_combination (norm := module) (b * α e * P.d0 f e * P.d0 g e) • hJ

/-- **the homotopy Jacobi identity on P2's inputs**: P2's Jacobiator (Thm "The brackets" (iii)) is
the ℓ₁ℓ₃ term of the Bernoulli vertex -/
theorem homotopy_jacobi [CharZero K] (α : P.X 1 → K) (f g : P.X 0 → K) (X Y Z : L)
    (e : P.X 1) :
    P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e =
      P.l3 K (1 / 12) (P.pure K α X) (P.d0 (P.pure K g Z)) (P.pure K f Y) e -
        P.l3 K (1 / 12) (P.pure K α X) (P.d0 (P.pure K f Y)) (P.pure K g Z) e := by
  rw [jacobiator_edge, l3_diff]
  congr 1
  field_simp
  ring

/-- **only the Bernoulli coefficient works**: when the Jacobiator is non-zero, the cubic vertex with
coefficient `b` cancels it iff `b = 1/12` -/
theorem homotopy_jacobi_iff [CharZero K] (b : K) (α : P.X 1 → K) (f g : P.X 0 → K) (X Y Z : L)
    (e : P.X 1) (hne : P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e ≠ 0) :
    P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e =
        P.l3 K b (P.pure K α X) (P.d0 (P.pure K g Z)) (P.pure K f Y) e -
          P.l3 K b (P.pure K α X) (P.d0 (P.pure K f Y)) (P.pure K g Z) e ↔ b = 1 / 12 := by
  have hb : P.l3 K b (P.pure K α X) (P.d0 (P.pure K g Z)) (P.pure K f Y) e -
      P.l3 K b (P.pure K α X) (P.d0 (P.pure K f Y)) (P.pure K g Z) e =
      (12 * b) • P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e := by
    rw [l3_diff, jacobiator_edge, smul_smul]
    congr 1; ring
  rw [hb]
  constructor
  · intro h
    have h1 : (1 - 12 * b) • P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    have := (smul_eq_zero.mp h1).resolve_right hne
    field_simp; linear_combination -this
  · rintro rfl; norm_num

end SRFormal.HDA.Precubical
