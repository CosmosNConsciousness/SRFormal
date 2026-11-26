/-
# The cubic vertex ℓ₃ on C_N from the lattice gauge generator (Stage 17, card 133)

P2 §sec:sdr-lift: "{ℓ_k}_{k≥2} denotes an L∞-structure on A^{BV}_𝒢 extending Q_free: for
𝔤-valued fields it is the cyclic L∞-structure of the BV master action of lattice gauge theory on
the causal base, whose restriction to the field sector Ω⁰_red⊗𝔤 ⊕ Ω¹⊗𝔤 is the restriction of the
brackets of Theorem [brackets] along the inclusion of the worldline C_N into the HDA". P2 Cor
cor:delta-derived: "The free differential is ℓ₁, and the interaction vertices are the brackets ℓ_k
for k ≥ 2."

On an edge e of the causal base, a lattice gauge transformation g = e^{−c} acts on the link
variable by U_e ↦ g_{s(e)} U_e g_{t(e)}⁻¹. The ghost-to-field component of the master action's
Hamiltonian vector field is the generator W of this action:
  e^{εX} e^{A} e^{−εY} = e^{A + εW}  (to first order in ε),  X = −c_s, Y = −c_t.
Here it is computed through cubic order in A, in an associative ℚ-algebra truncated by a
two-sided ideal N with N³ = 0 (A ∈ N), which is the order the vertex ℓ₃ needs:
  W = (X − Y) + ½[X + Y, A] + (1/12)[A, [A, X − Y]].
• `gauge_generator`: the identity X e^A − e^A Y = dexp_A(W) (the ε-part of the exponentials);
• `gauge_generator_unique`: W is the only solution;
• `generator_on_edge`: on a precubical set, W = d₀c + ℓ₂(A, c) + ℓ₃-vertex, with ℓ₂ card 72's `l10`;
• `vertex3_ne_zero`: the cubic vertex (1/12)[A,[A,d₀c]] is non-zero for 𝔤 = 𝔤𝔩₂(ℚ).
-/
import SRFormal.HDA.Brackets
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace SRFormal.HDA

attribute [local instance 100] LieRing.ofAssociativeRing

section Edge

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- `e^A` through cubic order (`A³ = 0`). -/
def expT3 (A : R) : R := 1 + A + (1 / 2 : ℚ) • (A * A)

/-- The derivative of `exp` at `A` in the direction `W`, through cubic order:
`e^{A + εW} = e^A + ε · dexp A W`. -/
def dexp (A W : R) : R :=
  W + (1 / 2 : ℚ) • (A * W + W * A) + (1 / 6 : ℚ) • (A * A * W + A * W * A + W * A * A)

/-- The generator of `U ↦ e^{εX} U e^{−εY}` at `U = e^A`, through cubic order. -/
def gen (A X Y : R) : R :=
  (X - Y) + (1 / 2 : ℚ) • ((X + Y) * A - A * (X + Y))
    + (1 / 12 : ℚ) • (A * A * (X - Y) - (2 : ℚ) • (A * (X - Y) * A) + (X - Y) * A * A)

-- the truncation: a two-sided ideal `I` with `I³ = 0`, and `A ∈ I`
variable (I : TwoSidedIdeal R) (h3 : ∀ x y z, x ∈ I → y ∈ I → z ∈ I → x * y * z = 0)
variable {A : R} (hA : A ∈ I)
include h3 hA

omit [Algebra ℚ R] in
private theorem kill (u : R) :
    A * (A * (A * u)) = 0 ∧ A * (A * (u * A)) = 0 ∧ A * (u * (A * A)) = 0 ∧ u * (A * (A * A)) = 0 := by
  have uA : u * A ∈ I := I.mul_mem_left u A hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, h3 A A A hA hA hA, zero_mul]
  · rw [← mul_assoc, h3 A A (u * A) hA hA uA]
  · rw [← mul_assoc u, ← mul_assoc, h3 A (u * A) A hA uA hA]
  · rw [← mul_assoc, ← mul_assoc, h3 (u * A) A A uA hA hA]

/-- **The gauge generator**: `X e^A − e^A Y = dexp_A (gen A X Y)`. -/
theorem gauge_generator (X Y : R) : X * expT3 A - expT3 A * Y = dexp A (gen A X Y) := by
  obtain ⟨kX1, kX2, kX3, kX4⟩ := kill I h3 hA X
  obtain ⟨kY1, kY2, kY3, kY4⟩ := kill I h3 hA Y
  simp only [expT3, dexp, gen, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, mul_assoc, one_mul, mul_one,
    kX1, kX2, kX3, kX4, kY1, kY2, kY3, kY4, mul_zero, smul_zero, add_zero,
    sub_zero, smul_smul]
  module

omit h3 hA in
private theorem smul_mem (q : ℚ) {x : R} (hx : x ∈ I) : q • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ x hx

/-- `dexp_A` is injective. -/
theorem dexp_eq_zero {V : R} (hV : dexp A V = 0) : V = 0 := by
  have hVmem : V ∈ I := by
    have e : V = -((1 / 2 : ℚ) • (A * V + V * A) + (1 / 6 : ℚ) • (A * A * V + A * V * A + V * A * A)) := by
      rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hV
    rw [e]
    refine I.neg_mem (I.add_mem (smul_mem I _ (I.add_mem (I.mul_mem_right _ _ hA)
      (I.mul_mem_left _ _ hA))) (smul_mem I _ (I.add_mem (I.add_mem ?_ ?_) ?_)))
    · exact I.mul_mem_right _ _ (I.mul_mem_right _ _ hA)
    · exact I.mul_mem_left _ _ hA
    · exact I.mul_mem_left _ _ hA
  have z1 : A * A * V = 0 := h3 A A V hA hA hVmem
  have z2 : A * V * A = 0 := h3 A V A hA hVmem hA
  have z3 : V * A * A = 0 := h3 V A A hVmem hA hA
  have h1 : V + (1 / 2 : ℚ) • (A * V + V * A) = 0 := by
    simpa [dexp, z1, z2, z3] using hV
  have hAV : A * V = 0 := by
    have := congrArg (A * ·) h1
    simp only [mul_add, mul_smul_comm, ← mul_assoc, z1, z2, add_zero, mul_zero, smul_zero] at this
    exact this
  have hVA : V * A = 0 := by
    have := congrArg (· * A) h1
    simp only [add_mul, smul_mul_assoc, z2, z3, add_zero, zero_mul, smul_zero] at this
    exact this
  simpa [hAV, hVA] using h1

/-- **`gen` is the unique generator.** -/
theorem gauge_generator_unique (X Y W : R)
    (hW : X * expT3 A - expT3 A * Y = dexp A W) : W = gen A X Y := by
  have hlin : dexp A (W - gen A X Y) = dexp A W - dexp A (gen A X Y) := by
    simp only [dexp, mul_sub, sub_mul]; module
  rw [← sub_eq_zero]
  apply dexp_eq_zero I h3 hA
  rw [hlin, ← hW, ← gauge_generator I h3 hA X Y, sub_self]

end Edge

/-! ### On a precubical set: W = ℓ₁ + ℓ₂ + the cubic vertex -/

section Cubical

variable (P : Precubical) {R : Type*} [Ring R] [Algebra ℚ R]

/-- The cubic vertex on an edge: `ℓ₃`-term `(1/12)[A_e, [A_e, (d₀c)_e]]`. -/
def vertex3 (A : P.X 1 → R) (c : P.X 0 → R) : P.X 1 → R :=
  fun e => (1 / 12 : ℚ) • ⁅A e, ⁅A e, P.d0 c e⁆⁆

/-- **The generator of the gauge transformation e^{−c} on an edge is ℓ₁ + ℓ₂ + ℓ₃**:
`d₀c` (card 72's ℓ₁), card 72's `l10` (ℓ₂, P2's "restriction of the brackets of Theorem
brackets"), and the cubic vertex. -/
theorem generator_on_edge (A : P.X 1 → R) (c : P.X 0 → R) (e : P.X 1) :
    gen (A e) (-c (P.src e)) (-c (P.tgt e)) = P.d0 c e + P.l10 ℚ A c e + vertex3 P A c e := by
  simp only [gen, vertex3, Precubical.d0, Precubical.l10, Precubical.cup10, Precubical.cup01,
    Ring.lie_def, Pi.smul_apply, Pi.sub_apply]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_add, smul_sub, smul_neg,
    mul_assoc]
  module

end Cubical

/-! ### The cubic vertex does not vanish for non-abelian 𝔤 -/

/-- In `𝔤𝔩₂(ℚ)`, `[A,[A,Z]] ≠ 0` for `A = E₀₁`, `Z = E₁₀`. -/
theorem vertex3_ne_zero_matrix :
    ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ), ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ),
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)⁆⁆ ≠ 0 := by
  rw [Ring.lie_def, Ring.lie_def]
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this
  norm_num at this

open Classical in
/-- **The cubic vertex is non-zero for non-abelian 𝔤**: on any edge with distinct endpoints (every
edge of C_N, N ≥ 2), with 𝔤 = 𝔤𝔩₂(ℚ). -/
theorem vertex3_ne_zero (P : Precubical) (e : P.X 1) (hst : P.src e ≠ P.tgt e) :
    ∃ (A : P.X 1 → Matrix (Fin 2) (Fin 2) ℚ) (c : P.X 0 → Matrix (Fin 2) (Fin 2) ℚ),
      vertex3 P A c e ≠ 0 := by
  refine ⟨fun _ => !![0, 1; 0, 0], fun v => if v = P.tgt e then !![0, 0; 1, 0] else 0, ?_⟩
  have hd : P.d0 (fun v => if v = P.tgt e then (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) else 0) e
      = !![0, 0; 1, 0] := by
    simp [Precubical.d0, hst]
  simp only [vertex3, hd]
  intro h
  exact vertex3_ne_zero_matrix ((smul_eq_zero.mp h).resolve_left (by norm_num))

end SRFormal.HDA
