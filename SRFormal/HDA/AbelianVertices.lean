/-
# The abelian sector at all orders: ℓ_k = 0 for k ≥ 2 (round of 9 December, item 5; card 205)

P2 Cor "The abelian sector" (r094) states ℓ₂ = 0 for abelian 𝔤 (card 79). The higher brackets
ℓ_k, k ≥ 3, are the vertices of the lattice gauge generator at all orders (card 136):
  `W = β(ad_A) X − β(−ad_A) Y = Σ_k (B_k/k!) (ad_A^k X − (−ad_A)^k Y)`,
and the vertex of order k in A (the bracket ℓ_{k+1}) is the k-th term. For a commutative
algebra (abelian 𝔤), `ad_A = 0`, so:
• `adOp_comm`    : ad_A = 0;
• `vertexB_comm` : every vertex of order k ≥ 1 in A vanishes: ℓ_{k+1} = 0 for k ≥ 1, i.e. ℓ_k = 0
                   for every k ≥ 2 (ℓ₂ included, card 79's statement, and ℓ_k for k ≥ 3);
• `genB_comm`    : W = X − Y, the linear part ℓ₁ alone;
• `genB_eq_sum`  : W is the sum of its vertices (so `vertexB` is the order-k part of card 136's W).
-/
import SRFormal.HDA.BernoulliVertex

namespace SRFormal.HDA

open PowerSeries

section Abelian

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The vertex of order `k` in `A` of the gauge generator: `(B_k/k!) ad_A^k X − (B_k(−1)^k/k!) ad_A^k Y`,
the `k`-th term of `β(ad_A) X − β(−ad_A) Y`. -/
noncomputable def vertexB (k : ℕ) (A X Y : R) : R :=
  coeff k β • (adOp A ^ k) X - coeff k (evalNegHom β) • (adOp A ^ k) Y

/-- **The generator is the sum of its vertices** (through the truncation order `N`). -/
theorem genB_eq_sum (N : ℕ) (A X Y : R) :
    genB N A X Y = ∑ k ∈ Finset.range N, vertexB k A X Y := by
  rw [genB, evalT_eq_sum, evalT_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [vertexB]

/-- For a commutative algebra (abelian `𝔤`), `ad_A = 0`. -/
theorem adOp_comm (hc : ∀ a b : R, a * b = b * a) (A : R) : adOp A = 0 := by
  ext Z
  simp [adOp, hc A Z]

/-- **For abelian `𝔤`, every vertex of order `k ≥ 1` in `A` vanishes**: `ℓ_{k+1} = 0`. -/
theorem vertexB_comm (hc : ∀ a b : R, a * b = b * a) {k : ℕ} (hk : 1 ≤ k) (A X Y : R) :
    vertexB k A X Y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [vertexB, adOp_comm hc A, pow_succ]

/-- The vertex of order `0` is `X − Y`: `β(0) = 1`. -/
theorem vertexB_zero (A X Y : R) : vertexB 0 A X Y = X - Y := by
  have h0 : coeff 0 β = 1 := by simp [β, bernoulliPowerSeries]
  have h1 : coeff 0 (evalNegHom β) = 1 := by
    rw [evalNegHom, coeff_rescale, pow_zero, one_mul, h0]
  simp [vertexB, h0, h1]

/-- **For abelian `𝔤` the generator is linear**: `W = X − Y`, so `ℓ_k = 0` for all `k ≥ 2`. -/
theorem genB_comm (hc : ∀ a b : R, a * b = b * a) {N : ℕ} (hN : 0 < N) (A X Y : R) :
    genB N A X Y = X - Y := by
  rw [genB_eq_sum, Finset.sum_eq_single 0]
  · exact vertexB_zero A X Y
  · intro k _ hk
    exact vertexB_comm hc (Nat.one_le_iff_ne_zero.mpr hk) A X Y
  · intro h; exact absurd (Finset.mem_range.mpr hN) h

end Abelian

end SRFormal.HDA
