/-
Stage 21, M4 (card 140): the derivative of the exponential at all orders.

For a nilpotent `A` in a ℚ-algebra and any ℚ-linear `D` with `D 1 = 0` and the Leibniz rule for left
multiplication by `A`, `D(e^A) = e^A φ̃(ad_A)(D A)`, which is card 136's `dexpB`. Card 136 took
`dexp` in this form and matched it with the direct derivative only through cubic order; here the two
agree at every order. `D` may be an odd derivation: only the Leibniz rule with `A` on the left is used.
-/
import SRFormal.HDA.BernoulliVertex

namespace SRFormal.HDA

open PowerSeries Finset

/-- `φ(z) = (e^z − 1)/z = Σ zⁿ/(n+1)!` -/
noncomputable def φe : ℚ⟦X⟧ := mk fun n => 1 / ((n + 1).factorial : ℚ)

theorem X_mul_φe : (X : ℚ⟦X⟧) * φe = exp ℚ - 1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, φe, coeff_mk, map_sub, coeff_exp, coeff_one]
    simp

/-- `e^{−z} φ(z) = φ̃(z)` -/
theorem expneg_mul_φe : evalNegHom (exp ℚ) * φe = φt := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  have h1 := X_mul_φt
  have h2 := X_mul_φe
  have h3 : exp ℚ * evalNegHom (exp ℚ) = 1 := exp_mul_exp_neg_eq_one (A := ℚ)
  linear_combination evalNegHom (exp ℚ) * h2 - h1 + h3

section Der

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- `D(Aᵏ) = Σ_{p<k} C(k, p+1) (ad_Aᵖ DA) A^{k−1−p}` -/
theorem der_pow (D : R →ₗ[ℚ] R) (A : R) (h1 : D 1 = 0)
    (hD : ∀ X, D (A * X) = D A * X + A * D X) (k : ℕ) :
    D (A ^ k) = ∑ p ∈ range k, ((k.choose (p + 1) : ℚ) • ((adOp A ^ p) (D A) * A ^ (k - 1 - p))) := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    have hA : ∀ Y B : R, A * (Y * B) = adOp A Y * B + Y * (A * B) := by
      intro Y B; simp [adOp, mul_assoc, sub_mul]
    rw [pow_succ', hD, ih, mul_sum]
    simp_rw [mul_smul_comm, hA, ← pow_succ']
    -- right-hand side: Pascal
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_smul]
    rw [sum_add_distrib, sum_range_succ' (fun p => ((k.choose p : ℚ)) • _), sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, one_apply_eq_self,
      Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero, smul_add, sum_add_distrib]
    have e1 : ∀ p ∈ range k, ((k.choose (p + 1) : ℚ)) • ((adOp A ^ (p + 1)) (D A) * A ^ (k + 1 - 1 - (p + 1))) =
        ((k.choose (p + 1) : ℚ)) • (adOp A ((adOp A ^ p) (D A)) * A ^ (k - 1 - p)) := by
      intro p _; rw [pow_succ', mul_apply_eq_comp]; congr 3; omega
    have e2 : ∀ p ∈ range k, ((k.choose (p + 1) : ℚ)) • ((adOp A ^ p) (D A) * A ^ (k + 1 - 1 - p)) =
        ((k.choose (p + 1) : ℚ)) • ((adOp A ^ p) (D A) * A ^ (k - 1 - p + 1)) := by
      intro p hp; have := mem_range.mp hp; congr 3; omega
    rw [sum_congr rfl e1, sum_congr rfl e2, show k + 1 - 1 - 0 = k by omega]
    abel

/-- the reindexing coefficient `C(p+q+1, p+1)/(p+q+1)! = 1/((p+1)! q!)` -/
theorem choose_div_factorial (p q : ℕ) :
    ((p + q + 1).choose (p + 1) : ℚ) / (p + q + 1).factorial =
      1 / (p + 1).factorial * (1 / q.factorial) := by
  have h : p + 1 ≤ p + q + 1 := by omega
  rw [Nat.cast_choose ℚ h, show p + q + 1 - (p + 1) = q by omega]
  have h1 : ((p + q + 1).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((p + 1).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (q.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- **The derivative of the exponential.** -/
theorem der_exp (D : R →ₗ[ℚ] R) {A : R} (hA : IsNilpotent A) (h1 : D 1 = 0)
    (hD : ∀ X, D (A * X) = D A * X + A * D X) {m : ℕ} (hm : adOp A ^ m = 0) :
    D (IsNilpotent.exp A) = dexpB m A (D A) := by
  obtain ⟨n, hn⟩ := hA
  have hK : A ^ (n + m + 1) = 0 := pow_eq_zero_of_le (by omega) hn
  -- step 1: expand
  have step1 : D (IsNilpotent.exp A) = ∑ p ∈ range m, ∑ q ∈ range n,
      ((1 / ((p + 1).factorial : ℚ)) * (1 / (q.factorial : ℚ))) • ((adOp A ^ p) (D A) * A ^ q) := by
    rw [IsNilpotent.exp_eq_sum hK, map_sum]
    simp_rw [map_smul, der_pow D A h1 hD, smul_sum, smul_smul]
    rw [sum_range_succ', sum_range_zero, add_zero]
    have e : ∀ i ∈ range (n + m), ∑ p ∈ range (i + 1),
        (((i + 1).factorial : ℚ)⁻¹ * ((i + 1).choose (p + 1) : ℚ)) • ((adOp A ^ p) (D A) * A ^ (i + 1 - 1 - p)) =
        ∑ p ∈ range (i + 1), ((1 / ((p + 1).factorial : ℚ)) * (1 / ((i - p).factorial : ℚ))) •
          ((adOp A ^ p) (D A) * A ^ (i - p)) := by
      intro i _
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_range.mp hp
      have := choose_div_factorial p (i - p)
      rw [show p + (i - p) + 1 = i + 1 by omega] at this
      rw [← this, show i + 1 - 1 - p = i - p by omega, div_eq_inv_mul]
    have hflip := sum_range_diag_flip (n + m) (fun p q =>
      (1 / ((p + 1).factorial : ℚ) * (1 / (q.factorial : ℚ))) • ((adOp A ^ p) (D A) * A ^ q))
    beta_reduce at hflip
    rw [sum_congr rfl e, hflip]
    -- restrict to p < m and q < n
    rw [← sum_subset (s₁ := range m) (range_subset_range.mpr (by omega))]
    · refine sum_congr rfl fun p hp => ?_
      have hp' := mem_range.mp hp
      symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro q _ hq
      rw [pow_eq_zero_of_le (by simpa using hq) hn, mul_zero, smul_zero]
    · intro p _ hp
      have : adOp A ^ p = 0 := pow_eq_zero_of_le (by simpa using hp) hm
      simp [this]
  -- step 2: factor as (φ(ad) W) e^A
  have step2 : D (IsNilpotent.exp A) = evalT m φe (adOp A) (D A) * IsNilpotent.exp A := by
    rw [step1, evalT_eq_sum, LinearMap.sum_apply, IsNilpotent.exp_eq_sum hn, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [φe, coeff_mk, LinearMap.smul_apply, smul_mul_smul_comm, one_div (q.factorial : ℚ)]
  -- step 3: move e^A to the left
  have hc := conj_exp (⟨n, hn⟩ : IsNilpotent A) (evalT m φe (adOp A) (D A))
  rw [← evalT_exp_neg hm, ← mul_apply_eq_comp (evalT m (evalNegHom (exp ℚ)) (adOp A)),
    ← evalT_mul hm, expneg_mul_φe] at hc
  rw [step2, dexpB, ← hc, ← mul_assoc, IsNilpotent.exp_mul_exp_neg_self ⟨n, hn⟩, one_mul]

end Der

end SRFormal.HDA
