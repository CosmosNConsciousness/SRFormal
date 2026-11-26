/-
# The lattice gauge generator from the full Bernoulli series (Stage 19, card 136)

P2 §sec:sdr-lift: the ℓ_k are "the cyclic L∞-structure of the BV master action of lattice gauge
theory on the causal base"; author decision (Stage 17): their vertices come from the
BCH/Bernoulli series of lattice gauge transformations.

On an edge, `U = e^A ↦ e^{εX} e^A e^{−εY}` has generator `W` with `X e^A − e^A Y = dexp_A W`.
Here `W` is given at all orders as a power series in `ad_A` with Bernoulli coefficients:
  `W = β(ad_A) X − β(−ad_A) Y`,  `β(z) = z/(e^z − 1) = Σ Bₙ zⁿ/n!`  (Mathlib's `bernoulli`, B₁ = −½),
for nilpotent `A`, with `dexp_A W = e^A · φ̃(ad_A) W`, `φ̃(z) = (1 − e^{−z})/z`.
• `gauge_generator_bernoulli` : `X e^A − e^A Y = e^A φ̃(ad_A) (β(ad_A)X − β(−ad_A)Y)`;
• `genB_eq_gen`, `dexpB_eq_dexp` : in the cubic truncation of card 133 (`I³ = 0`), `W` is card
  133's `gen` and `e^A φ̃(ad_A)` is card 133's `dexp` (the derivative of `exp`, written out).
The power-series identities `φ̃ β = e^{−z}` and `φ̃ β(−z) = 1` come from Mathlib's
`bernoulliPowerSeries_mul_exp_sub_one`.
-/
import SRFormal.HDA.GaugeVertex
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Algebra.Bilinear

namespace SRFormal.HDA

open PowerSeries

/-! ### Power series evaluated at a nilpotent element, by truncation -/

section Eval

variable {M : Type*} [Ring M] [Algebra ℚ M]

/-- `f(a)` for `aᴺ = 0`: the truncation `Σ_{k<N} fₖ aᵏ`. -/
noncomputable def evalT (N : ℕ) (f : ℚ⟦X⟧) (a : M) : M := Polynomial.aeval a (trunc N f)

theorem evalT_eq_sum (N : ℕ) (f : ℚ⟦X⟧) (a : M) :
    evalT N f a = ∑ i ∈ Finset.range N, coeff i f • a ^ i := by
  cases N with
  | zero => simp [evalT, trunc_zero']
  | succ n =>
    rw [evalT, Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt f n)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_trunc]
    simp [Finset.mem_range.mp hi]

theorem evalT_mul {N : ℕ} {a : M} (ha : a ^ N = 0) (f g : ℚ⟦X⟧) :
    evalT N (f * g) a = evalT N f a * evalT N g a := by
  have hdvd : (Polynomial.X : Polynomial ℚ) ^ N ∣ trunc N f * trunc N g - trunc N (f * g) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, ← trunc_trunc_mul_trunc, coeff_trunc]
    simp only [hd, ite_true, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have : Polynomial.aeval a (trunc N f * trunc N g) - Polynomial.aeval a (trunc N (f * g)) = 0 := by
    rw [← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X, ha, zero_mul]
  rw [evalT, evalT, evalT, ← map_mul]
  exact (sub_eq_zero.mp this).symm

theorem evalT_one {N : ℕ} (hN : 0 < N) (a : M) : evalT N 1 a = 1 := by
  rw [evalT_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [coeff_one, hi]
  · intro h; exact absurd (Finset.mem_range.mpr hN) h

theorem evalT_exp_neg {N : ℕ} {a : M} (ha : a ^ N = 0) :
    evalT N (evalNegHom (exp ℚ)) a = IsNilpotent.exp (-a) := by
  have hna : (-a) ^ N = 0 := by rw [neg_pow, ha, mul_zero]
  rw [evalT_eq_sum, IsNilpotent.exp_eq_sum hna]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : (-a) ^ i = ((-1 : ℚ) ^ i) • a ^ i := by
    rw [neg_pow, Algebra.smul_def, map_pow, map_neg, map_one]
  rw [evalNegHom, coeff_rescale, coeff_exp, key, smul_smul]
  congr 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
  ring

end Eval

/-! ### The power series identities `φ̃ β = e^{−z}` and `φ̃ β(−z) = 1` -/

/-- `β(z) = z/(e^z − 1) = Σ Bₙ zⁿ/n!` -/
noncomputable abbrev β : ℚ⟦X⟧ := bernoulliPowerSeries ℚ

/-- `φ̃(z) = (1 − e^{−z})/z = Σ (−1)ⁿ zⁿ/(n+1)!` -/
noncomputable def φt : ℚ⟦X⟧ := mk fun n => (-1 : ℚ) ^ n / (n + 1).factorial

theorem X_mul_φt : (X : ℚ⟦X⟧) * φt = 1 - evalNegHom (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, evalNegHom, coeff_rescale, coeff_exp, coeff_one]
    simp
  | succ n =>
    rw [coeff_succ_X_mul, map_sub, coeff_one, evalNegHom, coeff_rescale, coeff_exp, φt, coeff_mk]
    simp only [Nat.succ_ne_zero, ite_false, Algebra.algebraMap_self, RingHom.id_apply, pow_succ]
    ring

theorem φt_mul_β : φt * β = evalNegHom (exp ℚ) := by
  have h1 := X_mul_φt
  have h2 : β * (exp ℚ - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h3 : exp ℚ * evalNegHom (exp ℚ) = 1 := exp_mul_exp_neg_eq_one (A := ℚ)
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  linear_combination β * h1 + evalNegHom (exp ℚ) * h2 - β * h3

theorem φt_mul_βneg : φt * evalNegHom β = 1 := by
  have h1 := X_mul_φt
  have h4 : evalNegHom β * (evalNegHom (exp ℚ) - 1) = -X := by
    have := congrArg evalNegHom (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    rwa [map_mul, map_sub, map_one, evalNegHom_X] at this
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  linear_combination evalNegHom β * h1 - h4

/-! ### The gauge generator at all orders -/

section Gauge

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- `ad_A = L_A − R_A` as an operator on `R`. -/
noncomputable def adOp (A : R) : Module.End ℚ R := LinearMap.mulLeft ℚ A - LinearMap.mulRight ℚ A

/-- The generator `W = β(ad_A) X − β(−ad_A) Y`, truncated at a nilpotency order `N` of `ad_A`. -/
noncomputable def genB (N : ℕ) (A X Y : R) : R :=
  evalT N β (adOp A) X - evalT N (evalNegHom β) (adOp A) Y

/-- `dexp_A W = e^A φ̃(ad_A) W`. -/
noncomputable def dexpB (N : ℕ) (A W : R) : R :=
  IsNilpotent.exp A * evalT N φt (adOp A) W

private theorem nil_left {A : R} (hA : IsNilpotent A) : IsNilpotent (LinearMap.mulLeft ℚ A) := by
  obtain ⟨n, hn⟩ := hA
  exact ⟨n, by rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero]⟩

private theorem nil_right {A : R} (hA : IsNilpotent A) : IsNilpotent (LinearMap.mulRight ℚ A) := by
  obtain ⟨n, hn⟩ := hA
  exact ⟨n, by rw [LinearMap.pow_mulRight, hn, LinearMap.mulRight_zero_eq_zero]⟩

private theorem exp_mulRight {A : R} (hA : IsNilpotent A) (X : R) :
    IsNilpotent.exp (LinearMap.mulRight ℚ A) X = X * IsNilpotent.exp A := by
  obtain ⟨n, hn⟩ := hA
  have hR : LinearMap.mulRight ℚ A ^ n = 0 := by
    rw [LinearMap.pow_mulRight, hn, LinearMap.mulRight_zero_eq_zero]
  rw [IsNilpotent.exp_eq_sum hR, IsNilpotent.exp_eq_sum hn, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.pow_mulRight, LinearMap.mulRight_apply, mul_smul_comm]

private theorem exp_mulLeft {A : R} (hA : IsNilpotent A) (Z : R) :
    IsNilpotent.exp (LinearMap.mulLeft ℚ A) Z = IsNilpotent.exp A * Z := by
  obtain ⟨n, hn⟩ := hA
  have hL : LinearMap.mulLeft ℚ A ^ n = 0 := by
    rw [LinearMap.pow_mulLeft, hn, LinearMap.mulLeft_zero_eq_zero]
  rw [IsNilpotent.exp_eq_sum hL, IsNilpotent.exp_eq_sum hn, LinearMap.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, smul_mul_assoc]

/-- conjugation: `e^{−A} X e^{A} = e^{−ad_A} X` -/
private theorem conj_exp {A : R} (hA : IsNilpotent A) (X : R) :
    IsNilpotent.exp (-A) * (X * IsNilpotent.exp A) = IsNilpotent.exp (-adOp A) X := by
  have hc : Commute (-LinearMap.mulLeft ℚ A) (LinearMap.mulRight ℚ A) :=
    (LinearMap.commute_mulLeft_right (R := ℚ) A A).neg_left
  have e : -adOp A = -LinearMap.mulLeft ℚ A + LinearMap.mulRight ℚ A := by
    simp only [adOp]; abel
  have hneg : -LinearMap.mulLeft ℚ A = LinearMap.mulLeft ℚ (-A) := by
    ext Z; simp
  rw [e, IsNilpotent.exp_add_of_commute hc (nil_left hA).neg (nil_right hA), mul_apply_eq_comp,
    exp_mulRight hA, hneg, exp_mulLeft hA.neg]

/-- **The lattice gauge generator at all orders**: for nilpotent `A`,
`X e^A − e^A Y = e^A φ̃(ad_A) (β(ad_A) X − β(−ad_A) Y)`. -/
theorem gauge_generator_bernoulli {A : R} (hA : IsNilpotent A) {N : ℕ} (hN0 : 0 < N)
    (hN : adOp A ^ N = 0) (X Y : R) :
    X * IsNilpotent.exp A - IsNilpotent.exp A * Y = dexpB N A (genB N A X Y) := by
  have key : IsNilpotent.exp (-A) * (X * IsNilpotent.exp A) - Y =
      evalT N φt (adOp A) (genB N A X Y) := by
    rw [conj_exp hA, genB, map_sub, ← mul_apply_eq_comp (evalT N φt (adOp A)),
      ← mul_apply_eq_comp (evalT N φt (adOp A)), ← evalT_mul hN, ← evalT_mul hN, φt_mul_β,
      φt_mul_βneg, evalT_exp_neg hN, evalT_one hN0, one_apply_eq_self]
  rw [dexpB, ← key, mul_sub, ← mul_assoc, IsNilpotent.exp_mul_exp_neg_self hA, one_mul]

end Gauge

/-! ### Agreement with card 133 through cubic order -/

section Cubic

variable {R : Type*} [Ring R] [Algebra ℚ R]
variable (I : TwoSidedIdeal R) (h3 : ∀ x y z, x ∈ I → y ∈ I → z ∈ I → x * y * z = 0)
variable {A : R} (hA : A ∈ I)
include h3 hA

omit [Algebra ℚ R] in
private theorem kill' (u : R) :
    A * (A * (A * u)) = 0 ∧ A * (A * (u * A)) = 0 ∧ A * (u * (A * A)) = 0 ∧ u * (A * (A * A)) = 0 := by
  have uA : u * A ∈ I := I.mul_mem_left u A hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, h3 A A A hA hA hA, zero_mul]
  · rw [← mul_assoc, h3 A A (u * A) hA hA uA]
  · rw [← mul_assoc u, ← mul_assoc, h3 A (u * A) A hA uA hA]
  · rw [← mul_assoc, ← mul_assoc, h3 (u * A) A A uA hA hA]

/-- `ad_A³ = 0` in the cubic truncation. -/
theorem adOp_cube : adOp A ^ 3 = 0 := by
  ext Z
  obtain ⟨k1, k2, k3, k4⟩ := kill' I h3 hA Z
  simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, adOp, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.zero_apply, mul_sub, sub_mul,
    mul_assoc, k1, k2, k3, k4]
  noncomm_ring

/-- **Through cubic order, the Bernoulli generator is card 133's `gen`.** -/
theorem genB_eq_gen (X Y : R) : genB 3 A X Y = gen A X Y := by
  obtain ⟨kX1, kX2, kX3, kX4⟩ := kill' I h3 hA X
  obtain ⟨kY1, kY2, kY3, kY4⟩ := kill' I h3 hA Y
  simp only [genB, evalT_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    LinearMap.add_apply, LinearMap.smul_apply, pow_succ, pow_zero, one_mul, mul_apply_eq_comp,
    adOp, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    one_apply_eq_self, evalNegHom, coeff_rescale, β, bernoulliPowerSeries, coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply, bernoulli_zero, bernoulli_one, bernoulli_two,
    gen, mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add, mul_assoc]
  norm_num
  module

/-- **Through cubic order, `e^A φ̃(ad_A)` is card 133's `dexp`** (the derivative of `exp`). -/
theorem dexpB_eq_dexp (W : R) : dexpB 3 A W = dexp A W := by
  obtain ⟨k1, k2, k3, -⟩ := kill' I h3 hA W
  have hA3 : A ^ 3 = 0 := by rw [pow_succ, pow_two]; exact h3 A A A hA hA hA
  simp only [dexpB, IsNilpotent.exp_eq_sum hA3, evalT_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, LinearMap.add_apply, LinearMap.smul_apply, pow_succ,
    pow_zero, one_mul, mul_apply_eq_comp, adOp, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, one_apply_eq_self, φt, coeff_mk, dexp, mul_sub, sub_mul,
    mul_add, add_mul, smul_sub, smul_add, mul_assoc, smul_mul_assoc, mul_smul_comm, k1, k2, k3,
    mul_zero, smul_zero]
  norm_num
  module

end Cubic

end SRFormal.HDA
