/-
# Plaquette holonomy with a third-order remainder in a Banach algebra (P2 Prop "Plaquette
holonomy", the O(A³) claim)

P2 Prop bch: U_x = e^{A(a)} e^{A(b)} e^{−A(a')} e^{−A(b')} satisfies, exactly through second order,
`log U_x = ℓ₁(A)(x) + ½ ℓ₂(A,A)(x) + ½[A(a) + A(b), ℓ₁(A)(x)] + O(A³)`, and the correction is of
third order in the lattice spacing under the scaling A = ε A_μ.

Card 75 proves the identity where the cubic terms vanish identically. Here the edge values lie in
a complete normed ℝ-algebra 𝔸 (a Lie algebra by the commutator), `exp` is the true exponential,
and the remainder is bounded: along the scaling A ↦ tA,

  `U_x(tA) − exp(ℓ₁(tA)(x) + ½ ℓ₂(tA,tA)(x) + ½[tA(a) + tA(b), ℓ₁(tA)(x)]) = O(t³)`  as t → 0.

Mathlib has no logarithm on a general Banach algebra, so the claim is stated in exponential
form: U_x = exp(F + ½[a + b, ℓ₁] + R) with R = O(t³) is equivalent, near t = 0, to the displayed
estimate.
-/
import SRFormal.HDA.Brackets
import Mathlib.Analysis.Normed.Algebra.Exponential

attribute [local instance 100] LieRing.ofAssociativeRing

open NormedSpace Asymptotics Filter Topology

namespace SRFormal.HDA

section Expansion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **Taylor's formula for exp to second order**: `exp y = 1 + y + ½y² + O(‖y‖³)`. -/
theorem exp_taylor2 [CompleteSpace 𝔸] :
    (fun y : 𝔸 => exp y - (1 + y + (2⁻¹ : ℝ) • (y * y))) =O[𝓝 0] fun y => ‖y‖ ^ 3 := by
  have hr : 0 < (expSeries ℝ 𝔸).radius := by rw [expSeries_radius_eq_top]; exact WithTop.top_pos
  have h := (hasFPowerSeriesAt_exp_zero_of_radius_pos hr).isBigO_sub_partialSum_pow 3
  convert h using 2 with y
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq, pow_succ,
    Nat.factorial]

/-- `f` agrees with `1 + t a + t² b` up to `O(t³)` at `t = 0`. -/
def Expands (f : ℝ → 𝔸) (a b : 𝔸) : Prop :=
  (fun t : ℝ => f t - (1 + t • a + (t ^ 2) • b)) =O[𝓝 0] fun t => t ^ 3

private theorem isBigO_pow_smul (k : ℕ) (v : 𝔸) :
    (fun t : ℝ => (t ^ (3 + k)) • v) =O[𝓝 0] fun t => t ^ 3 := by
  refine IsBigO.of_bound ‖v‖ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  have ht' : |t| ≤ 1 := by
    have := Metric.mem_ball.mp ht; rw [Real.dist_eq, sub_zero] at this; exact this.le
  rw [norm_smul, norm_pow, norm_pow, Real.norm_eq_abs, pow_add, mul_comm ‖v‖]
  gcongr
  calc |t| ^ 3 * |t| ^ k ≤ |t| ^ 3 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg t) ht'
    _ = |t| ^ 3 := mul_one _

private theorem poly_isBigO_one (a b : 𝔸) :
    (fun t : ℝ => (1 + t • a + (t ^ 2) • b : 𝔸)) =O[𝓝 0] fun _ => (1 : ℝ) :=
  ((by fun_prop : Continuous fun t : ℝ => (1 + t • a + (t ^ 2) • b : 𝔸)).tendsto 0).isBigO_one ℝ

private theorem isBigO_one_of_expands {f : ℝ → 𝔸} {a b : 𝔸} (hf : Expands f a b) :
    f =O[𝓝 0] fun _ => (1 : ℝ) := by
  have h3 : (fun t : ℝ => t ^ 3) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((continuous_pow 3).tendsto 0).isBigO_one ℝ
  exact ((hf.trans h3).add (poly_isBigO_one a b)).congr_left (fun t => sub_add_cancel _ _)

/-- Expansions multiply. -/
theorem Expands.mul {f g : ℝ → 𝔸} {a b c d : 𝔸} (hf : Expands f a b) (hg : Expands g c d) :
    Expands (fun t => f t * g t) (a + c) (b + d + a * c) := by
  have key : ∀ t : ℝ, f t * g t - (1 + t • (a + c) + (t ^ 2) • (b + d + a * c)) =
      (f t - (1 + t • a + (t ^ 2) • b)) * g t + (1 + t • a + (t ^ 2) • b) *
        (g t - (1 + t • c + (t ^ 2) • d)) + (t ^ (3 + 0)) • (a * d + b * c) +
        (t ^ (3 + 1)) • (b * d) := by
    intro t
    simp only [sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_add]
    module
  have h1 := IsBigO.mul (show (fun t : ℝ => f t - (1 + t • a + (t ^ 2) • b)) =O[𝓝 0]
    (fun t => t ^ 3) from hf) (isBigO_one_of_expands hg)
  have h2 := IsBigO.mul (poly_isBigO_one a b) (show (fun t : ℝ => g t - (1 + t • c + (t ^ 2) • d))
    =O[𝓝 0] (fun t => t ^ 3) from hg)
  have h := ((h1.congr_right (fun t => mul_one _)).add
    (h2.congr_right (fun t => one_mul _))).add (isBigO_pow_smul 0 (a * d + b * c)) |>.add
    (isBigO_pow_smul 1 (b * d))
  exact h.congr_left (fun t => (key t).symm)

/-- `exp(t a + t² b) = 1 + t a + t² (b + ½ a²) + O(t³)`. -/
theorem expands_exp [CompleteSpace 𝔸] (a b : 𝔸) :
    Expands (fun t => exp (t • a + (t ^ 2) • b)) a (b + (2⁻¹ : ℝ) • (a * a)) := by
  set Y : ℝ → 𝔸 := fun t => t • a + (t ^ 2) • b
  have hY : Tendsto Y (𝓝 0) (𝓝 0) := by
    have : Continuous Y := by fun_prop
    simpa [Y] using this.tendsto 0
  have h1 := exp_taylor2.comp_tendsto hY
  have h2 : (fun t => ‖Y t‖ ^ 3) =O[𝓝 0] fun t : ℝ => t ^ 3 := by
    refine IsBigO.of_bound ((‖a‖ + ‖b‖) ^ 3) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht' : |t| ≤ 1 := by
      have := Metric.mem_ball.mp ht; rw [Real.dist_eq, sub_zero] at this; exact this.le
    have hYt : ‖Y t‖ ≤ |t| * (‖a‖ + ‖b‖) := by
      calc ‖Y t‖ ≤ ‖t • a‖ + ‖(t ^ 2) • b‖ := norm_add_le _ _
        _ = |t| * ‖a‖ + |t| ^ 2 * ‖b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
        _ ≤ |t| * ‖a‖ + |t| * ‖b‖ := by
          gcongr
          calc |t| ^ 2 = |t| * |t| := sq _
            _ ≤ |t| * 1 := by gcongr
            _ = |t| := mul_one _
        _ = |t| * (‖a‖ + ‖b‖) := by ring
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    calc ‖Y t‖ ^ 3 ≤ (|t| * (‖a‖ + ‖b‖)) ^ 3 := by gcongr
      _ = (‖a‖ + ‖b‖) ^ 3 * |t| ^ 3 := by ring
  have key : ∀ t : ℝ, exp (Y t) - (1 + t • a + (t ^ 2) • (b + (2⁻¹ : ℝ) • (a * a))) =
      (exp (Y t) - (1 + Y t + (2⁻¹ : ℝ) • (Y t * Y t))) +
        (t ^ (3 + 0)) • ((2⁻¹ : ℝ) • (a * b + b * a)) + (t ^ (3 + 1)) • ((2⁻¹ : ℝ) • (b * b)) := by
    intro t
    simp only [Y, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add]
    module
  have h := ((h1.trans h2).add (isBigO_pow_smul 0 ((2⁻¹ : ℝ) • (a * b + b * a)))).add
    (isBigO_pow_smul 1 ((2⁻¹ : ℝ) • (b * b)))
  exact h.congr_left (fun t => (key t).symm)

theorem expands_exp_smul [CompleteSpace 𝔸] (X : 𝔸) :
    Expands (fun t => exp (t • X)) X ((2⁻¹ : ℝ) • (X * X)) := by
  have h := expands_exp X 0
  simp only [smul_zero, add_zero, zero_add] at h
  exact h

/-- **BCH to second order with an O(t³) remainder**, for four factors in a Banach algebra. -/
theorem bch4 [CompleteSpace 𝔸] (X₁ X₂ X₃ X₄ : 𝔸) :
    (fun t : ℝ => exp (t • X₁) * exp (t • X₂) * exp (t • X₃) * exp (t • X₄) -
        exp (t • (X₁ + X₂ + X₃ + X₄) + (t ^ 2) • ((2⁻¹ : ℝ) •
          (⁅X₁, X₂⁆ + ⁅X₁, X₃⁆ + ⁅X₁, X₄⁆ + ⁅X₂, X₃⁆ + ⁅X₂, X₄⁆ + ⁅X₃, X₄⁆))))
      =O[𝓝 0] fun t => t ^ 3 := by
  have hp := (((expands_exp_smul X₁).mul (expands_exp_smul X₂)).mul
    (expands_exp_smul X₃)).mul (expands_exp_smul X₄)
  have he := expands_exp (X₁ + X₂ + X₃ + X₄) ((2⁻¹ : ℝ) •
    (⁅X₁, X₂⁆ + ⁅X₁, X₃⁆ + ⁅X₁, X₄⁆ + ⁅X₂, X₃⁆ + ⁅X₂, X₄⁆ + ⁅X₃, X₄⁆))
  have hc : (2⁻¹ : ℝ) • (X₁ * X₁) + (2⁻¹ : ℝ) • (X₂ * X₂) + X₁ * X₂ + (2⁻¹ : ℝ) • (X₃ * X₃) +
      (X₁ + X₂) * X₃ + (2⁻¹ : ℝ) • (X₄ * X₄) + (X₁ + X₂ + X₃) * X₄ =
      (2⁻¹ : ℝ) • (⁅X₁, X₂⁆ + ⁅X₁, X₃⁆ + ⁅X₁, X₄⁆ + ⁅X₂, X₃⁆ + ⁅X₂, X₄⁆ + ⁅X₃, X₄⁆) +
        (2⁻¹ : ℝ) • ((X₁ + X₂ + X₃ + X₄) * (X₁ + X₂ + X₃ + X₄)) := by
    simp only [Ring.lie_def, mul_add, add_mul, smul_add, smul_sub]
    module
  unfold Expands at hp he
  rw [hc] at hp
  exact (hp.sub he).congr_left (fun t => by abel)

end Expansion

section Plaquette

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

namespace Precubical

variable (P : Precubical)

/-- The plaquette holonomy with the true exponential. -/
noncomputable def holonomyExp (A : P.X 1 → 𝔸) (x : P.X 2) : 𝔸 :=
  exp (A (P.ea x)) * exp (A (P.eb x)) * exp (-A (P.ea' x)) * exp (-A (P.eb' x))

/-- **P2 Prop "Plaquette holonomy and the discrete Maurer–Cartan expression"**, the O(A³) claim:
along the scaling A ↦ tA,
`U_x(tA) − exp(ℓ₁(tA)(x) + ½ ℓ₂(tA,tA)(x) + ½[tA(a) + tA(b), ℓ₁(tA)(x)]) = O(t³)`. -/
theorem bch_banach (A : P.X 1 → 𝔸) (x : P.X 2) :
    (fun t : ℝ => P.holonomyExp (t • A) x -
        exp (P.d1 (t • A) x + (2⁻¹ : ℝ) • P.l11 ℝ (t • A) (t • A) x +
          (2⁻¹ : ℝ) • ⁅(t • A) (P.ea x) + (t • A) (P.eb x), P.d1 (t • A) x⁆))
      =O[𝓝 0] fun t => t ^ 3 := by
  have h := bch4 (A (P.ea x)) (A (P.eb x)) (-A (P.ea' x)) (-A (P.eb' x))
  refine h.congr_left (fun t => ?_)
  have e1 : P.holonomyExp (t • A) x = exp (t • A (P.ea x)) * exp (t • A (P.eb x)) *
      exp (t • -A (P.ea' x)) * exp (t • -A (P.eb' x)) := by
    simp [holonomyExp, smul_neg]
  have e2 : P.d1 (t • A) x + (2⁻¹ : ℝ) • P.l11 ℝ (t • A) (t • A) x +
      (2⁻¹ : ℝ) • ⁅(t • A) (P.ea x) + (t • A) (P.eb x), P.d1 (t • A) x⁆ =
      t • (A (P.ea x) + A (P.eb x) + -A (P.ea' x) + -A (P.eb' x)) + (t ^ 2) • ((2⁻¹ : ℝ) •
        (⁅A (P.ea x), A (P.eb x)⁆ + ⁅A (P.ea x), -A (P.ea' x)⁆ + ⁅A (P.ea x), -A (P.eb' x)⁆ +
          ⁅A (P.eb x), -A (P.ea' x)⁆ + ⁅A (P.eb x), -A (P.eb' x)⁆ +
          ⁅-A (P.ea' x), -A (P.eb' x)⁆)) := by
    simp only [d1, l11, cup11, Pi.smul_apply, Pi.add_apply, Ring.lie_def, mul_add, add_mul,
      mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      mul_neg, neg_mul, smul_neg]
    module
  rw [e1, e2]

end Precubical

end Plaquette

end SRFormal.HDA
