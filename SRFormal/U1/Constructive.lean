/-
# The winding is computable (P3 Thm 4.9 at U(1))

P3 Thm 4.9 reads the charge off the lift as the winding `w(θ) = (θ_N − θ_0)/2π` of the lifted
gauge transformation. This file gives that computation as an executable function.

Real numbers are not computable, so a lift is given *in turns*: `θ_j = 2π τ_j` with
`τ : ℤ → ℚ`. `windingTurns N τ` is the integer `⌊τ_N − τ_0⌋`. When `θ = 2πτ` is a lifted gauge
transformation, this is its winding number (`winding_eq_windingTurns`); in particular it is
`n` for the winding-`n` lift `τ_j = nj/N` (`windingTurns_thetaM`).
-/
import SRFormal.U1.Gauge

namespace SRFormal.U1

variable {N : ℕ} [NeZero N]

/-- The winding of a lift given in turns, `θ_j = 2π τ_j`: the integer `⌊τ_N − τ_0⌋`. -/
def windingTurns (N : ℕ) (τ : ℤ → ℚ) : ℤ := ⌊τ N - τ 0⌋

omit [NeZero N] in
/-- For a lifted gauge transformation `θ = 2πτ`, `windingTurns` computes the winding number. -/
theorem winding_eq_windingTurns (τ : ℤ → ℚ)
    (hθ : (fun j => 2 * Real.pi * (τ j : ℝ)) ∈ gaugeGroup N) :
    winding (⟨_, hθ⟩ : gaugeGroup N) = windingTurns N τ := by
  have h := winding_eq_div (⟨_, hθ⟩ : gaugeGroup N)
  simp only at h
  have h' : ((τ N - τ 0 : ℚ) : ℝ) = (winding (⟨_, hθ⟩ : gaugeGroup N) : ℝ) := by
    rw [h]; push_cast; field_simp [Real.pi_ne_zero]
  have hq : τ N - τ 0 = (winding (⟨_, hθ⟩ : gaugeGroup N) : ℚ) := by exact_mod_cast h'
  rw [windingTurns, hq, Int.floor_intCast]

/-- The winding-`n` lift `θ⁽ⁿ⁾_j = 2πnj/N`, in turns `τ_j = nj/N`, has computed winding `n`. -/
theorem windingTurns_thetaM (n : ℤ) : windingTurns N (fun j => n * j / N) = n := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [windingTurns, Int.cast_natCast, Int.cast_zero, mul_zero, zero_div, sub_zero]
  rw [mul_div_cancel_right₀ _ hN, Int.floor_intCast]

omit [NeZero N] in
/-- The lift `θ⁽ⁿ⁾` written in turns is `2π·(nj/N)`; this links `windingTurns_thetaM` to
`winding (thetaHom N n) = n`. -/
theorem thetaM_eq_turns (n j : ℤ) :
    thetaM N n j = 2 * Real.pi * (((n * j / N : ℚ)) : ℝ) := by
  simp only [thetaM]; push_cast; ring

/-- The winding-3 lift on `C_5`. -/
example : windingTurns 5 (fun j => (3 : ℤ) * j / (5 : ℕ)) = 3 := windingTurns_thetaM 3

/-- The winding of a lift with an arbitrary periodic perturbation, on `C_4`: `τ_j = 2j/4 + p_j`
with `p` of period `4`. -/
def perturbedLift (j : ℤ) : ℚ := 2 * j / 4 + (if j % 4 = 1 then 1 / 3 else if j % 4 = 2 then -1 / 7 else 0)

#eval windingTurns 5 (fun j => 3 * j / 5)     -- 3
#eval windingTurns 7 (fun j => -2 * j / 7)    -- -2
#eval windingTurns 4 perturbedLift             -- 2

end SRFormal.U1
