/-
# The action on C_N (P1 §4.3–4.4, eq. DEC-action, Lem pairing (ii))

A `𝔲(1)`-valued 1-cochain `A = i a` is recorded by its real coefficient `a : Fin N → ℝ`
(`𝔲(1) = iℝ ≅ ℝ`), so `‖A‖² = Σ_j a_j²` and `A + i dφ` is `a + dφ`.

* `actionDEC φ = ½ Σ_j (φ_{j+1} − φ_j)² = ½ φᵀ Δ₀ φ` (P1 eq. DEC-action).
* `action a = ½ ‖a‖²`, and `S[h + dφ] = S[h] + S_DEC[φ]` for every harmonic `h`: the cross
  term vanishes because `im d ⟂ ker dᵀ`. In particular for the winding-`n` background `A⁽ⁿ⁾`.
* `S[A⁽ⁿ⁾] = 2π²n²/N = ½ N a² n²` with `a = 2π/N` (P1 Lem pairing (ii)).
-/
import SRFormal.U1.Hodge

namespace SRFormal.U1

open Matrix

variable {N : ℕ} [NeZero N]

/-- The DEC action `S_DEC[φ] = ½ Σ_j (φ_{j+1} − φ_j)²`. -/
noncomputable def actionDEC (φ : Fin N → ℝ) : ℝ := (1 / 2) * ∑ j, (φ (j + 1) - φ j) ^ 2

/-- The action `S[A] = ½ ‖A‖²` of a connection, in terms of its real coefficient. -/
noncomputable def action (a : Fin N → ℝ) : ℝ := (1 / 2) * ∑ j, a j ^ 2

/-- The winding-`n` flat connection `A⁽ⁿ⁾_j = (2πn/N)·i` (P1 eq. flat-connection-CN), recorded by
its real coefficient `2πn/N` on every edge. -/
noncomputable def windingConn (N : ℕ) (n : ℤ) : Fin N → ℝ := const N (2 * Real.pi * n / N)

/-- `Σ_j (φ_{j+1} − φ_j)² = φᵀ Δ₀ φ`. -/
theorem sum_sq_eq_lap0 (φ : Fin N → ℝ) :
    ∑ j, (φ (j + 1) - φ j) ^ 2 = φ ⬝ᵥ (lap0 N ℝ *ᵥ φ) := by
  rw [lap0, ← Matrix.mulVec_mulVec, ← incidence_dotProduct, incidence_mulVec]
  simp [dotProduct, sq]

/-- **P1 eq. (DEC-action).** `S_DEC[φ] = ½ φᵀ Δ₀ φ`. -/
theorem actionDEC_eq (φ : Fin N → ℝ) : actionDEC φ = (1 / 2) * (φ ⬝ᵥ (lap0 N ℝ *ᵥ φ)) := by
  rw [actionDEC, sum_sq_eq_lap0]

/-- `Δ₀` is positive semidefinite: `φᵀ Δ₀ φ ≥ 0`. -/
theorem lap0_nonneg (φ : Fin N → ℝ) : 0 ≤ φ ⬝ᵥ (lap0 N ℝ *ᵥ φ) := by
  rw [← sum_sq_eq_lap0]; positivity

/-- The winding backgrounds are harmonic. -/
theorem windingConn_harmonic (n : ℤ) : (incidence N ℝ)ᵀ *ᵥ windingConn N n = 0 :=
  (incidence_transpose_mulVec_eq_zero_iff _).mpr ⟨_, rfl⟩

/-- **The cross term vanishes.** For harmonic `h`, `S[h + dφ] = S[h] + S_DEC[φ]`. -/
theorem action_harmonic_add_exact (h φ : Fin N → ℝ) (hh : (incidence N ℝ)ᵀ *ᵥ h = 0) :
    action (h + incidence N ℝ *ᵥ φ) = action h + actionDEC φ := by
  have hcross := exact_dotProduct_harmonic φ h hh
  rw [incidence_mulVec] at hcross
  simp only [dotProduct] at hcross
  simp only [action, actionDEC, Pi.add_apply, incidence_mulVec, add_sq, Finset.sum_add_distrib]
  have : ∑ j, 2 * h j * (φ (j + 1) - φ j) = 0 := by
    rw [show (0 : ℝ) = 2 * 0 by ring, ← hcross, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  ring

/-- `S[A⁽ⁿ⁾ + i dφ] = ½ ‖A⁽ⁿ⁾‖² + S_DEC[φ]`. -/
theorem action_windingConn_add_exact (n : ℤ) (φ : Fin N → ℝ) :
    action (windingConn N n + incidence N ℝ *ᵥ φ) = action (windingConn N n) + actionDEC φ :=
  action_harmonic_add_exact _ φ (windingConn_harmonic n)

/-- **P1 Lem pairing (ii).** `S[A⁽ⁿ⁾] = ½ ‖A⁽ⁿ⁾‖² = 2π²n²/N`. -/
theorem action_windingConn (n : ℤ) : action (windingConn N n) = 2 * Real.pi ^ 2 * n ^ 2 / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [action, windingConn, const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **P1 Lem pairing (ii), second form.** `S[A⁽ⁿ⁾] = ½ N a² n²` with `a = 2π/N`. -/
theorem action_windingConn_lattice (n : ℤ) :
    action (windingConn N n) = (1 / 2) * N * (2 * Real.pi / N) ^ 2 * n ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [action_windingConn]
  field_simp

end SRFormal.U1
