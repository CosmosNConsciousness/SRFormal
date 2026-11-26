/-
Stage 21, M4 (card 140): the closure of the lattice gauge algebra, abstractly.

In any ℚ-algebra, let `D` be ℚ-linear with `D 1 = 0`, the even Leibniz rule for left factors `P` and
`e^P`, the odd one for left factors `C_s`, `C_t` (Grassmann-odd ghosts), and
`D P = genB(P, C_s, C_t)` (card 136's generator), `D C = C²`. Then `D²(e^P) = 0` and `D² P = 0`.
With Grassmann-even ghosts (`D C = ½[C, C] = 0`, even Leibniz) instead, `D²(e^P)` equals
`C_s² e^P − 2 C_s e^P C_t + e^P C_t²`, which is `(C_s − C_t)²` at `P = 0` and non-zero for `gl₂`.
-/
import SRFormal.HDA.DexpDerivation

namespace SRFormal.BV

open SRFormal.HDA PowerSeries

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- `dexp_P` is injective -/
theorem dexpB_injective {P : R} (hP : IsNilpotent P) {N : ℕ} (hN0 : 0 < N) (hN : adOp P ^ N = 0)
    {W : R} (h : dexpB N P W = 0) : W = 0 := by
  have h1 : evalT N φt (adOp P) W = 0 := by
    have := congrArg (IsNilpotent.exp (-P) * ·) h
    simp only [dexpB, ← mul_assoc, mul_zero] at this
    have e : IsNilpotent.exp (-P) * IsNilpotent.exp P = 1 := by
      have := IsNilpotent.exp_mul_exp_neg_self hP.neg
      rwa [neg_neg] at this
    rwa [e, one_mul] at this
  have hinv : evalT N (evalNegHom β) (adOp P) (evalT N φt (adOp P) W) = W := by
    rw [← mul_apply_eq_comp, ← evalT_mul hN, mul_comm, φt_mul_βneg, evalT_one hN0,
      one_apply_eq_self]
  rw [← hinv, h1, map_zero]

/-- **Closure with odd ghosts**: `D²(e^P) = 0`. -/
theorem closure_exp (D : R →ₗ[ℚ] R) {P Cs Ct : R} (hP : IsNilpotent P) {N : ℕ} (hN0 : 0 < N)
    (hN : adOp P ^ N = 0) (h1 : D 1 = 0) (hPl : ∀ X, D (P * X) = D P * X + P * D X)
    (hEl : ∀ X, D (IsNilpotent.exp P * X) = D (IsNilpotent.exp P) * X + IsNilpotent.exp P * D X)
    (hCs : ∀ X, D (Cs * X) = D Cs * X - Cs * D X)
    (hDP : D P = genB N P Cs Ct) (hDs : D Cs = Cs * Cs) (hDt : D Ct = Ct * Ct) :
    D (D (IsNilpotent.exp P)) = 0 := by
  have hE : D (IsNilpotent.exp P) = Cs * IsNilpotent.exp P - IsNilpotent.exp P * Ct := by
    rw [der_exp D hP h1 hPl hN, hDP, gauge_generator_bernoulli hP hN0 hN]
  rw [hE, map_sub, hCs, hEl, hE, hDs, hDt]
  noncomm_ring

/-- the even part: `D²` satisfies the Leibniz rule with left factor `P` when `D` maps `P` to an odd
element and has the odd rule for it -/
theorem closure_P (D : R →ₗ[ℚ] R) {P : R} (hP : IsNilpotent P) {N : ℕ} (hN0 : 0 < N)
    (hN : adOp P ^ N = 0) (h1 : D 1 = 0) (hPl : ∀ X, D (P * X) = D P * X + P * D X)
    (hDPl : ∀ X, D (D P * X) = D (D P) * X - D P * D X)
    (hE : D (D (IsNilpotent.exp P)) = 0) : D (D P) = 0 := by
  have hPl2 : ∀ X, (D ∘ₗ D) (P * X) = (D ∘ₗ D) P * X + P * (D ∘ₗ D) X := by
    intro X
    simp only [LinearMap.comp_apply]
    rw [hPl, map_add, hDPl, hPl]; abel
  have h12 : (D ∘ₗ D) 1 = 0 := by simp [h1]
  have := der_exp (D ∘ₗ D) hP h12 hPl2 hN
  rw [LinearMap.comp_apply, hE] at this
  exact dexpB_injective hP hN0 hN this.symm

/-- **With even ghosts the algebra does not close**: the defect of `D²(e^P)`. -/
theorem even_ghost_defect (D : R →ₗ[ℚ] R) {P Cs Ct : R}
    (hD : ∀ X Y, D (X * Y) = D X * Y + X * D Y)
    (hE : D (IsNilpotent.exp P) = Cs * IsNilpotent.exp P - IsNilpotent.exp P * Ct)
    (hs : D Cs = 0) (ht : D Ct = 0) :
    D (D (IsNilpotent.exp P)) = Cs * Cs * IsNilpotent.exp P - (2 : ℚ) • (Cs * IsNilpotent.exp P * Ct)
      + IsNilpotent.exp P * Ct * Ct := by
  rw [hE, map_sub, hD, hD, hE, hs, ht]
  simp only [zero_mul, zero_add, mul_zero, add_zero, mul_sub, sub_mul, two_smul, mul_assoc]
  abel

/-- at `P = 0` the defect is `(C_s − C_t)²`, which is `−1` for `C_s = E₁₂`, `C_t = E₂₁` in `gl₂(ℚ)` -/
theorem even_ghost_defect_ne_zero :
    let Cs : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let Ct : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
    Cs * Cs * 1 - (2 : ℚ) • (Cs * 1 * Ct) + 1 * Ct * Ct ≠ 0 := by
  intro Cs Ct h
  have := congrFun (congrFun h 0) 0
  simp [Cs, Ct] at this

end SRFormal.BV
