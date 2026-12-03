/-
# The perturbed retract without `K² = 0` (P2 §sec:sdr-lift, text of 2 December)

P2: "The replacement $\hat K\mapsto\hat K\partial\hat K$ preserves these identities and yields
$\hat K^{2}=0$. The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
$\hat K^{2}=0$, which only $K_\delta$ requires."

* `pδ_iδ_of_noKK`: for data with `p i = 1`, `K i = 0`, `p K = 0` (no `K² = 0`), and
  `𝒜 = (1 + δK)⁻¹ δ`, `p_δ i_δ = 1 + p 𝒜 K K 𝒜 i`. So (SDR1) for the perturbed data uses `K² = 0`.
* `Counterexample`: a graded complex of dimension 6 over `ℚ` (degrees −1, …, 2) with an SDR onto
  a 2-dimensional complex in which `K² ≠ 0` but (SDR2), `K i = 0`, `p K = 0` hold, and a degree-1
  perturbation with `(∂ + δ)² = 0`, for which `i_δ`, `p_δ` are chain maps, `(∂_B^δ)² = 0` and the
  perturbed homotopy identity holds, but `p_δ i_δ = ½ · 1 ≠ 1`.

So the sentence holds for the chain-map properties, `(∂_B^δ)² = 0` and (SDR2), and fails for
(SDR1) `p_δ i_δ = 1`; the replacement `K ↦ K∂K` (card 53, `SDR.ofNoKK`) is needed for it.
-/
import Mathlib

namespace SRFormal

namespace NoKK

/-! ### The identity `p_δ i_δ = 1 + p 𝒜 K K 𝒜 i` -/

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- For `p i = 1`, `K i = 0`, `p K = 0`, with `i_δ = i − K𝒜i` and `p_δ = p − p𝒜K`:
`p_δ i_δ = 1 + p𝒜KK𝒜i`. No `K² = 0` is assumed. -/
theorem pδ_iδ_of_noKK (i : B →ₗ[R] A) (p : A →ₗ[R] B) (K 𝒜 : A →ₗ[R] A)
    (p_i : p ∘ₗ i = LinearMap.id) (K_i : K ∘ₗ i = 0) (p_K : p ∘ₗ K = 0) :
    (p - p ∘ₗ 𝒜 ∘ₗ K) ∘ₗ (i - K ∘ₗ 𝒜 ∘ₗ i) =
      LinearMap.id + p ∘ₗ 𝒜 ∘ₗ (K ∘ₗ K) ∘ₗ 𝒜 ∘ₗ i := by
  ext b
  have h1 : p (i b) = b := by simpa using LinearMap.congr_fun p_i b
  have h2 : K (i b) = 0 := by simpa using LinearMap.congr_fun K_i b
  have h3 : ∀ y, p (K y) = 0 := fun y => by simpa using LinearMap.congr_fun p_K y
  simp [h1, h2, h3]

/-! ### The counterexample -/

/-- Basis `b₀, b₁, u, v, s, t` in degrees `0, 1, −1, 0, 1, 2`; `∂ b₀ = b₁`, `∂ u = v`, `∂ s = t`. -/
def d : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0]

/-- `K v = u`, `K s = v`, `K t = s` (degree −1); `K² s = u`, `K² t = v`. -/
def K : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0]

/-- The perturbation `δ = N∂ − ∂N − N∂N` for the degree-0 `N` with `N v = b₀`, `N b₁ = −s`
(so `∂ + δ = (1 + N) ∂ (1 + N)⁻¹`); degree 1. -/
def δ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 0]

def i : Matrix (Fin 6) (Fin 2) ℚ :=
  !![1, 0; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0]

def p : Matrix (Fin 2) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0]

def dB : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- `(1 + δK)⁻¹`. -/
def X : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, -1, 0, 0;
     0, 1, 0, 0, 1/2, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1/2, 0;
     0, 0, 0, 0, 0, 1]

/-- `𝒜 = (1 + δK)⁻¹ δ` and the perturbed data. -/
def Aop : Matrix (Fin 6) (Fin 6) ℚ := X * δ
def iδ : Matrix (Fin 6) (Fin 2) ℚ := i - K * Aop * i
def pδ : Matrix (Fin 2) (Fin 6) ℚ := p - p * Aop * K
def Kδ : Matrix (Fin 6) (Fin 6) ℚ := K - K * Aop * K
def dBδ : Matrix (Fin 2) (Fin 2) ℚ := dB + p * Aop * i

/-- Entrywise check of a matrix identity. -/
macro "mat_check" : tactic => `(tactic| (ext a b; fin_cases a <;> fin_cases b <;>
  simp [d, K, δ, i, p, dB, X, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num <;>
  decide))

/-! The hypotheses: an SDR except for `K² = 0`, and a perturbation with `(∂ + δ)² = 0` and
`1 + δK` invertible. -/

theorem d_sq : d * d = 0 := by mat_check
theorem dB_sq : dB * dB = 0 := by mat_check
theorem i_chain : d * i = i * dB := by mat_check
theorem p_chain : dB * p = p * d := by mat_check
theorem p_i : p * i = 1 := by mat_check
theorem homotopy : 1 - i * p = d * K + K * d := by mat_check
theorem K_i : K * i = 0 := by mat_check
theorem p_K : p * K = 0 := by mat_check
theorem pert_sq : (d + δ) * (d + δ) = 0 := by mat_check
theorem X_left : X * (1 + δ * K) = 1 := by mat_check
theorem X_right : (1 + δ * K) * X = 1 := by mat_check

/-- `K² ≠ 0`. -/
theorem K_sq_ne_zero : K * K ≠ 0 := by
  intro h
  have := congrFun (congrFun h 2) 4
  simp [K, Matrix.mul_apply, Fin.sum_univ_succ] at this

/-! The perturbed data, computed. -/

theorem Aop_eq : Aop = !![0, 0, 1, 0, 0, 0; -1/2, 0, 0, -1/2, 0, 0; 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0; -1/2, 0, 0, 1/2, 0, 0; 0, 1, 0, 0, 0, 0] := by
  unfold Aop; mat_check

theorem iδ_eq : iδ = !![1, 0; 0, 1; 0, 0; 1/2, 0; 0, -1; 0, 0] := by
  unfold iδ; rw [Aop_eq]; mat_check

theorem pδ_eq : pδ = !![1, 0, 0, -1, 0, 0; 0, 1, 0, 0, 1/2, 0] := by
  unfold pδ; rw [Aop_eq]; mat_check

theorem Kδ_eq : Kδ = !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1/2, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0] := by
  unfold Kδ; rw [Aop_eq]; mat_check

theorem dBδ_eq : dBδ = !![0, 0; 1/2, 0] := by
  unfold dBδ; rw [Aop_eq]; mat_check

theorem pert_eq : d + δ = !![0, 0, 1, 0, 0, 0; 1, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0; -1, 0, 0, 1, 0, 0; 0, 1, 0, 0, 1, 0] := by
  mat_check

/-- The perturbed `i_δ`, `p_δ`, `∂_B^δ` and `K_δ` satisfy the chain-map conditions,
`(∂_B^δ)² = 0` and (SDR2). -/
theorem iδ_chain : (d + δ) * iδ = iδ * dBδ := by
  rw [pert_eq, iδ_eq, dBδ_eq]; mat_check
theorem pδ_chain : dBδ * pδ = pδ * (d + δ) := by
  rw [pert_eq, pδ_eq, dBδ_eq]; mat_check
theorem dBδ_sq : dBδ * dBδ = 0 := by
  rw [dBδ_eq]; mat_check
theorem homotopyδ : 1 - iδ * pδ = (d + δ) * Kδ + Kδ * (d + δ) := by
  rw [pert_eq, iδ_eq, pδ_eq, Kδ_eq]; mat_check

/-- **(SDR1) fails**: `p_δ i_δ = ½ · 1`. -/
theorem pδ_iδ : pδ * iδ = (1 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [pδ_eq, iδ_eq]; mat_check

theorem pδ_iδ_ne_one : pδ * iδ ≠ 1 := by
  rw [pδ_iδ]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

/-- **The side conditions (SDR3) fail too**: `K_δ i_δ ≠ 0`, `p_δ K_δ ≠ 0`, `K_δ² ≠ 0`. -/
theorem Kδ_iδ_ne_zero : Kδ * iδ ≠ 0 := by
  rw [Kδ_eq, iδ_eq]
  intro h
  have := congrFun (congrFun h 2) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ] at this

theorem pδ_Kδ_ne_zero : pδ * Kδ ≠ 0 := by
  rw [pδ_eq, Kδ_eq]
  intro h
  have := congrFun (congrFun h 0) 4
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ] at this

theorem Kδ_sq_ne_zero : Kδ * Kδ ≠ 0 := by
  rw [Kδ_eq]
  intro h
  have := congrFun (congrFun h 2) 4
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ] at this

end NoKK

end SRFormal
