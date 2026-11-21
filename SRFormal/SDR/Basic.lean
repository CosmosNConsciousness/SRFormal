/-
# Strong deformation retracts (P2 Def "Strong Deformation Retract", eqs. SDR1–SDR3)

A strong deformation retract between cochain complexes `(A, ∂_A)` and `(B, ∂_B)` consists of chain
maps `i : B → A`, `p : A → B` and a degree `−1` map `K : A → A` with

* (SDR1) `p ∘ i = id_B`,
* (SDR2) `id_A − i ∘ p = ∂_A K + K ∂_A`,
* (SDR3) `K ∘ i = 0`, `p ∘ K = 0`, `K ∘ K = 0`.

A complex is recorded by its total module with a square-zero differential. Degrees are recorded
separately by a `Grading`: a finite family of complete orthogonal idempotents `π n` (the
projections onto the degree-`n` pieces). `SDR.IsGraded` states the side conditions on degrees:
`∂` has degree `+1`, `i` and `p` degree `0`, and `K` degree `−1`.

The differentials are parameters, so that the perturbed SDR of the HPL (Stage 5) is an
`SDR (∂_A + δ) ∂_B'` of the same structure.
-/
import Mathlib

namespace SRFormal

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- A **strong deformation retract** of the complex `(A, dA)` onto the complex `(B, dB)`. -/
structure SDR (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) where
  /-- The inclusion `i : B → A`. -/
  i : B →ₗ[R] A
  /-- The projection `p : A → B`. -/
  p : A →ₗ[R] B
  /-- The chain homotopy `K : A → A`. -/
  K : A →ₗ[R] A
  dA_sq : dA ∘ₗ dA = 0
  dB_sq : dB ∘ₗ dB = 0
  /-- `i` is a chain map. -/
  i_chain : dA ∘ₗ i = i ∘ₗ dB
  /-- `p` is a chain map. -/
  p_chain : dB ∘ₗ p = p ∘ₗ dA
  /-- (SDR1) -/
  p_i : p ∘ₗ i = LinearMap.id
  /-- (SDR2) -/
  homotopy : LinearMap.id - i ∘ₗ p = dA ∘ₗ K + K ∘ₗ dA
  /-- (SDR3) -/
  K_i : K ∘ₗ i = 0
  p_K : p ∘ₗ K = 0
  K_K : K ∘ₗ K = 0

/-- A finite `ℤ`-grading of a module: complete orthogonal idempotents `π n`, of which only
finitely many are non-zero. `π n` is the projection onto the degree-`n` piece. -/
structure Grading (R : Type*) [CommRing R] (A : Type*) [AddCommGroup A] [Module R A] where
  π : ℤ → A →ₗ[R] A
  support : Finset ℤ
  π_eq_zero : ∀ n ∉ support, π n = 0
  sum_π : ∑ n ∈ support, π n = LinearMap.id
  π_comp_π : ∀ m n, π m ∘ₗ π n = if m = n then π n else 0

/-- `f : A → B` has degree `k`: it maps the degree-`n` piece into the degree-`(n+k)` piece. -/
def Grading.HasDegree (gA : Grading R A) (gB : Grading R B) (f : A →ₗ[R] B) (k : ℤ) : Prop :=
  ∀ n, f ∘ₗ gA.π n = gB.π (n + k) ∘ₗ f

/-- The degree side conditions of an SDR: `∂` of degree `+1`, `i`, `p` of degree `0`,
`K` of degree `−1`. -/
structure SDR.IsGraded {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} (S : SDR dA dB)
    (gA : Grading R A) (gB : Grading R B) : Prop where
  dA_deg : gA.HasDegree gA dA 1
  dB_deg : gB.HasDegree gB dB 1
  i_deg : gB.HasDegree gA S.i 0
  p_deg : gA.HasDegree gB S.p 0
  K_deg : gA.HasDegree gA S.K (-1)

namespace SDR

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} (S : SDR dA dB)

theorem p_i_apply (b : B) : S.p (S.i b) = b := by
  simpa using LinearMap.congr_fun S.p_i b

theorem homotopy_apply (a : A) : a - S.i (S.p a) = dA (S.K a) + S.K (dA a) := by
  simpa using LinearMap.congr_fun S.homotopy a

theorem K_i_apply (b : B) : S.K (S.i b) = 0 := by simpa using LinearMap.congr_fun S.K_i b
theorem p_K_apply (a : A) : S.p (S.K a) = 0 := by simpa using LinearMap.congr_fun S.p_K a
theorem K_K_apply (a : A) : S.K (S.K a) = 0 := by simpa using LinearMap.congr_fun S.K_K a

end SDR

end SRFormal
