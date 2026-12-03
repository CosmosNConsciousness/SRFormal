/-
# The perturbation lemma without `K² = 0` (P2 §6.6, sec:sdr-lift; card 185)

Homotopy-equivalence data `HEData`: chain complexes, chain maps `i`, `p` and `K` with
`1 − ip = ∂K + K∂` — no (SDR1) `pi = 1`, no side conditions `Ki = 0`, `pK = 0`, no `K² = 0`.
For a perturbation `δ` with `(∂ + δ)² = 0` and `1 + δK` invertible, the perturbed `i_δ`, `p_δ`,
`K_δ`, `∂_B^δ` are again such data (`HEData.Perturbation.perturbed`): `i_δ`, `p_δ` are chain
maps, `(∂_B^δ)² = 0` and `1 − i_δ p_δ = (∂ + δ)K_δ + K_δ(∂ + δ)`. The proofs are those of
`HPL/Lemma.lean`, which never use (SDR1), the side conditions or `K² = 0` for these four facts.
(Crainic, "On the perturbation lemma, and deformations", 2004, Main Lemma.)
-/
import SRFormal.SDR.Basic

namespace SRFormal

open LinearMap

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- Homotopy-equivalence data: an SDR without (SDR1), the side conditions and `K² = 0`. -/
structure HEData (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) where
  i : B →ₗ[R] A
  p : A →ₗ[R] B
  K : A →ₗ[R] A
  dA_sq : dA ∘ₗ dA = 0
  dB_sq : dB ∘ₗ dB = 0
  i_chain : dA ∘ₗ i = i ∘ₗ dB
  p_chain : dB ∘ₗ p = p ∘ₗ dA
  homotopy : LinearMap.id - i ∘ₗ p = dA ∘ₗ K + K ∘ₗ dA

namespace HEData

variable (S : HEData dA dB)

theorem dA_sq_apply (S : HEData dA dB) (x : A) : dA (dA x) = 0 := by
  simpa using LinearMap.congr_fun S.dA_sq x
theorem dB_sq_apply (S : HEData dA dB) (b : B) : dB (dB b) = 0 := by
  simpa using LinearMap.congr_fun S.dB_sq b
theorem i_chain_apply (b : B) : dA (S.i b) = S.i (dB b) := by
  simpa using LinearMap.congr_fun S.i_chain b
theorem p_chain_apply (x : A) : dB (S.p x) = S.p (dA x) := by
  simpa using LinearMap.congr_fun S.p_chain x
theorem homotopy_apply (x : A) : x - S.i (S.p x) = dA (S.K x) + S.K (dA x) := by
  simpa using LinearMap.congr_fun S.homotopy x
theorem homotopy' (x : A) : dA (S.K x) = x - S.i (S.p x) - S.K (dA x) := by
  have := S.homotopy_apply x
  linear_combination (norm := module) -this

/-- Every SDR is such data. -/
def ofSDR (S : SDR dA dB) : HEData dA dB :=
  ⟨S.i, S.p, S.K, S.dA_sq, S.dB_sq, S.i_chain, S.p_chain, S.homotopy⟩

end HEData

/-- A **perturbation** of an SDR: `δ` with `(∂_A + δ)² = 0` and a two-sided inverse `X` of
`id + δK`. -/
structure HEData.Perturbation (S : HEData dA dB) where
  δ : A →ₗ[R] A
  sq : (dA + δ) ∘ₗ (dA + δ) = 0
  X : A →ₗ[R] A
  X_left : X ∘ₗ (LinearMap.id + δ ∘ₗ S.K) = LinearMap.id
  X_right : (LinearMap.id + δ ∘ₗ S.K) ∘ₗ X = LinearMap.id

namespace HEData.Perturbation

variable {S : HEData dA dB} (P : S.Perturbation)

/-- `𝒜 = (id + δK)⁻¹ δ`. -/
def Aop : A →ₗ[R] A := P.X ∘ₗ P.δ

/-! ### Pointwise facts -/

theorem X_left_apply (y : A) : P.X y + P.X (P.δ (S.K y)) = y := by
  have := LinearMap.congr_fun P.X_left y
  simpa using this

theorem X_right_apply (y : A) : P.X y + P.δ (S.K (P.X y)) = y := by
  have := LinearMap.congr_fun P.X_right y
  simpa using this

/-- `(id + δK) 𝒜 = δ`. -/
theorem A1 (x : A) : P.Aop x + P.δ (S.K (P.Aop x)) = P.δ x := P.X_right_apply (P.δ x)

/-- `𝒜 (id + Kδ) = δ`. -/
theorem A2 (x : A) : P.Aop x + P.Aop (S.K (P.δ x)) = P.δ x := P.X_left_apply (P.δ x)

theorem sq_apply (x : A) : dA (P.δ x) + P.δ (dA x) + P.δ (P.δ x) = 0 := by
  have := LinearMap.congr_fun P.sq x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.zero_apply] at this
  rw [S.dA_sq_apply] at this
  linear_combination (norm := module) this

/-- `id + δK` is injective. -/
theorem injective (w : A) (hw : w + P.δ (S.K w) = 0) : w = 0 := by
  have := P.X_left_apply w
  rw [← this, ← map_add, hw, map_zero]

/-- `id + Kδ` is surjective: `y = u + Kδu` for `u = y − K𝒜y`. -/
theorem surj (y : A) : (y - S.K (P.Aop y)) + S.K (P.δ (y - S.K (P.Aop y))) = y := by
  have h := P.A1 y
  have : S.K (P.δ (y - S.K (P.Aop y))) = S.K (P.Aop y) := by
    rw [map_sub, ← h]; congr 1; abel
  rw [this]; abel

/-- **The key identity** `∂𝒜 + 𝒜∂ + 𝒜 i p 𝒜 = 0`. -/
theorem key (x : A) :
    dA (P.Aop x) + P.Aop (dA x) + P.Aop (S.i (S.p (P.Aop x))) = 0 := by
  -- first at points of the form `u + Kδu`
  have step : ∀ u : A, dA (P.Aop (u + S.K (P.δ u))) + P.Aop (dA (u + S.K (P.δ u))) +
      P.Aop (S.i (S.p (P.Aop (u + S.K (P.δ u))))) = 0 := by
    intro u
    have hA : P.Aop (u + S.K (P.δ u)) = P.δ u := by rw [map_add]; exact P.A2 u
    rw [hA]
    set w := dA (P.δ u) + P.Aop (dA (u + S.K (P.δ u))) + P.Aop (S.i (S.p (P.δ u))) with hw
    apply P.injective
    have e1 := P.A1 (dA u)
    have e2 := P.A1 (S.i (S.p (P.δ u)))
    have e3 := P.A1 (S.K (dA (P.δ u)))
    have e4 := P.A1 (P.δ u)
    have hK := S.homotopy' (P.δ u)
    have hsq := P.sq_apply u
    simp only [hw, map_add, map_sub, hK]
    linear_combination (norm := module) e1 + e4 - e3 + hsq
  have := step (x - S.K (P.Aop x))
  rwa [P.surj x] at this

theorem key' (x : A) : dA (P.Aop x) = - P.Aop (dA x) - P.Aop (S.i (S.p (P.Aop x))) := by
  have := P.key x
  linear_combination (norm := module) this

/-! ### The perturbed data -/

/-- `i_δ = i − K𝒜i`. -/
def iδ : B →ₗ[R] A := S.i - S.K ∘ₗ P.Aop ∘ₗ S.i
/-- `p_δ = p − p𝒜K`. -/
def pδ : A →ₗ[R] B := S.p - S.p ∘ₗ P.Aop ∘ₗ S.K
/-- `K_δ = K − K𝒜K`. -/
def Kδ : A →ₗ[R] A := S.K - S.K ∘ₗ P.Aop ∘ₗ S.K
/-- `∂_B^δ = ∂_B + p𝒜i`. -/
def dBδ : B →ₗ[R] B := dB + S.p ∘ₗ P.Aop ∘ₗ S.i

@[simp] theorem iδ_apply (b : B) : P.iδ b = S.i b - S.K (P.Aop (S.i b)) := rfl
@[simp] theorem pδ_apply (x : A) : P.pδ x = S.p x - S.p (P.Aop (S.K x)) := rfl
@[simp] theorem Kδ_apply (x : A) : P.Kδ x = S.K x - S.K (P.Aop (S.K x)) := rfl
@[simp] theorem dBδ_apply (b : B) : P.dBδ b = dB b + S.p (P.Aop (S.i b)) := rfl


/-- **The perturbed data without `K² = 0`, side conditions or (SDR1)**: `i_δ`, `p_δ` are chain
maps, `(∂_B^δ)² = 0`, and `K_δ` is a homotopy, `1 − i_δ p_δ = ∂K_δ + K_δ∂`. -/
def perturbed : HEData (dA + P.δ) P.dBδ where
  i := P.iδ
  p := P.pδ
  K := P.Kδ
  dA_sq := P.sq
  dB_sq := LinearMap.ext fun b => by
    have k := P.key (S.i b)
    have h1 := S.p_chain_apply (P.Aop (S.i b))
    have h2 := S.i_chain_apply b
    have e := congrArg S.p k
    simp only [map_add, map_zero] at e
    simp only [LinearMap.comp_apply, dBδ_apply, map_add, S.dB_sq_apply, LinearMap.zero_apply,
      h1, ← h2]
    linear_combination (norm := module) e
  i_chain := LinearMap.ext fun b => by
    have k := P.key (S.i b)
    have hK := S.homotopy' (P.Aop (S.i b))
    have a1 := P.A1 (S.i b)
    have h2 := S.i_chain_apply b
    have e := congrArg S.K k
    simp only [map_add, map_zero] at e
    simp only [LinearMap.comp_apply, LinearMap.add_apply, iδ_apply, dBδ_apply, map_sub, map_add,
      hK, ← h2]
    linear_combination (norm := module) e - a1
  p_chain := LinearMap.ext fun x => by
    have k := P.key (S.K x)
    have hK := S.homotopy_apply x
    have a2 := P.A2 x
    have e := congrArg S.p k
    have h1 := S.p_chain_apply (P.Aop (S.K x))
    simp only [map_add, map_zero] at e
    have e2 := congrArg S.p (congrArg P.Aop hK)
    simp only [map_add, map_sub] at e2 a2
    have e3 := congrArg S.p a2
    simp only [map_add] at e3
    simp only [LinearMap.comp_apply, LinearMap.add_apply, pδ_apply, dBδ_apply, map_sub, map_add,
      S.p_chain_apply]
    linear_combination (norm := module) e3 - e - e2
  homotopy := LinearMap.ext fun x => by
    have hK1 := S.homotopy' (P.Aop (S.K x))
    have hK0 := S.homotopy_apply x
    have hK2 := S.homotopy_apply (P.Aop (S.K x))
    have k := P.key (S.K x)
    have e := congrArg S.K k
    simp only [map_add, map_zero] at e
    have a1 := P.A1 (S.K x)
    have a2 := P.A2 x
    have e2 := congrArg S.K a2
    simp only [map_add] at e2
    have e3 := congrArg S.K (congrArg P.Aop hK0)
    simp only [map_add, map_sub] at e3
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
      iδ_apply, pδ_apply, Kδ_apply, map_sub, map_add, hK1]
    linear_combination (norm := module) hK0 + a1 + e2 - e3 - e

end HEData.Perturbation

end SRFormal
