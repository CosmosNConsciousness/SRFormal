/-
# The Homological Perturbation Lemma (P2 Thm "Homological Perturbation Lemma (HPL)")

Let `S = (i, p, K)` be an SDR of `(A, ∂_A)` onto `(B, ∂_B)` (card 32), and `δ` a perturbation
with `(∂_A + δ)² = 0` such that `id + δK` is invertible, with inverse `X`. Put `𝒜 := Xδ`. Then

* `i_δ = (id + Kδ)⁻¹ i = i − K𝒜i`,
* `p_δ = p (id + δK)⁻¹ = p − p𝒜K`,
* `K_δ = K (id + δK)⁻¹ = K − K𝒜K`,
* `∂_B^δ = ∂_B + p (id + δK)⁻¹ δ i = ∂_B + p𝒜i`

form an SDR of `(A, ∂_A + δ)` onto `(B, ∂_B^δ)` (`SDR.Perturbation.perturbed`).

The proof is algebraic. The key identity is `∂𝒜 + 𝒜∂ = −𝒜 i p 𝒜` (`key`), obtained by
multiplying `∂𝒜 + 𝒜∂ + 𝒜ip𝒜` by `id + δK` on the left and `id + Kδ` on the right.

When `δK` is nilpotent, `(id + δK)⁻¹ = Σ_{k<n} (−δK)^k` and `(id + Kδ)⁻¹ = Σ_{k<n+1} (−Kδ)^k`,
so the perturbed data are the geometric series of the paper (`ofNilpotent`).
-/
import SRFormal.SDR.Basic

namespace SRFormal

open LinearMap

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

namespace SDR

theorem dA_sq_apply (S : SDR dA dB) (x : A) : dA (dA x) = 0 := by
  simpa using LinearMap.congr_fun S.dA_sq x

theorem dB_sq_apply (S : SDR dA dB) (b : B) : dB (dB b) = 0 := by
  simpa using LinearMap.congr_fun S.dB_sq b

theorem i_chain_apply (S : SDR dA dB) (b : B) : dA (S.i b) = S.i (dB b) := by
  simpa using LinearMap.congr_fun S.i_chain b

theorem p_chain_apply (S : SDR dA dB) (x : A) : dB (S.p x) = S.p (dA x) := by
  simpa using LinearMap.congr_fun S.p_chain x

theorem homotopy' (S : SDR dA dB) (x : A) : dA (S.K x) = x - S.i (S.p x) - S.K (dA x) := by
  have := S.homotopy_apply x
  linear_combination (norm := module) -this

end SDR

/-- A **perturbation** of an SDR: `δ` with `(∂_A + δ)² = 0` and a two-sided inverse `X` of
`id + δK`. -/
structure SDR.Perturbation (S : SDR dA dB) where
  δ : A →ₗ[R] A
  sq : (dA + δ) ∘ₗ (dA + δ) = 0
  X : A →ₗ[R] A
  X_left : X ∘ₗ (LinearMap.id + δ ∘ₗ S.K) = LinearMap.id
  X_right : (LinearMap.id + δ ∘ₗ S.K) ∘ₗ X = LinearMap.id

namespace SDR.Perturbation

variable {S : SDR dA dB} (P : S.Perturbation)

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

theorem K_iδ (b : B) : S.K (P.iδ b) = 0 := by simp [S.K_i_apply, S.K_K_apply]
theorem p_Kδ (x : A) : S.p (P.Kδ x) = 0 := by simp [S.p_K_apply]
theorem K_Kδ (x : A) : S.K (P.Kδ x) = 0 := by simp [S.K_K_apply]

/-- **The Homological Perturbation Lemma.** The perturbed data form an SDR of
`(A, ∂_A + δ)` onto `(B, ∂_B + p𝒜i)`. -/
def perturbed : SDR (dA + P.δ) P.dBδ where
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
  p_i := LinearMap.ext fun b => by
    simp [S.K_i_apply, S.K_K_apply, S.p_K_apply, S.p_i_apply]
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
  K_i := LinearMap.ext fun b => by
    simp only [LinearMap.comp_apply, Kδ_apply, P.K_iδ, map_zero, sub_zero, LinearMap.zero_apply]
  p_K := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, pδ_apply, P.p_Kδ, P.K_Kδ, map_zero, sub_zero,
      LinearMap.zero_apply]
  K_K := LinearMap.ext fun x => by
    show P.Kδ (P.Kδ x) = 0
    rw [P.Kδ_apply (P.Kδ x), P.K_Kδ, map_zero, map_zero, sub_zero]

/-! ### The inverse form of the perturbed data -/

/-- `(id + Kδ)⁻¹ = id − K𝒜`, a two-sided inverse. -/
theorem invKδ_left (y : A) :
    (y + S.K (P.δ y)) - S.K (P.Aop (y + S.K (P.δ y))) = y := by
  rw [map_add, P.A2]; abel

theorem invKδ_right (y : A) :
    (y - S.K (P.Aop y)) + S.K (P.δ (y - S.K (P.Aop y))) = y := P.surj y

/-- `i_δ = (id + Kδ)⁻¹ i`: `(id + Kδ) i_δ = i`. -/
theorem iδ_inverse_form (b : B) : P.iδ b + S.K (P.δ (P.iδ b)) = S.i b := P.surj (S.i b)

/-- `p_δ = p (id + δK)⁻¹`. -/
theorem pδ_eq (x : A) : P.pδ x = S.p (P.X x) := by
  have h : P.X x = x - P.X (P.δ (S.K x)) := eq_sub_of_add_eq (P.X_left_apply x)
  rw [h, map_sub]; rfl

/-- `K_δ = K (id + δK)⁻¹`. -/
theorem Kδ_eq (x : A) : P.Kδ x = S.K (P.X x) := by
  have h : P.X x = x - P.X (P.δ (S.K x)) := eq_sub_of_add_eq (P.X_left_apply x)
  rw [h, map_sub]; rfl

/-- `∂_B^δ = ∂_B + p (id + δK)⁻¹ δ i`. -/
theorem dBδ_eq (b : B) : P.dBδ b = dB b + S.p (P.X (P.δ (S.i b))) := rfl

/-! ### The series form when `δK` is nilpotent -/

section Nilpotent

open Module

/-- `(1 + a) Σ_{k<n} (−a)^k = 1 = (Σ_{k<n} (−a)^k)(1 + a)` when `aⁿ = 0`. -/
theorem geom_inverse {Rg : Type*} [Ring Rg] (a : Rg) (n : ℕ) (hn : a ^ n = 0) :
    (1 + a) * (∑ k ∈ Finset.range n, (-a) ^ k) = 1 ∧
      (∑ k ∈ Finset.range n, (-a) ^ k) * (1 + a) = 1 := by
  have h0 : (-a) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  constructor
  · have := mul_neg_geom_sum (-a) n
    rwa [sub_neg_eq_add, h0, sub_zero] at this
  · have := geom_sum_mul_neg (-a) n
    rwa [sub_neg_eq_add, h0, sub_zero] at this

/-- Left and right inverses agree. -/
theorem inverse_unique {Rg : Type*} [Ring Rg] {x u v : Rg} (hu : u * x = 1) (hv : x * v = 1) :
    u = v := by
  calc u = u * (x * v) := by rw [hv, mul_one]
    _ = v := by rw [← mul_assoc, hu, one_mul]

variable (S : SDR dA dB)

/-- **The series form of the HPL** when `(δK)ⁿ = 0`: the perturbation with
`X = Σ_{k<n} (−δK)^k`. -/
def ofNilpotent (δ : A →ₗ[R] A) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) (n : ℕ)
    (hn : ((δ : End R A) * S.K) ^ n = 0) : S.Perturbation where
  δ := δ
  sq := sq
  X := ∑ k ∈ Finset.range n, (-((δ : End R A) * S.K)) ^ k
  X_left := (geom_inverse _ n hn).2
  X_right := (geom_inverse _ n hn).1

variable {S}

theorem Kδ_pow_succ (δ : A →ₗ[R] A) (n : ℕ) :
    ((S.K : End R A) * δ) ^ (n + 1) = S.K * ((δ : End R A) * S.K) ^ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

/-- In the nilpotent case `(Kδ)^{n+1} = 0`. -/
theorem Kδ_pow_eq_zero (δ : A →ₗ[R] A) (n : ℕ) (hn : ((δ : End R A) * S.K) ^ n = 0) :
    ((S.K : End R A) * δ) ^ (n + 1) = 0 := by
  rw [Kδ_pow_succ, hn, mul_zero, zero_mul]

/-- **The series form of `i_δ`** when `(δK)ⁿ = 0`: `i_δ = Σ_{k<n+1} (−Kδ)^k i`. -/
theorem ofNilpotent_iδ (δ : A →ₗ[R] A) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) (n : ℕ)
    (hn : ((δ : End R A) * S.K) ^ n = 0) (b : B) :
    (ofNilpotent S δ sq n hn).iδ b =
      (∑ k ∈ Finset.range (n + 1), (-((S.K : End R A) * δ)) ^ k) (S.i b) := by
  set P := ofNilpotent S δ sq n hn
  set v : End R A := 1 - (S.K : End R A) * P.Aop
  have hv : (1 + (S.K : End R A) * δ) * v = 1 := by
    refine LinearMap.ext fun y => ?_
    have := P.invKδ_right y
    simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, v,
      LinearMap.sub_apply] at this ⊢
    exact this
  have hu := (geom_inverse ((S.K : End R A) * δ) (n + 1) (Kδ_pow_eq_zero δ n hn)).2
  rw [inverse_unique hu hv]
  rfl

/-- **The series forms of `p_δ`, `K_δ` and `∂_B^δ`** when `(δK)ⁿ = 0`. -/
theorem ofNilpotent_pδ (δ : A →ₗ[R] A) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) (n : ℕ)
    (hn : ((δ : End R A) * S.K) ^ n = 0) (x : A) :
    (ofNilpotent S δ sq n hn).pδ x =
      S.p ((∑ k ∈ Finset.range n, (-((δ : End R A) * S.K)) ^ k) x) :=
  (ofNilpotent S δ sq n hn).pδ_eq x

theorem ofNilpotent_Kδ (δ : A →ₗ[R] A) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) (n : ℕ)
    (hn : ((δ : End R A) * S.K) ^ n = 0) (x : A) :
    (ofNilpotent S δ sq n hn).Kδ x =
      S.K ((∑ k ∈ Finset.range n, (-((δ : End R A) * S.K)) ^ k) x) :=
  (ofNilpotent S δ sq n hn).Kδ_eq x

theorem ofNilpotent_dBδ (δ : A →ₗ[R] A) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) (n : ℕ)
    (hn : ((δ : End R A) * S.K) ^ n = 0) (b : B) :
    (ofNilpotent S δ sq n hn).dBδ b =
      dB b + S.p ((∑ k ∈ Finset.range n, (-((δ : End R A) * S.K)) ^ k) (δ (S.i b))) := rfl

end Nilpotent

end SDR.Perturbation

end SRFormal
