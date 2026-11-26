/-
Stage 21, M1 (card 137): the super function algebra `𝒪 = Λ ⊗ P`.

`Λ = ExteriorAlgebra ℚ (I → ℚ)` carries the odd coordinates `θ i`, and `P` is any commutative ℚ-algebra
carrying the even coordinates (a polynomial ring, or its truncation in the interaction parameter ϰ).
Proved here: the parity pieces `Opar 0`, `Opar 1`; even elements are central and odd elements
anticommute; the odd derivatives `∂/∂θ i` (contraction) and even derivatives `∂_D` (from derivations
`D` of `P`) satisfy the super Leibniz rule; their (anti)commutation; vector fields; and a
superderivation is determined by its values on generators.
-/
import SRFormal.Super.Grassmann
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Adjoin.Basic

namespace SRFormal.Super

open TensorProduct

variable (I : Type*)
variable (P : Type*) [CommRing P] [Algebra ℚ P]

/-- the Grassmann algebra of the odd coordinates -/
abbrev Λ := ExteriorAlgebra ℚ (I → ℚ)

/-- the super function algebra -/
abbrev 𝒪 := Λ I ⊗[ℚ] P

variable {I P}

/-- parity pieces of `𝒪` -/
def Opar (i : ZMod 2) : Submodule ℚ (𝒪 I P) :=
  LinearMap.range (LinearMap.rTensor P (par ℚ (I → ℚ) i).subtype)

theorem tmul_mem_Opar {i : ZMod 2} {a : Λ I} (ha : a ∈ par ℚ (I → ℚ) i) (p : P) :
    a ⊗ₜ[ℚ] p ∈ Opar i :=
  ⟨⟨a, ha⟩ ⊗ₜ p, rfl⟩

@[elab_as_elim]
theorem Opar_induction {i : ZMod 2} {C : 𝒪 I P → Prop} (x : 𝒪 I P) (hx : x ∈ Opar i)
    (ht : ∀ a ∈ par ℚ (I → ℚ) i, ∀ p : P, C (a ⊗ₜ p)) (hadd : ∀ x y, C x → C y → C (x + y)) :
    C x := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul a p => exact ht a.1 a.2 p
  | add y₁ y₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂

theorem mul_mem_Opar {i j : ZMod 2} {x y : 𝒪 I P} (hx : x ∈ Opar i) (hy : y ∈ Opar j) :
    x * y ∈ Opar (i + j) := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p
    refine Opar_induction y hy ?_ ?_
    · intro b hb q
      rw [Algebra.TensorProduct.tmul_mul_tmul]; exact tmul_mem_Opar (mul_mem_par ha hb) _
    · intro y₁ y₂ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  · intro x₁ x₂ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂

theorem Opar_decomp (x : 𝒪 I P) : ∃ x₀ ∈ Opar (I := I) (P := P) 0, ∃ x₁ ∈ Opar 1, x = x₀ + x₁ := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    obtain ⟨a₀, h₀, a₁, h₁, rfl⟩ := par_decomp a
    exact ⟨_, tmul_mem_Opar h₀ p, _, tmul_mem_Opar h₁ p, add_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hx
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hy
    exact ⟨x₀ + y₀, Submodule.add_mem _ hx₀ hy₀, x₁ + y₁, Submodule.add_mem _ hx₁ hy₁, by abel⟩

/-- even elements are central -/
theorem Oeven_comm {x : 𝒪 I P} (hx : x ∈ Opar 0) (y : 𝒪 I P) : x * y = y * x := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p
    induction y using TensorProduct.inductionOn with
    | tmul b q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        even_comm ha b, mul_comm p q]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  · intro x₁ x₂ h₁ h₂; rw [add_mul, mul_add, h₁, h₂]

/-- odd elements anticommute -/
theorem Oodd_anticomm {x y : 𝒪 I P} (hx : x ∈ Opar 1) (hy : y ∈ Opar 1) : x * y = -(y * x) := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p
    refine Opar_induction y hy ?_ ?_
    · intro b hb q
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        odd_anticomm ha hb, mul_comm p q, neg_tmul]
    · intro y₁ y₂ h₁ h₂; rw [mul_add, add_mul, h₁, h₂, neg_add]
  · intro x₁ x₂ h₁ h₂; rw [add_mul, mul_add, h₁, h₂, neg_add]

/-! ### Generators -/

section Gen
variable [DecidableEq I]

variable (I P) in
/-- the odd coordinate `θ i` -/
noncomputable def θ (i : I) : 𝒪 I P := ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ)) ⊗ₜ[ℚ] (1 : P)

/-- an even function `p ∈ P`, as an element of `𝒪` -/
noncomputable def scal (p : P) : 𝒪 I P := (1 : Λ I) ⊗ₜ[ℚ] p

theorem θ_mem (i : I) : θ I P i ∈ Opar 1 := tmul_mem_Opar (ι_mem_par_one _) _

end Gen

theorem scal_mem (p : P) : scal (I := I) p ∈ Opar 0 :=
  tmul_mem_Opar (by simpa using algebraMap_mem_par_zero (R := ℚ) (M := I → ℚ) 1) p

theorem scal_mul (p q : P) : scal (I := I) (p * q) = scal p * scal q := by
  simp [scal, Algebra.TensorProduct.tmul_mul_tmul]

theorem scal_one : scal (I := I) (1 : P) = 1 := rfl

theorem scal_add (p q : P) : scal (I := I) (p + q) = scal p + scal q := tmul_add _ _ _

theorem scal_algebraMap (r : ℚ) : scal (I := I) (algebraMap ℚ P r) = algebraMap ℚ (𝒪 I P) r := by
  rw [scal, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']

/-! ### Odd derivatives -/

local notation:70 d "⌋" x => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (I → ℚ))) d x

variable (P) in
/-- `∂/∂θ i` -/
noncomputable def dθ (i : I) : 𝒪 I P →ₗ[ℚ] 𝒪 I P :=
  LinearMap.rTensor P (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (I → ℚ)))
    (LinearMap.proj i))

theorem dθ_tmul (i : I) (a : Λ I) (p : P) :
    dθ P i (a ⊗ₜ p) = ((LinearMap.proj i : Module.Dual ℚ (I → ℚ))⌋a) ⊗ₜ p := rfl

theorem dθ_mul_even (i : I) {x : 𝒪 I P} (hx : x ∈ Opar 0) (y : 𝒪 I P) :
    dθ P i (x * y) = dθ P i x * y + x * dθ P i y := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p
    induction y using TensorProduct.inductionOn with
    | tmul b q =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, dθ_tmul, contract_mul_even _ ha,
        add_tmul]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
  · intro x₁ x₂ h₁ h₂; rw [add_mul, map_add, h₁, h₂, map_add, add_mul, add_mul]; abel

theorem dθ_mul_odd (i : I) {x : 𝒪 I P} (hx : x ∈ Opar 1) (y : 𝒪 I P) :
    dθ P i (x * y) = dθ P i x * y - x * dθ P i y := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p
    induction y using TensorProduct.inductionOn with
    | tmul b q =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, dθ_tmul, contract_mul_odd _ ha,
        sub_tmul]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
  · intro x₁ x₂ h₁ h₂; rw [add_mul, map_add, h₁, h₂, map_add, add_mul, add_mul]; abel

theorem dθ_mem_zero (i : I) {x : 𝒪 I P} (hx : x ∈ Opar 0) : dθ P i x ∈ Opar 1 := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p; rw [dθ_tmul]; exact tmul_mem_Opar (contract_mem_par_zero _ ha) _
  · intro x₁ x₂ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂

theorem dθ_mem_one (i : I) {x : 𝒪 I P} (hx : x ∈ Opar 1) : dθ P i x ∈ Opar 0 := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p; rw [dθ_tmul]; exact tmul_mem_Opar (contract_mem_par_one _ ha) _
  · intro x₁ x₂ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂

theorem dθ_θ [DecidableEq I] (i j : I) : dθ P i (θ I P j) = if i = j then 1 else 0 := by
  rw [θ, dθ_tmul, contract_ι]
  simp only [LinearMap.proj_apply, Pi.single_apply]
  split_ifs <;> simp [Algebra.TensorProduct.one_def]

theorem dθ_scal (i : I) (p : P) : dθ P i (scal p) = 0 := by
  rw [scal, dθ_tmul, ← map_one (algebraMap ℚ (Λ I)), contract_algebraMap, zero_tmul]

theorem dθ_comm (i j : I) (x : 𝒪 I P) : dθ P i (dθ P j x) = -dθ P j (dθ P i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rw [dθ_tmul, dθ_tmul, dθ_tmul, dθ_tmul, contract_contract_comm, neg_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]

theorem dθ_dθ_self (i : I) (x : 𝒪 I P) : dθ P i (dθ P i x) = 0 := by
  have h := dθ_comm (P := P) i i x
  have : (2 : ℚ) • dθ P i (dθ P i x) = 0 := by rw [two_smul]; nth_rw 1 [h]; abel
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-! ### Even derivatives -/

/-- a derivation of `P` -/
structure IsDerP (D : P →ₗ[ℚ] P) : Prop where
  leib : ∀ p q, D (p * q) = D p * q + p * D q

variable (I) in
/-- the even derivative `∂_D` along a derivation `D` of `P` -/
noncomputable def dx (D : P →ₗ[ℚ] P) : 𝒪 I P →ₗ[ℚ] 𝒪 I P := LinearMap.lTensor (Λ I) D

theorem dx_tmul (D : P →ₗ[ℚ] P) (a : Λ I) (p : P) : dx I D (a ⊗ₜ p) = a ⊗ₜ D p := rfl

theorem IsDerP.map_one {D : P →ₗ[ℚ] P} (hD : IsDerP D) : D 1 = 0 := by
  have h := hD.leib 1 1
  simp only [one_mul, mul_one] at h
  exact left_eq_add.mp h

theorem dx_mul {D : P →ₗ[ℚ] P} (hD : IsDerP D) (x y : 𝒪 I P) :
    dx I D (x * y) = dx I D x * y + x * dx I D y := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    induction y using TensorProduct.inductionOn with
    | tmul b q =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, dx_tmul, hD.leib, tmul_add]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul, add_mul]; abel

theorem dx_mem {D : P →ₗ[ℚ] P} {i : ZMod 2} {x : 𝒪 I P} (hx : x ∈ Opar i) : dx I D x ∈ Opar i := by
  refine Opar_induction x hx ?_ ?_
  · intro a ha p; rw [dx_tmul]; exact tmul_mem_Opar ha _
  · intro x₁ x₂ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂

theorem dx_θ [DecidableEq I] {D : P →ₗ[ℚ] P} (hD : IsDerP D) (i : I) : dx I D (θ I P i) = 0 := by
  rw [θ, dx_tmul, hD.map_one, tmul_zero]

theorem dx_scal (D : P →ₗ[ℚ] P) (p : P) : dx I D (scal p) = scal (D p) := rfl

theorem dθ_dx (i : I) (D : P →ₗ[ℚ] P) (x : 𝒪 I P) : dθ P i (dx I D x) = dx I D (dθ P i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem dx_dx {D D' : P →ₗ[ℚ] P} (hc : ∀ p, D (D' p) = D' (D p)) (x : 𝒪 I P) :
    dx I D (dx I D' x) = dx I D' (dx I D x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => simp only [dx_tmul, hc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-! ### Superderivations -/

/-- A super Leibniz rule with sign `s` on odd left factors: `s = 1` for even, `s = −1` for odd
derivations. -/
structure IsSDer (s : ℚ) (F : 𝒪 I P →ₗ[ℚ] 𝒪 I P) : Prop where
  leib0 : ∀ x y, x ∈ Opar 0 → F (x * y) = F x * y + x * F y
  leib1 : ∀ x y, x ∈ Opar 1 → F (x * y) = F x * y + s • (x * F y)

/-- an odd superderivation: odd Leibniz rule and parity shift -/
structure IsOddDer (F : 𝒪 I P →ₗ[ℚ] 𝒪 I P) : Prop extends IsSDer (-1) F where
  shift0 : ∀ x, x ∈ Opar 0 → F x ∈ Opar 1
  shift1 : ∀ x, x ∈ Opar 1 → F x ∈ Opar 0

/-- an even superderivation: Leibniz rule for all factors, parity preserved -/
structure IsEvenDer (F : 𝒪 I P →ₗ[ℚ] 𝒪 I P) : Prop where
  leib : ∀ x y, F (x * y) = F x * y + x * F y
  pres0 : ∀ x, x ∈ Opar 0 → F x ∈ Opar 0
  pres1 : ∀ x, x ∈ Opar 1 → F x ∈ Opar 1

theorem IsEvenDer.toIsSDer {F : 𝒪 I P →ₗ[ℚ] 𝒪 I P} (h : IsEvenDer F) : IsSDer 1 F :=
  ⟨fun x y _ => h.leib x y, fun x y _ => by rw [one_smul]; exact h.leib x y⟩

theorem IsSDer.map_one {s : ℚ} {F : 𝒪 I P →ₗ[ℚ] 𝒪 I P} (h : IsSDer s F) : F 1 = 0 := by
  have h1 : (1 : 𝒪 I P) ∈ Opar 0 := scal_mem (I := I) (1 : P)
  have := h.leib0 1 1 h1
  simp only [one_mul, mul_one] at this
  exact left_eq_add.mp this

/-- the square of an odd superderivation is an even one -/
theorem IsOddDer.sq {F : 𝒪 I P →ₗ[ℚ] 𝒪 I P} (h : IsOddDer F) : IsEvenDer (F ∘ₗ F) := by
  have l0 : ∀ x y, x ∈ Opar 0 → (F ∘ₗ F) (x * y) = (F ∘ₗ F) x * y + x * (F ∘ₗ F) y := by
    intro x y hx
    simp only [LinearMap.comp_apply]
    rw [h.leib0 x y hx, map_add, h.leib1 _ _ (h.shift0 x hx), h.leib0 x _ hx]
    simp only [neg_smul, one_smul]; abel
  have l1 : ∀ x y, x ∈ Opar 1 → (F ∘ₗ F) (x * y) = (F ∘ₗ F) x * y + x * (F ∘ₗ F) y := by
    intro x y hx
    simp only [LinearMap.comp_apply]
    rw [h.leib1 x y hx, map_add, h.leib0 _ _ (h.shift1 x hx), map_smul, h.leib1 x _ hx]
    simp only [neg_smul, one_smul, smul_add, smul_neg, neg_neg]; abel
  refine ⟨fun x y => ?_, fun x hx => h.shift1 _ (h.shift0 x hx), fun x hx => h.shift0 _ (h.shift1 x hx)⟩
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := Opar_decomp x
  rw [add_mul, map_add, l0 _ _ h₀, l1 _ _ h₁, map_add, add_mul, add_mul]; abel

/-! ### Vector fields -/

section VF
variable [Fintype I]

/-- `Σ a k ∂_{u k} + Σ b i ∂/∂θ i` -/
noncomputable def vf {K : Type*} [Fintype K] (a : K → 𝒪 I P) (u : K → P →ₗ[ℚ] P) (b : I → 𝒪 I P) :
    𝒪 I P →ₗ[ℚ] 𝒪 I P :=
  (∑ k, LinearMap.mulLeft ℚ (a k) ∘ₗ dx I (u k)) + ∑ i, LinearMap.mulLeft ℚ (b i) ∘ₗ dθ P i

theorem vf_apply {K : Type*} [Fintype K] (a : K → 𝒪 I P) (u : K → P →ₗ[ℚ] P) (b : I → 𝒪 I P)
    (x : 𝒪 I P) : vf a u b x = ∑ k, a k * dx I (u k) x + ∑ i, b i * dθ P i x := by
  simp [vf, LinearMap.sum_apply]

theorem vf_θ [DecidableEq I] {K : Type*} [Fintype K] (a : K → 𝒪 I P) {u : K → P →ₗ[ℚ] P} (hu : ∀ k, IsDerP (u k))
    (b : I → 𝒪 I P) (j : I) : vf a u b (θ I P j) = b j := by
  rw [vf_apply]
  simp only [dx_θ (hu _), mul_zero, Finset.sum_const_zero, zero_add, dθ_θ, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem vf_scal {K : Type*} [Fintype K] (a : K → 𝒪 I P) (u : K → P →ₗ[ℚ] P) (b : I → 𝒪 I P)
    (p : P) : vf a u b (scal p) = ∑ k, a k * scal (u k p) := by
  rw [vf_apply]; simp [dθ_scal, dx_scal]

/-- an odd vector field (odd coefficients on even derivatives, even ones on odd derivatives) -/
theorem vf_odd {K : Type*} [Fintype K] {a : K → 𝒪 I P} {u : K → P →ₗ[ℚ] P} {b : I → 𝒪 I P}
    (hu : ∀ k, IsDerP (u k)) (ha : ∀ k, a k ∈ Opar 1) (hb : ∀ i, b i ∈ Opar 0) :
    IsOddDer (vf a u b) := by
  refine ⟨⟨fun x y hx => ?_, fun x y hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [vf_apply, dx_mul (hu _), dθ_mul_even _ hx, mul_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have e1 : ∀ k, a k * (x * dx I (u k) y) = x * (a k * dx I (u k) y) := fun k => by
      rw [← mul_assoc, ← Oeven_comm hx (a k), mul_assoc]
    have e2 : ∀ i, b i * (x * dθ P i y) = x * (b i * dθ P i y) := fun i => by
      rw [← mul_assoc, ← Oeven_comm hx (b i), mul_assoc]
    simp only [e1, e2]; abel
  · simp only [vf_apply, dx_mul (hu _), dθ_mul_odd _ hx, mul_add, add_mul, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, neg_smul, one_smul,
      neg_add]
    have e1 : ∀ k, a k * (x * dx I (u k) y) = -(x * (a k * dx I (u k) y)) := fun k => by
      rw [← mul_assoc, Oodd_anticomm (ha k) hx, neg_mul, mul_assoc]
    have e2 : ∀ i, b i * (x * dθ P i y) = x * (b i * dθ P i y) := fun i => by
      rw [← mul_assoc, Oeven_comm (hb i) x, mul_assoc]
    simp only [e1, e2, Finset.sum_neg_distrib]; abel
  · rw [vf_apply]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · simpa using mul_mem_Opar (ha k) (dx_mem (D := u k) hx)
    · simpa using mul_mem_Opar (hb i) (dθ_mem_zero i hx)
  · rw [vf_apply]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · simpa [show (1 + 1 : ZMod 2) = 0 from rfl] using mul_mem_Opar (ha k) (dx_mem (D := u k) hx)
    · simpa using mul_mem_Opar (hb i) (dθ_mem_one i hx)

/-- an even vector field (even coefficients on even derivatives, odd ones on odd derivatives) -/
theorem vf_even {K : Type*} [Fintype K] {a : K → 𝒪 I P} {u : K → P →ₗ[ℚ] P} {b : I → 𝒪 I P}
    (hu : ∀ k, IsDerP (u k)) (ha : ∀ k, a k ∈ Opar 0) (hb : ∀ i, b i ∈ Opar 1) :
    IsEvenDer (vf a u b) := by
  have l0 : ∀ x y, x ∈ Opar 0 → vf a u b (x * y) = vf a u b x * y + x * vf a u b y := by
    intro x y hx
    simp only [vf_apply, dx_mul (hu _), dθ_mul_even _ hx, mul_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have e1 : ∀ k, a k * (x * dx I (u k) y) = x * (a k * dx I (u k) y) := fun k => by
      rw [← mul_assoc, Oeven_comm (ha k) x, mul_assoc]
    have e2 : ∀ i, b i * (x * dθ P i y) = x * (b i * dθ P i y) := fun i => by
      rw [← mul_assoc, ← Oeven_comm hx (b i), mul_assoc]
    simp only [e1, e2]; abel
  have l1 : ∀ x y, x ∈ Opar 1 → vf a u b (x * y) = vf a u b x * y + x * vf a u b y := by
    intro x y hx
    simp only [vf_apply, dx_mul (hu _), dθ_mul_odd _ hx, mul_add, add_mul, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have e1 : ∀ k, a k * (x * dx I (u k) y) = x * (a k * dx I (u k) y) := fun k => by
      rw [← mul_assoc, Oeven_comm (ha k) x, mul_assoc]
    have e2 : ∀ i, b i * (x * dθ P i y) = -(x * (b i * dθ P i y)) := fun i => by
      rw [← mul_assoc, Oodd_anticomm (hb i) hx, neg_mul, mul_assoc]
    simp only [e1, e2, Finset.sum_neg_distrib]; abel
  refine ⟨fun x y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := Opar_decomp x
    rw [add_mul, map_add, l0 _ _ h₀, l1 _ _ h₁, map_add, add_mul, add_mul]; abel
  · rw [vf_apply]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · simpa using mul_mem_Opar (ha k) (dx_mem (D := u k) hx)
    · simpa [show (1 + 1 : ZMod 2) = 0 from rfl] using mul_mem_Opar (hb i) (dθ_mem_zero i hx)
  · rw [vf_apply]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · simpa using mul_mem_Opar (ha k) (dx_mem (D := u k) hx)
    · simpa using mul_mem_Opar (hb i) (dθ_mem_one i hx)

/-! ### Uniqueness on generators -/

variable [DecidableEq I]

theorem ι_tmul_one_eq (m : I → ℚ) :
    ExteriorAlgebra.ι ℚ m ⊗ₜ[ℚ] (1 : P) = ∑ i, m i • θ I P i := by
  conv_lhs => rw [show m = ∑ i, m i • Pi.single i (1 : ℚ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, sum_tmul, smul_tmul', θ]

/-- Two superderivations with the same sign that agree on the odd coordinates and on a generating
set of `P` are equal. -/
theorem SDer_ext {s : ℚ} {F G : 𝒪 I P →ₗ[ℚ] 𝒪 I P} (hF : IsSDer s F) (hG : IsSDer s G)
    (T : Set P) (hT : Algebra.adjoin ℚ T = ⊤) (hθ : ∀ i, F (θ I P i) = G (θ I P i))
    (hs : ∀ t ∈ T, F (scal t) = G (scal t)) : F = G := by
  have hP : ∀ p : P, F (scal p) = G (scal p) := by
    intro p
    have hp : p ∈ Algebra.adjoin ℚ T := hT ▸ Algebra.mem_top
    induction hp using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap r =>
      rw [scal_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hF.map_one,
        hG.map_one]
    | add x y _ _ hx hy => rw [scal_add, map_add, map_add, hx, hy]
    | mul x y _ _ hx hy =>
      rw [scal_mul, hF.leib0 _ _ (scal_mem x), hG.leib0 _ _ (scal_mem x), hx, hy]
  have hΛ : ∀ (a : Λ I) (p : P), F (a ⊗ₜ p) = G (a ⊗ₜ p) := by
    intro a
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      intro p
      have : (algebraMap ℚ (Λ I) r) ⊗ₜ[ℚ] p = r • scal p := by
        rw [scal, Algebra.algebraMap_eq_smul_one, smul_tmul']
      rw [this, map_smul, map_smul, hP]
    | add a b ha hb => intro p; rw [add_tmul, map_add, map_add, ha, hb]
    | ι_mul a m ha =>
      intro p
      have e : (CliffordAlgebra.ι (0 : QuadraticForm ℚ (I → ℚ)) m * a) ⊗ₜ[ℚ] p =
          (ExteriorAlgebra.ι ℚ m ⊗ₜ[ℚ] (1 : P)) * (a ⊗ₜ p) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hm : ExteriorAlgebra.ι ℚ m ⊗ₜ[ℚ] (1 : P) ∈ Opar 1 := tmul_mem_Opar (ι_mem_par_one m) _
      have hv : F (ExteriorAlgebra.ι ℚ m ⊗ₜ[ℚ] (1 : P)) = G (ExteriorAlgebra.ι ℚ m ⊗ₜ[ℚ] (1 : P)) := by
        rw [ι_tmul_one_eq]; simp only [map_sum, map_smul, hθ]
      rw [e, hF.leib1 _ _ hm, hG.leib1 _ _ hm, hv, ha]
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a p => exact hΛ a p
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end VF

end SRFormal.Super
