/-
Copyright (c) 2026 SRFormal contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SRFormal.HPL.Coefficientwise
import SRFormal.HPL.PassChain
import SRFormal.HPL.AllOrders

/-!
# Dynamics at U(1): `δ = 0`, so the HPL returns the free data

P2 §6.6.1: "At the `U(1)` level it vanishes (Corollary cor:abelian-delta), so every perturbed
datum below reduces to the free one". P2 Prop "Convergence of the intra-node chain" (iv): "When
`δ = 0` the chain is constant".

* `SDR.Perturbation.of_delta_zero`: for any perturbation with `δ = 0`, the HPL output is the
  input: `i_δ = i`, `p_δ = p`, `K_δ = K`, and the transferred differential is `∂_B`.
* `coder_zero`, `deltaL_of_vanishing`: if every `ℓ_k` with `k ≥ 2` is zero, the `ϰ`-weighted
  perturbation `δ = Σ_{k≥2} ϰ^{k−1} ℓ_k` (card 208) is zero.
* `deltaAll_of_vanishing`: if `ℓ₂ = 0` and every `ℓ_k` with `k ≥ 3` is zero, the chain's
  perturbation `δ(x) = Σ_{k≥2} c_k ϰ^{k−1} ℓ_k(x, …, x)` (card 178) is zero.
* `u1_dynamics`: for one family `ℓ_k` (`k ≥ 2`) of zero brackets, both at once: the graded HPL of
  card 208 returns the free SDR unchanged, and the pass chain of cards 50, 178 is constant at
  `i(a)`, with limit `i(a)`.

At abelian `𝔤` the hypothesis `ℓ_k = 0` for `k ≥ 2` is card 205's `vertexB_comm` / `genB_comm`
(the ghost-to-field component of every `ℓ_{k+1}`, `k ≥ 1`) and card 73's `l2_abelian` (all of
`ℓ₂`). The full multilinear `ℓ_k` is not constructed from the lattice (card 205, Differences),
so here it is a hypothesis on the `ℓ_k` that enter card 208's `deltaL`.
-/

universe u

namespace SRFormal

open TensorPow

/-! ### 1. A zero perturbation changes nothing -/

namespace SDR.Perturbation

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (P : S.Perturbation)

theorem Aop_of_delta_zero (h : P.δ = 0) : P.Aop = 0 := by
  simp [Aop, h]

/-- **The HPL with `δ = 0` returns the free data**: `i_δ = i`, `p_δ = p`, `K_δ = K` and the
transferred differential is `∂_B`. -/
theorem of_delta_zero (h : P.δ = 0) :
    P.iδ = S.i ∧ P.pδ = S.p ∧ P.Kδ = S.K ∧ P.dBδ = dB := by
  have hA := P.Aop_of_delta_zero h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [iδ, pδ, Kδ, dBδ, hA]

end SDR.Perturbation

/-! ### 2. Vanishing `ℓ_{k ≥ 2}` give `δ = 0` -/

section Coder

variable {R : Type u} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The coderivation extending the zero map is zero. -/
theorem coder_zero (ε : V →ₗ[R] V) {j : ℕ} (m : ℕ) :
    coder ε (0 : T R V (j + 1) →ₗ[R] V) m = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, coder_tprod, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  refine (PiTensorProduct.tprod R).map_coord_zero r ?_
  simp [coderFun]

theorem deltaK_zero {X : ℕ → Type*} [∀ m, AddCommGroup (X m)] [∀ m, Module R (X m)] :
    deltaK (fun j m => (0 : X (m + (j + 1)) →ₗ[R] X m)) = 0 := by
  refine LinearMap.ext fun x => ?_
  funext n m
  simp [deltaK_apply]

/-- **If every `ℓ_k` with `k ≥ 2` vanishes, so does `δ = Σ_{k≥2} ϰ^{k−1} ℓ_k`.** -/
theorem deltaL_of_vanishing (ε : V →ₗ[R] V) (ℓ : ∀ k, T R V k →ₗ[R] V)
    (hℓ : ∀ k, 2 ≤ k → ℓ k = 0) : deltaL ε ℓ = 0 := by
  have h : (fun j m => coder ε (ℓ (j + 2)) m) =
      fun j m => (0 : T R V (m + (j + 1)) →ₗ[R] T R V m) := by
    funext j m
    rw [hℓ (j + 2) (by omega)]
    exact coder_zero ε m
  rw [deltaL, h, deltaK_zero]

end Coder

/-! ### 3. Vanishing `ℓ_{k ≥ 2}` give the chain's `δ = 0` -/

section Chain

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- **If `ℓ₂ = 0` and every `ℓ_k` with `k ≥ 3` vanishes, the chain's perturbation
`δ(x) = Σ_{k≥2} c_k ϰ^{k−1} ℓ_k(x, …, x)` (card 178, any weights `c`, e.g. P2's `1/k!`) is zero.** -/
theorem deltaAll_of_vanishing (ℓ₂ : V →ₗ[R] V →ₗ[R] V)
    (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (c : ℕ → R)
    (h₂ : ℓ₂ = 0) (hℓ : ∀ k, 3 ≤ k → ℓ k = 0) (x : ℕ → V) : deltaAll ℓ₂ ℓ c x = 0 := by
  subst h₂
  funext m
  have hh : higherPart ℓ c x m = 0 := Finset.sum_eq_zero fun k hk => by
    rw [Finset.mem_Icc] at hk
    rw [hℓ k hk.1]
    simp [kappaPow]
  simp [deltaAll, hh, cauchyKappa]

end Chain

/-! ### 4. Dynamics at U(1): the HPL returns the free data, and the chain is constant -/

section Dynamics

variable {R : Type u} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
variable {B : ℕ → Type*} [∀ m, AddCommGroup (B m)] [∀ m, Module R (B m)]
variable {dA : ∀ m, T R V m →ₗ[R] T R V m} {dB : ∀ m, B m →ₗ[R] B m}
variable {W : Type*} [AddCommGroup W] [Module R W]
variable {dA₀ : (ℕ → V) →ₗ[R] (ℕ → V)} {dB₀ : (ℕ → W) →ₗ[R] (ℕ → W)}

/-- **Dynamics at U(1).** Let the brackets `ℓ_k` (`k ≥ 2`) on `V` vanish, as they do at abelian
`𝔤` (cards 73, 205), with `ℓ₂` the bilinear form of `ℓ_2`. Then:

1. the `ϰ`-weighted coderivation perturbation `δ` of card 208 (built from `ℓ_k` on `V^{⊗k}`) is
   zero, and the coefficientwise HPL on the `ϰ`-graded object returns the free SDR unchanged:
   `i_δ = i`, `p_δ = p`, `K_δ = K`, `∂_B^δ = ∂_B` (P2 §6.6.1: "every perturbed datum below reduces
   to the free one");
2. the chain's perturbation `δ(x) = Σ_{k≥2} c_k ϰ^{k−1} ℓ_k(x, …, x)` of P2 Thm pass-filtration
   (card 178, any weights `c`) is zero, every stage of the chain is `i(a)`, and so is its limit
   (P2 Prop "Convergence of the intra-node chain" (iv): "When `δ=0` the chain is constant"). -/
theorem u1_dynamics (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V)
    (hℓ : ∀ k, 2 ≤ k → ℓ k = 0)
    -- the HPL on the graded object `Π_n Π_m V^{⊗m}`
    (S : ∀ m, SDR (dA m) (dB m)) (ε : V →ₗ[R] V)
    (sq : (SRFormal.ext (LinearMap.piMap dA) +
        deltaK fun j m => coder ε (PiTensorProduct.lift (ℓ (j + 2))) m) ∘ₗ
      (SRFormal.ext (LinearMap.piMap dA) +
        deltaK fun j m => coder ε (PiTensorProduct.lift (ℓ (j + 2))) m) = 0)
    -- the chain on `A^ϰ = ℕ → V`
    (S₀ : SDR dA₀ dB₀) (ℓ₂ : V →ₗ[R] V →ₗ[R] V) (h₂ : ∀ x y, ℓ₂ x y = ℓ 2 ![x, y])
    (c : ℕ → R) :
    deltaL ε (fun k => PiTensorProduct.lift (ℓ k)) = 0 ∧
      (gradedPerturbation S _ sq).iδ = (gradedSDR S).i ∧
      (gradedPerturbation S _ sq).pδ = (gradedSDR S).p ∧
      (gradedPerturbation S _ sq).Kδ = (gradedSDR S).K ∧
      (gradedPerturbation S _ sq).dBδ = SRFormal.ext (LinearMap.piMap dB) ∧
      (∀ x, deltaAll ℓ₂ ℓ c x = 0) ∧
      (∀ a n, PassChain.O S₀ (deltaAll ℓ₂ ℓ c) a n = S₀.i a) ∧
      (∀ a, PassChain.Olim S₀ (deltaAll ℓ₂ ℓ c) a = S₀.i a) := by
  have hδ : deltaL ε (fun k => PiTensorProduct.lift (ℓ k)) = 0 :=
    deltaL_of_vanishing ε _ fun k hk => by rw [hℓ k hk, map_zero]
  have hP := (gradedPerturbation S _ sq).of_delta_zero hδ
  have h₂0 : ℓ₂ = 0 := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [h₂, hℓ 2 le_rfl]
    rfl
  have hz := deltaAll_of_vanishing ℓ₂ ℓ c h₂0 fun k hk => hℓ k (by omega)
  have hO : ∀ a n, PassChain.O S₀ (deltaAll ℓ₂ ℓ c) a n = S₀.i a :=
    fun a n => PassChain.constant_of_zero a hz n
  refine ⟨hδ, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hz, hO, fun a => ?_⟩
  funext m
  exact congrFun (hO a m) m

end Dynamics

end SRFormal
