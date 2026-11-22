{-# OPTIONS --cubical --safe --guardedness -WnoUnsupportedIndexedMatch #-}
{-
  The pass graph C_N and π₁(C_N) ≅ ℤ (card 90).

  P2 Cor 6.14 (cor:discretization): the quotient of ℋ¹⊗𝔲(1) by {θ⁽ᵐ⁾} is U(1), "matching the moduli
  of flat U(1)-connections Hom(π₁(C_N), U(1))" of P1 §4.6. Lean card 28 records that π₁(C_N) ≅ ℤ
  for the graph C_N is not formalized there; Lean card 24 records the same gap for
  π₀ Map(|C_N|, U(1)) ≅ H¹(|C_N|; ℤ).

  Here: the realization |C_N| of the directed cycle graph with N = M + 1 vertices v₀, …, v_M and
  N edges e_j : v_j → v_{j+1} (j < M) and e_M : v_M → v₀, as a higher inductive type. It is the
  circle: |C_N| ≃ S¹. Hence π₁(|C_N|) = Ω(|C_N|, v₀) ≃ ℤ, and π₀(|C_N| → S¹) ≅ ℤ.
-}
module SRFormal.CycleGraph where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ)
import Cubical.Data.Int as ℤ
open import Cubical.Data.FinData using (Fin ; zero ; suc ; weakenFin ; fromℕ)
open import Cubical.HITs.S1
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)

open import SRFormal.LargeGauge using (π₀Map-S¹≅ℤ)

-- the realization of C_N, N = suc M
data Cyc (M : ℕ) : Type where
  v : Fin (suc M) → Cyc M
  e : (j : Fin M) → v (weakenFin j) ≡ v (suc j)        -- e_j : v_j → v_{j+1}, j < M
  close : v (fromℕ M) ≡ v zero                        -- e_M : v_M → v₀

------------------------------------------------------------------------
-- The path v₀ → v_j along e₀, …, e_{j−1}, built for any path data on Fin (suc M)

pathTo : {A : Type} {M : ℕ} (f : Fin (suc M) → A)
  → ((j : Fin M) → f (weakenFin j) ≡ f (suc j)) → (j : Fin (suc M)) → f zero ≡ f j
pathTo f g zero = refl
pathTo {M = suc M} f g (suc j) = g zero ∙ pathTo (λ k → f (suc k)) (λ k → g (suc k)) j

-- one more edge:  pathTo (suc j) = pathTo (weakenFin j) ∙ g j
pathTo-suc : {A : Type} {M : ℕ} (f : Fin (suc M) → A) (g : (j : Fin M) → f (weakenFin j) ≡ f (suc j))
  (j : Fin M) → pathTo f g (suc j) ≡ pathTo f g (weakenFin j) ∙ g j
pathTo-suc {M = suc M} f g zero = sym (rUnit (g zero)) ∙ lUnit (g zero)
pathTo-suc {M = suc M} f g (suc j) =
    cong (g zero ∙_) (pathTo-suc (λ k → f (suc k)) (λ k → g (suc k)) j)
  ∙ assoc (g zero) _ (g (suc j))

-- a map commutes with pathTo
pathTo-cong : {A B : Type} {M : ℕ} (h : A → B) (f : Fin (suc M) → A)
  (g : (j : Fin M) → f (weakenFin j) ≡ f (suc j)) (j : Fin (suc M))
  → cong h (pathTo f g j) ≡ pathTo (λ k → h (f k)) (λ k → cong h (g k)) j
pathTo-cong h f g zero = refl
pathTo-cong {M = suc M} h f g (suc j) =
    congFunct h (g zero) _
  ∙ cong (cong h (g zero) ∙_) (pathTo-cong h (λ k → f (suc k)) (λ k → g (suc k)) j)

-- along constant path data, pathTo is refl
pathTo-refl : {B : Type} {M : ℕ} (b : B) (j : Fin (suc M))
  → pathTo {M = M} (λ _ → b) (λ _ → refl) j ≡ refl
pathTo-refl b zero = refl
pathTo-refl {M = suc M} b (suc j) = cong (refl ∙_) (pathTo-refl b j) ∙ sym (rUnit refl)

------------------------------------------------------------------------
-- |C_N| ≃ S¹

module _ (M : ℕ) where

  -- the path v₀ → v_j in |C_N|
  P : (j : Fin (suc M)) → v {M = M} zero ≡ v j
  P = pathTo v e

  -- collapse all edges but the closing one
  φ : Cyc M → S¹
  φ (v j) = base
  φ (e j i) = base
  φ (close i) = loop i

  -- the loop runs once round the cycle: v₀ → v_M along e₀, …, e_{M−1}, then back along e_M
  ψ : S¹ → Cyc M
  ψ base = v zero
  ψ (loop i) = (P (fromℕ M) ∙ close) i

  -- φ ∘ ψ = id
  private
    φψ-loop : cong (λ x → φ (ψ x)) loop ≡ loop
    φψ-loop =
        congFunct φ (P (fromℕ M)) close
      ∙ cong (_∙ loop) (pathTo-cong φ v e (fromℕ M) ∙ pathTo-refl base (fromℕ M))
      ∙ sym (lUnit loop)

  φψ : (x : S¹) → φ (ψ x) ≡ x
  φψ base = refl
  φψ (loop i) j = flipSquare φψ-loop i j

  -- ψ ∘ φ = id
  private
    ψφ-close : P (fromℕ M) ≡ (P (fromℕ M) ∙ close) ∙∙ refl ∙∙ sym close
    ψφ-close = sym (
        doubleCompPath-elim (P (fromℕ M) ∙ close) refl (sym close)
      ∙ cong (_∙ sym close) (sym (rUnit _))
      ∙ sym (assoc (P (fromℕ M)) close (sym close))
      ∙ cong (P (fromℕ M) ∙_) (rCancel close)
      ∙ sym (rUnit (P (fromℕ M))))

  ψφ : (x : Cyc M) → ψ (φ x) ≡ x
  ψφ (v j) = P j
  ψφ (e j i) =
    transport (sym (PathP≡compPath (P (weakenFin j)) (e j) (P (suc j))))
      (sym (pathTo-suc v e j)) i
  ψφ (close i) =
    transport (sym (PathP≡doubleCompPathʳ (P (fromℕ M) ∙ close) (P (fromℕ M)) refl close))
      ψφ-close i

  -- |C_N| ≃ S¹
  Cyc≅S¹ : Iso (Cyc M) S¹
  Cyc≅S¹ = iso φ ψ φψ ψφ

  Cyc≃S¹ : Cyc M ≃ S¹
  Cyc≃S¹ = isoToEquiv Cyc≅S¹

  -- π₁(|C_N|, v₀) ≃ ΩS¹ ≃ ℤ
  π₁Cyc≃ΩS¹ : (v {M = M} zero ≡ v zero) ≃ ΩS¹
  π₁Cyc≃ΩS¹ = congEquiv Cyc≃S¹

  π₁Cyc≃ℤ : (v {M = M} zero ≡ v zero) ≃ ℤ
  π₁Cyc≃ℤ = compEquiv π₁Cyc≃ΩS¹ (isoToEquiv ΩS¹Isoℤ)

  -- it is a group isomorphism: composition of loops goes to addition
  π₁Cyc-hom : (p q : v {M = M} zero ≡ v zero)
    → equivFun π₁Cyc≃ℤ (p ∙ q) ≡ ℤ._+_ (equivFun π₁Cyc≃ℤ p) (equivFun π₁Cyc≃ℤ q)
  π₁Cyc-hom p q = cong winding (congFunct φ p q) ∙ winding-hom (cong φ p) (cong φ q)

  -- the closing edge e_M generates: it goes to the generator 1
  π₁Cyc-generator : equivFun π₁Cyc≃ℤ (P (fromℕ M) ∙ close) ≡ ℤ.pos 1
  π₁Cyc-generator = cong winding φψ-loop ∙ windingℤLoop (ℤ.pos 1)

  -- the homotopy form of P1 Lem large-gauge-charge at X = |C_N|: π₀(|C_N| → U(1)) ≅ ℤ, with U(1)
  -- modelled by S¹
  π₀Map-Cyc≅ℤ : Iso ∥ (Cyc M → S¹) ∥₂ ℤ
  π₀Map-Cyc≅ℤ = compIso (ST.setTruncIso (domIso Cyc≅S¹)) π₀Map-S¹≅ℤ
