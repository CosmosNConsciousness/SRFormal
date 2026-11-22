{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P1, the X = S² case (Stage 11, item 3; card 103).

  P1 §3.3, after Thm "Split idempotent and the gauge-fixed sector": "J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ). …
  At X = S², where the charge is a class of π₀Becoming_ω(S²) = ℤ by Lemma two-Z, J(S²) = 0, and
  Synthesis and Analysis are mutually inverse bijections on gauge-fixed classes."

  • H¹(S²; G) = 0 for every abelian group G: S² is simply connected and K(G,1) is a 1-type, so every
    map S² → K(G,1) is constant, and K(G,1) is connected, so the constant is the base point.
  • J(S²) := H¹(S²; A) / H¹(S²; B), the quotient by the image of the coefficient map induced by a
    homomorphism B → A (for the paper, B = ℤ and A = ℝ: Cubical Agda has no real numbers, so both
    are parameters). It is trivial.
  • The charge: H²(S²; ℤ) ≅ ℤ, and suspension sends the charge n on S¹ to n (card 81).
-}
module SRFormal.SphereJ where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.Truncation as T using (∣_∣ₕ)
open import Cubical.HITs.SetQuotients as SQ using (_/_ ; [_] ; squash/)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHom ; coHomGr ; 0ₕ ; _+ₕ_)
import Cubical.Cohomology.EilenbergMacLane.Groups.Sn as LibSn
import Cubical.ZCohomology.Base as ZC
import Cubical.ZCohomology.GroupStructure as ZG

open import SRFormal.EMRecognition using (isConnected→Conn)
open import SRFormal.Suspension using (χ₁ ; χ₂ ; Σ₁ ; Σ-charge ; Σ-GroupIso ; Σ-GroupIso-is-Σ)

private
  variable
    ℓ ℓ' : Level

------------------------------------------------------------------------
-- H¹(S²; G) = 0

module _ (G : AbGroup ℓ) where

  -- every map S² → K(G,1) is constant: S² is simply connected and K(G,1) is a 1-type
  S²→K₁-const : (f : S₊ 2 → EM G 1) (s : S₊ 2) → f s ≡ f north
  S²→K₁-const f s =
    cong (T.rec (hLevelEM G 1) f)
      (isContr→isProp (sphereConnected 2) ∣ s ∣ₕ ∣ north ∣ₕ)

  -- **H¹(S²; G) = 0**: every class is the zero class
  H¹S²≡0 : (x : coHom 1 G (S₊ 2)) → x ≡ 0ₕ 1 {G = G} {A = S₊ 2}
  H¹S²≡0 = ST.elim (λ _ → isOfHLevelPath 2 squash₂ _ _) λ f →
    PT.rec (squash₂ _ _)
      (λ p → cong ∣_∣₂ (funExt λ s → S²→K₁-const f s ∙ p))
      (isConnected→Conn 0 (isConnectedEM {G' = G} 1) (f north) (0ₖ {G = G} 1))

  isContr-H¹S² : isContr (coHom 1 G (S₊ 2))
  isContr-H¹S² = 0ₕ 1 {G = G} {A = S₊ 2} , λ x → sym (H¹S²≡0 x)

  -- the same, as an isomorphism with the trivial group; the library proves it too
  H¹S²≅0 : AbGroupEquiv (coHomGr 1 G (S₊ 2)) (trivialAbGroup {ℓ-zero})
  H¹S²≅0 = LibSn.Hⁿ[Sᵐ⁺ⁿ,G]≅0 G 0 0

------------------------------------------------------------------------
-- J(S²) = H¹(S²; A) / H¹(S²; B) = 0

module _ (A : AbGroup ℓ) (B : AbGroup ℓ') (ϕ : AbGroupHom B A) where

  -- the coefficient map H¹(S²; B) → H¹(S²; A), induced by ϕ : B → A (for the paper, ℤ → ℝ)
  ι : coHom 1 B (S₊ 2) → coHom 1 A (S₊ 2)
  ι = ST.map (λ f x → inducedFun-EM {G' = B} {H' = A} ϕ 1 (f x))

  -- two classes are identified when they differ by an integral class
  _∼_ : coHom 1 A (S₊ 2) → coHom 1 A (S₊ 2) → Type (ℓ-max ℓ ℓ')
  x ∼ y = ∥ Σ[ b ∈ coHom 1 B (S₊ 2) ] x ≡ _+ₕ_ {n = 1} {G = A} y (ι b) ∥₁

  -- **the flat holonomy J(S²) = H¹(S²; A) / H¹(S²; B)**
  J-S² : Type (ℓ-max ℓ ℓ')
  J-S² = coHom 1 A (S₊ 2) / _∼_

  -- **J(S²) = 0**
  isContr-J-S² : isContr J-S²
  isContr-J-S² =
    [ 0ₕ 1 {G = A} {A = S₊ 2} ] , SQ.elimProp (λ _ → squash/ _ _) (λ x → cong [_] (sym (H¹S²≡0 A x)))

------------------------------------------------------------------------
-- The charge at X = S² (card 81)

-- π₀Becoming(S²) = H²(S²; ℤ) ≅ ℤ
charge-S² : GroupIso (ZG.coHomGr 2 (S₊ 2)) ℤGroup
charge-S² = χ₂

-- suspension carries the charge n on S¹ to the charge n on S² (Lem two-Z)
charge-S²-suspension : (c : ZC.coHom 1 (S₊ 1))
  → Iso.fun (fst charge-S²) (Iso.fun (fst Σ-GroupIso) c) ≡ Iso.fun (fst χ₁) c
charge-S²-suspension c = cong (Iso.fun (fst χ₂)) (Σ-GroupIso-is-Σ c) ∙ Σ-charge c

------------------------------------------------------------------------
-- An instance: integral coefficients on both sides

open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)

isContr-J-S²-ℤ : isContr (J-S² ℤAbGroup ℤAbGroup idGroupHom)
isContr-J-S²-ℤ = isContr-J-S² ℤAbGroup ℤAbGroup idGroupHom
