{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Free classes of maps from the circle into K(A,1), A abelian (Step 1; card 151, generic part).

  For the flat output of P1 Rem "The flat output and the charge are different data": "for
  $\Pi X\simeq S^{1}$ … its components form $\mathrm{Hom}(\pi_1(X),U(1))\cong U(1)$, the holonomy, a
  continuum." Here, for every abelian group A:
      ∥ S¹ → K(A,1) ∥₂ ≅ A        (`S¹-classes-EM₁`)
  K(A,1) = EM A 1 is a connected H-space (addition +ₖ), so free and based classes agree (card 92,
  `charge≅π`), and π₁(K(A,1)) ≅ A (card 89, `π₁BE`). This is Hom(π₁S¹, A) = Hom(ℤ, A) ≅ A.
-}
module SRFormal.EM1Classes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.Group
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_ ; lUnitₖ ; rUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM₁)

open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.ChargeWitnessHSpace using (charge≅π)
open import SRFormal.DeloopingNonAbelian using (π₁BE)

module _ {ℓ : Level} (A : AbGroup ℓ) where

  -- K(A,1) is an H-space under +ₖ
  EM₁-HSpace : HSpace (EM∙ A 1)
  HSpace.μ EM₁-HSpace = _+ₖ_ {G = A} {n = 1}
  HSpace.μₗ EM₁-HSpace = lUnitₖ {G = A} 1
  HSpace.μᵣ EM₁-HSpace = rUnitₖ {G = A} 1
  HSpace.μₗᵣ EM₁-HSpace = refl

  EM₁-conn : (x : EM A 1) → ∥ embase ≡ x ∥₁
  EM₁-conn x = isConnected→Conn 0 (isConnectedEM₁ (AbGroup→Group A)) embase x

  -- **∥ S¹ → K(A,1) ∥₂ ≅ A**
  S¹-classes-EM₁ : Iso ∥ (S¹ → EM A 1) ∥₂ (fst A)
  S¹-classes-EM₁ = compIso (charge≅π (EM∙ A 1) EM₁-HSpace EM₁-conn 0)
                           (invIso (fst (π₁BE (AbGroup→Group A))))
