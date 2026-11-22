{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Thm "Charge-as-Witness, single-stage general case" (thm:charge-witness-general), with G an
  H-space (card 88).

  The paper's G is a connected Lie group with π_k(G) ≅ E; the charge is [X, G] for Π X ≃ S^k,
  "the free and based homotopy sets agreeing because G is a connected H-space", so that
  [X, G] ≅ π_k(G) ≅ E, and Φ carries it on to π_{k+1}(K(E, k+1)).

  Here G is any pointed type with an H-space structure that is connected. Proved:
    • a connected H-space is left-invertible (each μ x is an equivalence), hence homogeneous;
    • free and based homotopy classes into G agree:  ∥ A →∙ G ∥₂ ≅ ∥ typ A → typ G ∥₂;
    • the charge [S^k, G] ≅ π_k(G) (k ≥ 1), and, given π_k(G) ≅ E as groups, the composite
      Φ_G : [S^k, G] ≅ π_k(G) ≅ E ≅ π_{k+1}(K(E, k+1)) (card 87).
-}
module SRFormal.ChargeWitnessHSpace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.EilenbergMacLane.Base

open import SRFormal.Delooping using (πEM)

module _ {ℓ : Level} (G : Pointed ℓ) (hG : HSpace G)
         (conn : (x : typ G) → ∥ pt G ≡ x ∥₁) where

  open HSpace hG

  -- a connected H-space is left-invertible: μ x is an equivalence for every x, because being an
  -- equivalence is a proposition and μ (pt G) ≃ id
  leftInv : LeftInvHSpace hG
  LeftInvHSpace.μ-equiv leftInv x =
    PT.rec (isPropIsEquiv _) (λ p → subst (λ y → isEquiv (μ y)) p μ-pt-isEquiv) (conn x)
    where
    μ-pt-isEquiv : isEquiv (μ (pt G))
    μ-pt-isEquiv = subst isEquiv (sym (funExt μₗ)) (idIsEquiv (typ G))

  open LeftInvHSpace leftInv

  -- free and based homotopy classes of maps into G agree
  module _ {ℓ' : Level} (A : Pointed ℓ') where

    -- translate f so that it is based: x ↦ μ⁻¹ (f a₀) (f x)
    rebase : (typ A → typ G) → A →∙ G
    rebase f = (λ x → μ⁻¹ (f (pt A)) (f x)) , μ⁻¹ᵣ (f (pt A))

    free≅based : Iso ∥ A →∙ G ∥₂ ∥ (typ A → typ G) ∥₂
    Iso.fun free≅based = ST.map fst
    Iso.inv free≅based = ST.map rebase
    Iso.rightInv free≅based = ST.elim (λ _ → isOfHLevelPath 2 squash₂ _ _)
      λ f → PT.rec (squash₂ _ _)
        (λ p → cong ∣_∣₂ (funExt λ x → cong (λ y → μ⁻¹ y (f x)) (sym p) ∙ μ⁻¹ₗ (f x)))
        (conn (f (pt A)))
    Iso.leftInv free≅based = ST.elim (λ _ → isOfHLevelPath 2 squash₂ _ _)
      λ f∙ → cong ∣_∣₂ (→∙HSpace≡ hG leftInv
        (funExt λ x → cong (λ y → μ⁻¹ y (fst f∙ x)) (snd f∙) ∙ μ⁻¹ₗ (fst f∙ x)))

  -- the charge [S^k, G] (free homotopy classes) is π_k(G), k = j + 1 ≥ 1
  charge≅π : (j : ℕ) → Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc j) G)
  charge≅π j = compIso (invIso (free≅based (S₊∙ (suc j)))) (fst (π'Gr≅πGr j G))

  -- given π_k(G) ≅ E, the semantic function Φ_G : [S^k, G] ≅ π_{k+1}(K(E, k+1))
  module _ (E : AbGroup ℓ) (j : ℕ) (e : GroupIso (πGr j G) (AbGroup→Group E)) where

    Φ-G : Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc (suc j)) (EM∙ E (suc (suc j))))
    Φ-G = compIso (charge≅π j) (compIso (fst e) (fst (πEM E (suc j))))

    -- the part from π_k(G) on is a group isomorphism
    Φ-G-hom : GroupIso (πGr j G) (πGr (suc j) (EM∙ E (suc (suc j))))
    Φ-G-hom = compGroupIso e (πEM E (suc j))

------------------------------------------------------------------------
-- The U(1) instance as a check: G = S¹ with its H-space structure, k = 1, E = ℤ.
-- It gives [S¹, S¹] ≅ π₂(K(ℤ,2)), the charge-as-witness map of card 86 in this route.

open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅ℤ)
open import Cubical.ZCohomology.Groups.Sn using (Sn-connected)

Φ-U1 : Iso ∥ (S₊ 1 → S₊ 1) ∥₂ (π 2 (EM∙ ℤAbGroup 2))
Φ-U1 = Φ-G (S₊∙ 1) S1-HSpace (Sn-connected 0) ℤAbGroup 0 (πₙSⁿ≅ℤ 0)
