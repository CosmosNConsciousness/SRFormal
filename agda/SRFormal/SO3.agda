{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  SO(3) as the unit quaternions modulo ±1 (Step 10a (a); card 176).

  For a commutative ring R, the Hamilton product respects the antipodal identification of the unit
  3-sphere: (−p)q = −(pq) = p(−q), and the conjugate of −p is −p̄. So the quotient
  RPSph3 = Sph R 3 / ±1 (Cited.agda) is a group, `SO3 R`, the quotient of SU(2) (Quaternions) by
  its centre {±1}. Over the line of the cohesive layer this is SO(3) as a crisp group; its
  underlying type is the manifold of the cited instance SO(3) ≅ ℝP³ (card 176).
-}
module SRFormal.SO3 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Vec using (Vec ; [] ; _∷_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Tactics.CommRingSolver
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetQuotients as SQ using (_/_ ; [_] ; eq/ ; squash/)

open import SRFormal.Cohesion.Cited using (Sph ; sumSq ; vneg ; _∼±_ ; RPSph3)
open import SRFormal.Quaternions using (qmul ; qconj ; cong₄ ; SU2)

module _ (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)

  private
    V = Vec (fst R) 4
    S3 = Sph R 3
    _∼_ = _∼±_ R
    neg : V → V
    neg = vneg R

    module SU = GroupStr (snd (SU2 R))

  -- the sign commutes with the operations
  qmul-negl : (p q : V) → qmul R (neg p) q ≡ neg (qmul R p q)
  qmul-negl (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) =
    cong₄ R (solve! R) (solve! R) (solve! R) (solve! R)

  qmul-negr : (p q : V) → qmul R p (neg q) ≡ neg (qmul R p q)
  qmul-negr (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) =
    cong₄ R (solve! R) (solve! R) (solve! R) (solve! R)

  qconj-neg : (p : V) → qconj R (neg p) ≡ neg (qconj R p)
  qconj-neg (a ∷ b ∷ c ∷ d ∷ []) = cong₄ R (solve! R) (solve! R) (solve! R) (solve! R)

  -- the operations respect ±1
  private
    resp-l : (p p' q : S3) → p ∼ p' → SU._·_ p q ∼ SU._·_ p' q
    resp-l p p' q = PT.map λ
      { (inl r) → inl (cong (λ v → qmul R v (fst q)) r)
      ; (inr r) → inr (cong (λ v → qmul R v (fst q)) r ∙ qmul-negl (fst p') (fst q)) }

    resp-r : (p q q' : S3) → q ∼ q' → SU._·_ p q ∼ SU._·_ p q'
    resp-r p q q' = PT.map λ
      { (inl r) → inl (cong (qmul R (fst p)) r)
      ; (inr r) → inr (cong (qmul R (fst p)) r ∙ qmul-negr (fst p) (fst q')) }

    resp-inv : (p p' : S3) → p ∼ p' → SU.inv p ∼ SU.inv p'
    resp-inv p p' = PT.map λ
      { (inl r) → inl (cong (qconj R) r)
      ; (inr r) → inr (cong (qconj R) r ∙ qconj-neg (fst p')) }

    _·'_ : RPSph3 R → RPSph3 R → RPSph3 R
    _·'_ = SQ.rec2 squash/ (λ p q → [ SU._·_ p q ])
      (λ p p' q r → eq/ _ _ (resp-l p p' q r))
      (λ p q q' r → eq/ _ _ (resp-r p q q' r))

    inv' : RPSph3 R → RPSph3 R
    inv' = SQ.rec squash/ (λ p → [ SU.inv p ]) (λ p p' r → eq/ _ _ (resp-inv p p' r))

    e' : RPSph3 R
    e' = [ SU.1g ]

  -- **SO(3) = SU(2)/{±1}**
  SO3 : Group ℓ-zero
  SO3 = makeGroup e' _·'_ inv' squash/
    (SQ.elimProp3 (λ _ _ _ → squash/ _ _) λ p q s → cong [_] (SU.·Assoc p q s))
    (SQ.elimProp (λ _ → squash/ _ _) λ p → cong [_] (SU.·IdR p))
    (SQ.elimProp (λ _ → squash/ _ _) λ p → cong [_] (SU.·IdL p))
    (SQ.elimProp (λ _ → squash/ _ _) λ p → cong [_] (SU.·InvR p))
    (SQ.elimProp (λ _ → squash/ _ _) λ p → cong [_] (SU.·InvL p))

  -- its underlying type is the manifold RPSph3 of the cited instance
  SO3-carrier : fst SO3 ≡ RPSph3 R
  SO3-carrier = refl

  -- the quotient map SU(2) → SO(3) is a homomorphism (the double cover)
  q-hom : (p q : S3) → Path (fst SO3) [ SU._·_ p q ] (GroupStr._·_ (snd SO3) [ p ] [ q ])
  q-hom p q = refl
