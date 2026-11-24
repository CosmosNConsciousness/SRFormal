{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  One U(1) (Stage 13; cards 106–108). [Sh] = Shulman, arXiv:1509.07584v3.

  The coequalizer R/ℤ of id, (+1) : R ⇉ R ([Sh] Def 9.1; card 106) is the quotient group
  U(1) = R/ℤ·1 (card 107):
  • [Sh] Cor {UA} 9.4: "The topological circle 𝕊¹ is a set." It follows from Thm 9.2
    (CoeqSet) since the ℤ-action r ↦ r + n is free: "the unique ring homomorphism Z → R is
    injective, which just says that R has characteristic 0."
  • A set-level coequalizer is the set quotient, so R/ℤ ≃ U(1) as types.

  So both results of target (a) are about the single object U1 of U1Group:
  (a1) ʃU(1) ≃ S¹, pointed at the class of 0;
  (a2) ʃBU(1) ≃∙ K(ℤ,2), with BU(1) = EM₁ U1 (card 108).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos ; negsuc)
open import Cubical.Data.Nat using (zero ; suc)
open import Cubical.Algebra.Group
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base)
open import Cubical.HITs.SetQuotients as SQ using (eq/ ; squash/)
open import Cubical.HITs.PropositionalTruncation as PT using (∣_∣₁)
open import Cubical.HITs.Nullification using (Null ; ∣_∣ ; isNull≡ ; isNull-Null)
open import Cubical.HITs.Nullification.Properties using (elim)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.CoeqSet
open import SRFormal.Cohesion.NullLemmas using (isNullConn ; Null-map ; null-equiv)

module SRFormal.Cohesion.CircleU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.U1Group Rring char0 using (R ; G ; ιhom ; ι-inj ; U1 ; π)
open import SRFormal.Cohesion.ShapeCircle J♭crisp S¹crisp Rring r♭→ using (ʃ ; R/ℤ ; ʃR/ℤ≃S¹)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃBU∙ ; ʃBU≃∙K₂)

open CommRingStr (snd Rring) using (0r ; 1r ; _+_ ; -_ ; +Assoc ; +Comm ; +IdL ; +IdR ; +InvL ; +InvR ; is-set)

private
  ι : ℤ → R
  ι = fst ιhom

------------------------------------------------------------------------
-- (+1) is an equivalence, and its ℤ-action is free

e+1 : R ≃ R
e+1 = isoToEquiv (iso (_+ 1r) (_+ (- 1r))
  (λ x → sym (+Assoc x (- 1r) 1r) ∙ cong (x +_) (+InvL 1r) ∙ +IdR x)
  (λ x → sym (+Assoc x 1r (- 1r)) ∙ cong (x +_) (+InvR 1r) ∙ +IdR x))

-- n ↦ (r ↦ r + n)
fpow-ι : (n : ℤ) (r : R) → fpow is-set e+1 n r ≡ r + ι n
fpow-ι (pos zero) r = sym (+IdR r)
fpow-ι (pos (suc n)) r =
  cong (_+ 1r) (fpow-ι (pos n) r) ∙ sym (+Assoc r (ι (pos n)) 1r) ∙ cong (r +_) (+Comm (ι (pos n)) 1r)
fpow-ι (negsuc zero) r = refl
fpow-ι (negsuc (suc n)) r =
  cong (_+ (- 1r)) (fpow-ι (negsuc n) r) ∙ sym (+Assoc r (ι (negsuc n)) (- 1r))
  ∙ cong (r +_) (+Comm (ι (negsuc n)) (- 1r))

-- freeness: characteristic 0 ([Sh] Cor 9.4)
free : (r : R) (m n : ℤ) → fpow is-set e+1 n r ≡ fpow is-set e+1 m r → m ≡ n
free r m n p = sym (ι-inj n m (GroupTheory.·CancelL G r (sym (fpow-ι n r) ∙ p ∙ fpow-ι m r)))

-- **[Sh] Cor 9.4**: the topological circle R/ℤ is a set
isSetR/ℤ : isSet R/ℤ
isSetR/ℤ = isSetCoeq is-set e+1 free

------------------------------------------------------------------------
-- R/ℤ ≃ U(1)

private
  minus-one : (r : R) → r + (- (r + 1r)) ≡ - 1r
  minus-one r =
    cong (r +_) (GroupTheory.invDistr G r 1r ∙ +Comm (- 1r) (- r))
    ∙ +Assoc r (- r) (- 1r) ∙ cong (_+ (- 1r)) (+InvR r) ∙ +IdL (- 1r)

  plus-diff : (x y : R) → y + (x + (- y)) ≡ x
  plus-diff x y = cong (y +_) (+Comm x (- y)) ∙ +Assoc y (- y) x ∙ cong (_+ x) (+InvR y) ∙ +IdL x

to-U1 : R/ℤ → fst U1
to-U1 [ r ] = π r
to-U1 (shift r i) = eq/ r (r + 1r) ∣ negsuc zero , sym (minus-one r) ∣₁ i

from-U1 : fst U1 → R/ℤ
from-U1 = SQ.rec isSetR/ℤ [_] λ x y → PT.rec (isSetR/ℤ _ _) λ (n , p) →
  cong [_] (sym (plus-diff x y) ∙ cong (y +_) (sym p) ∙ sym (fpow-ι n y)) ∙ sym (shiftPow is-set e+1 n y)

private
  to-from : (u : fst U1) → to-U1 (from-U1 u) ≡ u
  to-from = SQ.elimProp (λ _ → squash/ _ _) (λ r → refl)

  from-to : (x : R/ℤ) → from-U1 (to-U1 x) ≡ x
  from-to [ r ] = refl
  from-to (shift r i) = isProp→PathP (λ i → isSetR/ℤ (from-U1 (to-U1 (shift r i))) (shift r i)) refl refl i

-- **the coequalizer R/ℤ is the quotient group U(1)**
R/ℤ≃U1 : R/ℤ ≃ fst U1
R/ℤ≃U1 = isoToEquiv (iso to-U1 from-U1 to-from from-to)

------------------------------------------------------------------------
-- (a1) and (a2) on U(1)

private
  S = Line Rring

  contr-conn : {X : Type} → isContr X → isNullConn S X
  contr-conn (x₀ , h) = ∣ x₀ ∣ , elim (λ _ → isNull≡ (isNull-Null S)) (λ x → cong ∣_∣ (h x))

  from-U1-equiv : isEquiv from-U1
  from-U1-equiv = isoToIsEquiv (iso from-U1 to-U1 from-to to-from)

-- **(a1) ʃU(1) ≃ S¹** ([Sh] Thm 9.17, with Cor 9.4)
ʃU1≃S¹ : ʃ (fst U1) ≃ S¹
ʃU1≃S¹ = compEquiv
  (Null-map S from-U1 (λ y → contr-conn (equiv-proof from-U1-equiv y)) ,
   null-equiv S from-U1 (λ y → contr-conn (equiv-proof from-U1-equiv y)))
  ʃR/ℤ≃S¹

ʃU1≃S¹-pt : equivFun ʃU1≃S¹ ∣ π 0r ∣ ≡ base
ʃU1≃S¹-pt = refl

-- **(a2) ʃBU(1) ≃∙ K(ℤ,2)**, BU(1) = EM₁ U1 (card 108), for the same U1
ʃBU1≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ (ʃ (EM₁ U1) , snd ʃBU∙)
ʃBU1≃∙K₂ = ʃBU≃∙K₂
