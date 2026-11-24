{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The circle group U(1) := R/ℤ (Stage 13; card 107).

  R is the line of the axioms (a commutative ring of characteristic 0). ℤ → R is n ↦ n·1.
  U(1) is the quotient group R / ℤ·1, and π : R → U(1) is the quotient map. Its kernel is ℤ:
  π r = 0 iff r = n·1 for a unique n, since R has characteristic 0 (`char0`).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; _+_ ; -_ ; _-_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup
open import Cubical.Algebra.Group.QuotientGroup
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_ ; distrℤ·)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetQuotients as SQ using ([_] ; eq/ ; squash/)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.Relation.Binary.Base
open import Cubical.HITs.SetQuotients.Properties using (isEquivRel→TruncIso)

open import SRFormal.Cohesion.Axioms using (Radd ; fromℤ)

module SRFormal.Cohesion.U1Group
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  where

open CommRingStr (snd Rring) using (0r ; 1r) renaming (_+_ to _+R_ ; -_ to -R_)

R : Type
R = fst Rring

G : Group ℓ-zero
G = Radd Rring

open GroupStr (snd G) using (·IdR ; ·InvR ; ·Assoc ; ·IdL ; is-set) renaming (_·_ to _⊕_ ; inv to neg ; 1g to 0G)

private
  ι : ℤ → R
  ι = fromℤ Rring

-- ι : ℤ → R is a group homomorphism
ιhom : GroupHom ℤGroup G
ιhom = ι , makeIsGroupHom (λ a b → distrℤ· G 1r a b)

private
  comm : (x y : R) → x ⊕ y ≡ y ⊕ x
  comm = CommRingStr.+Comm (snd Rring)

  ι-pres- : (a b : ℤ) → ι (a - b) ≡ ι a ⊕ neg (ι b)
  ι-pres- a b = IsGroupHom.pres· (snd ιhom) a (- b) ∙ cong (ι a ⊕_) (IsGroupHom.presinv (snd ιhom) b)


-- ι is injective (characteristic 0)
ι-inj : (a b : ℤ) → fst ιhom a ≡ fst ιhom b → a ≡ b
ι-inj a b p =
  sym (ℤ.minusPlus b a)
  ∙ cong (_+ b) (char0 (a - b) (ι-pres- a b ∙ cong (_⊕ neg (ι b)) p ∙ ·InvR (ι b)))
  ∙ ℤ.+Comm (pos 0) b

-- the normal subgroup ℤ·1 ⊆ R
Z1 : NormalSubgroup G
Z1 = imSubgroup ιhom , isNormalIm ιhom comm

-- **U(1) := R / ℤ**
U1 : Group ℓ-zero
U1 = G / Z1

π : R → fst U1
π r = [ r ]

πhom : GroupHom G U1
πhom = π , makeIsGroupHom (λ _ _ → refl)

private
  _≈_ : R → R → Type
  x ≈ y = isInIm ιhom (x ⊕ neg y)

  ~prop : (x y : R) → isProp (x ≈ y)
  ~prop x y = isPropIsInIm ιhom _

  ~equiv : BinaryRelation.isEquivRel _≈_
  BinaryRelation.isEquivRel.reflexive ~equiv x = ∣ pos 0 , IsGroupHom.pres1 (snd ιhom) ∙ sym (·InvR x) ∣₁
  BinaryRelation.isEquivRel.symmetric ~equiv x y =
    PT.map λ { (n , p) → - n , IsGroupHom.presinv (snd ιhom) n ∙ cong neg p ∙ GroupTheory.invDistr G _ _
                              ∙ cong (_⊕ neg x) (GroupTheory.invInv G y) }
  BinaryRelation.isEquivRel.transitive ~equiv x y z =
    PT.map2 λ { (n , p) (m , q) → n + m ,
      IsGroupHom.pres· (snd ιhom) n m ∙ cong₂ _⊕_ p q
      ∙ sym (·Assoc _ _ _) ∙ cong (x ⊕_) (·Assoc _ _ _ ∙ cong (_⊕ neg z) (·InvL' y) ∙ ·IdL _) }
    where
    ·InvL' : (y : R) → neg y ⊕ y ≡ 0G
    ·InvL' = GroupStr.·InvL (snd G)

-- **the kernel of π is ℤ**: π r ≡ 0 iff r = ι n for a unique n
ker : Type
ker = Σ[ r ∈ R ] (π r ≡ π 0G)

private
  isProp-preim : (r : R) → isProp (Σ[ n ∈ ℤ ] ι n ≡ r)
  isProp-preim r (n , p) (m , q) = Σ≡Prop (λ _ → is-set _ _) (ι-inj n m (p ∙ sym q))

  π≡0→preim : (r : R) → π r ≡ π 0G → Σ[ n ∈ ℤ ] ι n ≡ r
  π≡0→preim r h =
    PT.rec (isProp-preim r)
      (PT.rec (isProp-preim r) (λ { (n , p) → n , p ∙ cong (r ⊕_) (GroupTheory.inv1g G) ∙ ·IdR r }))
      (Iso.fun (isEquivRel→TruncIso ~equiv r 0G) h)

  preim→π≡0 : (n : ℤ) → π (ι n) ≡ π 0G
  preim→π≡0 n = eq/ _ _ ∣ n , sym (cong (ι n ⊕_) (GroupTheory.inv1g G) ∙ ·IdR (ι n)) ∣₁

ker≅ℤ : Iso ℤ ker
Iso.fun ker≅ℤ n = ι n , preim→π≡0 n
Iso.inv ker≅ℤ (r , h) = fst (π≡0→preim r h)
Iso.rightInv ker≅ℤ (r , h) = Σ≡Prop (λ _ → squash/ _ _) (snd (π≡0→preim r h))
Iso.leftInv ker≅ℤ n = cong fst (isProp-preim (ι n) (π≡0→preim (ι n) (preim→π≡0 n)) (n , refl))

-- π is surjective
π-surj : (u : fst U1) → ∥ Σ[ r ∈ R ] π r ≡ u ∥₁
π-surj = SQ.elimProp (λ _ → PT.squash₁) (λ r → ∣ r , refl ∣₁)
