{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Card 142 (Stage 23): P3 Rem 6.3 "Completeness of the causal syntax", in its 1-categorical form.

  The one-object category B M of a monoid M is univalent (Rezk-complete, Cubical.Categories'
  isUnivalent) iff the unit is the only invertible element of M. Hence
  * B (ℕ, +, 0) is univalent: the causal syntax End(x) ≅ (ℕ,+,0) is complete;
  * B (ℤ/2, ⊕, false) is not: a non-trivial inverse breaks completeness.
  The arithmetic input "the only invertible element of (ℕ,+,0) is 0" is Lean card 2
  (`isUnit_end_x_iff`), reproved here as `ℕ-only-unit`.
-}
module SRFormal.CausalCompleteness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit
open import Cubical.Data.Nat
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary
open import Cubical.Categories.Category

private variable ℓ ℓ₁ ℓ₂ : Level

-- a monoid, as raw data
record MonoidData (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    M     : Type ℓ
    isSetM : isSet M
    unit  : M
    _∙M_   : M → M → M
    idl   : ∀ x → unit ∙M x ≡ x
    idr   : ∀ x → x ∙M unit ≡ x
    assoc : ∀ x y z → (x ∙M y) ∙M z ≡ x ∙M (y ∙M z)

open MonoidData

-- the one-object category of a monoid
B : MonoidData ℓ → Category ℓ-zero ℓ
B Mo .Category.ob = Unit
B Mo .Category.Hom[_,_] _ _ = Mo .M
B Mo .Category.id = Mo .unit
B Mo .Category._⋆_ f g = Mo ._∙M_ f g
B Mo .Category.⋆IdL = Mo .idl
B Mo .Category.⋆IdR = Mo .idr
B Mo .Category.⋆Assoc = Mo .assoc
B Mo .Category.isSetHom = Mo .isSetM

-- "the unit is the only invertible element"
OnlyUnit : MonoidData ℓ → Type ℓ
OnlyUnit Mo = ∀ f g → Mo ._∙M_ g f ≡ Mo .unit → Mo ._∙M_ f g ≡ Mo .unit → f ≡ Mo .unit

private
  isEquivContr : {A : Type ℓ₁} {C : Type ℓ₂} (f : A → C) → isContr A → isContr C → isEquiv f
  isEquivContr f cA cC = isoToIsEquiv (iso f (λ _ → cA .fst) (λ c → isContr→isProp cC _ _)
    (λ a → isContr→isProp cA _ _))

module _ (Mo : MonoidData ℓ) where

  private C = B Mo

  idCI : CatIso C tt tt
  idCI = idCatIso

  -- if only the unit is invertible, the isomorphisms ⋆ ≅ ⋆ form a contractible type
  isContrIso : OnlyUnit Mo → isContr (CatIso C tt tt)
  isContrIso h = idCI , λ φ → CatIso≡ _ _ (sym (h (φ .fst) (φ .snd .isIso.inv)
    (φ .snd .isIso.sec) (φ .snd .isIso.ret)))

  -- **completeness**: only the unit invertible ⇒ B M univalent
  univalent-of-onlyUnit : OnlyUnit Mo → isUnivalent C
  univalent-of-onlyUnit h .isUnivalent.univ tt tt =
    isEquivContr pathToIso (isContr→isContrPath isContrUnit tt tt) (isContrIso h)

  -- and conversely: B M univalent ⇒ only the unit invertible
  onlyUnit-of-univalent : isUnivalent C → OnlyUnit Mo
  onlyUnit-of-univalent U f g sec ret =
    cong fst (isContr→isProp cIso (f , isiso g sec ret) idCI)
    where
      eqv : (tt ≡ tt) ≃ CatIso C tt tt
      eqv = pathToIso , U .isUnivalent.univ tt tt
      cIso : isContr (CatIso C tt tt)
      cIso = isOfHLevelRespectEquiv 0 eqv (isContr→isContrPath isContrUnit tt tt)

  univalent≃onlyUnit : isUnivalent C ≃ OnlyUnit Mo
  univalent≃onlyUnit = propBiimpl→Equiv isPropIsUnivalent
    (isPropΠ4 λ _ _ _ _ → Mo .isSetM _ _) onlyUnit-of-univalent univalent-of-onlyUnit

-- (ℕ, +, 0)
ℕMon : MonoidData ℓ-zero
ℕMon .M = ℕ
ℕMon .isSetM = isSetℕ
ℕMon .unit = 0
ℕMon ._∙M_ = _+_
ℕMon .idl _ = refl
ℕMon .idr = +-zero
ℕMon .assoc x y z = sym (+-assoc x y z)

-- the only invertible element of (ℕ,+,0) is 0 (Lean card 2, `isUnit_end_x_iff`)
ℕ-only-unit : OnlyUnit ℕMon
ℕ-only-unit f g sec ret = m+n≡0→m≡0×n≡0 ret .fst

-- **P3 Rem 6.3, 1-categorical form**: the causal syntax category is complete
Bℕ-univalent : isUnivalent (B ℕMon)
Bℕ-univalent = univalent-of-onlyUnit ℕMon ℕ-only-unit

-- (ℤ/2, ⊕, false): a monoid with a non-trivial inverse
ℤ2Mon : MonoidData ℓ-zero
ℤ2Mon .M = Bool
ℤ2Mon .isSetM = isSetBool
ℤ2Mon .unit = false
ℤ2Mon ._∙M_ = _⊕_
ℤ2Mon .idl _ = refl
ℤ2Mon .idr = ⊕-identityʳ
ℤ2Mon .assoc x y z = sym (⊕-assoc x y z)

-- **non-vacuity**: B(ℤ/2) is not univalent
Bℤ2-not-univalent : ¬ isUnivalent (B ℤ2Mon)
Bℤ2-not-univalent U = true≢false (onlyUnit-of-univalent ℤ2Mon U true true refl refl)
