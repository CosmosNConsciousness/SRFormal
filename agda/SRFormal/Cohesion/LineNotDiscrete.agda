{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The line is not ℤ (audit of 82a1779, point "r131 / (c) rows: do the axioms admit R = ℤ?";
  card 200).

  • `R-not-discrete`: R is not discrete, i.e. ε : ♭R → R is not an equivalence. From
    characteristic 0 and R♭ (→) alone: a discrete crisp R is R-null, so the identity of R is
    constant and 0 = 1, against characteristic 0. So a discrete ring such as ℤ is not a model of
    the line for the axioms of groups (b2) and (c).
  • `♭U1-half≢0` and `♭U1-nontrivial`: with R a ℚ-algebra (card 119), ♭U(1) has a crisp point
    other than 0, the class of 1/2. Without that axiom no crisp non-integer point of R is
    available, and the library does not show ♭U(1) ≠ 1 (card 200, Difference 1).
-}

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.PathSplit using (isPathSplitEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ ; snotz)
open import Cubical.Data.Int using (ℤ ; pos ; isEven) renaming (_+_ to _+ℤ_)
open import Cubical.Data.Int.Properties using (injPos)
open import Cubical.Data.Int.IsEven using (isOddIsOdd→IsEven ; isEvenIsEven→IsEven)
open import Cubical.Data.Bool using (Bool ; true ; false ; true≢false)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.HITs.Nullification using (isNull)
open import Cubical.Tactics.CommRingSolver

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms

module SRFormal.Cohesion.LineNotDiscrete
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  where

open import SRFormal.Cohesion.U1Group Rring char0 using (R ; ιhom ; ι-inj ; U1 ; π ; ker≅ℤ)
open CommRingStr (snd Rring) using (0r ; 1r ; _+_ ; _·_ ; +IdR)

private
  one : fromℤ Rring (pos 1) ≡ 1r
  one = +IdR 1r

  -- n + n is even, so it is not 1
  n+n≢1 : (n : ℤ) → n +ℤ n ≡ pos 1 → ⊥
  n+n≢1 n p = true≢false (sym (lem (isEven n) refl) ∙ cong isEven p)
    where
    lem : (b : Bool) → isEven n ≡ b → isEven (n +ℤ n) ≡ true
    lem true q = isEvenIsEven→IsEven n n q q
    lem false q = isOddIsOdd→IsEven n n q q

------------------------------------------------------------------------
-- **R is not discrete** (characteristic 0 and R♭ (→))

R-not-discrete : (@♭ r♭→ : R♭→ Rring) → isEquiv (ε {A = R}) → ⊥
R-not-discrete r♭→ e = snotz (injPos (char0 (pos 1) (one ∙ sym 0≡1)))
  where
  null : isNull (Line Rring) R
  null = r♭→ R e

  -- a section of const : R → (R → R) at the identity: a point a with (λ _ → a) ≡ id
  s : Σ[ a ∈ R ] (λ (_ : R) → a) ≡ (λ x → x)
  s = isPathSplitEquiv.sec (null tt) .fst (λ x → x) , isPathSplitEquiv.sec (null tt) .snd (λ x → x)

  0≡1 : 0r ≡ 1r
  0≡1 = sym (funExt⁻ (snd s) 0r) ∙ funExt⁻ (snd s) 1r

------------------------------------------------------------------------
-- **♭U(1) is not trivial when R is a ℚ-algebra**: the class of 1/2

module _ (@♭ qa : ℚAlgebra Rring) where

  half : R
  half = fst (qa 1)

  half+half : half + half ≡ 1r
  half+half = sym (lem half) ∙ snd (qa 1)
    where
    lem : (h : R) → fromℤ Rring (pos 2) · h ≡ h + h
    lem h = solve! Rring

  ♭U1-half : ♭ (fst U1)
  ♭U1-half = con (π half)

  ♭U1-zero : ♭ (fst U1)
  ♭U1-zero = con (π 0r)

  -- π(1/2) ≡ π 0 would make 1/2 = ι n, so ι (n + n) = 1 = ι 1 and n + n = 1
  πhalf≢0 : π half ≡ π 0r → ⊥
  πhalf≢0 h = n+n≢1 n (ι-inj (n +ℤ n) (pos 1)
    (IsGroupHom.pres· (snd ιhom) n n ∙ cong₂ _+_ q q ∙ half+half ∙ sym one))
    where
    n : ℤ
    n = Iso.inv ker≅ℤ (half , h)

    q : fst ιhom n ≡ half
    q = cong fst (Iso.rightInv ker≅ℤ (half , h))

  ♭U1-half≢0 : ♭U1-half ≡ ♭U1-zero → ⊥
  ♭U1-half≢0 p = πhalf≢0 (cong ε p)

  ♭U1-nontrivial : isContr (♭ (fst U1)) → ⊥
  ♭U1-nontrivial c = ♭U1-half≢0 (sym (snd c ♭U1-half) ∙ snd c ♭U1-zero)
