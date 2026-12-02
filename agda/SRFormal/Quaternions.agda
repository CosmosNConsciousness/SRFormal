{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Unit quaternions over a commutative ring: the group SU(2) on the 3-sphere (Step 10a (a); card 175).

  For a commutative ring R, the Hamilton product on R⁴ preserves the norm (Euler's four-square identity),
  is associative and unital, and q · q̄ = |q|². So the unit sphere Sph R 3 = {q : R⁴ | |q|² = 1}
  (Cited.agda's `Sph`) is a group, `SU2 R`, with inverse the conjugate. Over the line of the cohesive
  layer this is SU(2) as a crisp group, whose underlying type is the 3-sphere of the cited Layer 2
  hypothesis (card 167).
-}
module SRFormal.Quaternions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Vec using (Vec ; [] ; _∷_)
open import Cubical.Data.Vec.Properties using (module VecPath)
open VecPath using (isOfHLevelVec)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Tactics.CommRingSolver

open import SRFormal.Cohesion.Cited using (Sph ; sumSq)

module _ (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)

  private
    V = Vec (fst R) 4

  -- the Hamilton product
  qmul : V → V → V
  qmul (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) =
      (a · e - b · f - c · g - d · h)
    ∷ (a · f + b · e + c · h - d · g)
    ∷ (a · g - b · h + c · e + d · f)
    ∷ (a · h + b · g - c · f + d · e) ∷ []

  qconj : V → V
  qconj (a ∷ b ∷ c ∷ d ∷ []) = a ∷ (- b) ∷ (- c) ∷ (- d) ∷ []

  qone : V
  qone = 1r ∷ 0r ∷ 0r ∷ 0r ∷ []

  -- Euler's four-square identity
  norm-mul : (p q : V) → sumSq R (qmul p q) ≡ sumSq R p · sumSq R q
  norm-mul (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) = solve! R

  norm-conj : (p : V) → sumSq R (qconj p) ≡ sumSq R p
  norm-conj (a ∷ b ∷ c ∷ d ∷ []) = solve! R

  cong₄ : {x x' y y' z z' w w' : fst R} → x ≡ x' → y ≡ y' → z ≡ z' → w ≡ w'
    → Path V (x ∷ y ∷ z ∷ w ∷ []) (x' ∷ y' ∷ z' ∷ w' ∷ [])
  cong₄ p q r s i = p i ∷ q i ∷ r i ∷ s i ∷ []

  qassoc : (p q s : V) → qmul p (qmul q s) ≡ qmul (qmul p q) s
  qassoc (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) (i ∷ j ∷ k ∷ l ∷ []) =
    cong₄ (solve! R) (solve! R) (solve! R) (solve! R)

  qrid : (p : V) → qmul p qone ≡ p
  qrid (a ∷ b ∷ c ∷ d ∷ []) = cong₄ (solve! R) (solve! R) (solve! R) (solve! R)

  qlid : (p : V) → qmul qone p ≡ p
  qlid (a ∷ b ∷ c ∷ d ∷ []) = cong₄ (solve! R) (solve! R) (solve! R) (solve! R)

  qrinv : (p : V) → qmul p (qconj p) ≡ sumSq R p ∷ 0r ∷ 0r ∷ 0r ∷ []
  qrinv (a ∷ b ∷ c ∷ d ∷ []) = cong₄ (solve! R) (solve! R) (solve! R) (solve! R)

  qlinv : (p : V) → qmul (qconj p) p ≡ sumSq R p ∷ 0r ∷ 0r ∷ 0r ∷ []
  qlinv (a ∷ b ∷ c ∷ d ∷ []) = cong₄ (solve! R) (solve! R) (solve! R) (solve! R)

  norm-one : sumSq R qone ≡ 1r
  norm-one = solve! R

  ------------------------------------------------------------------------
  -- **SU(2): the unit quaternions, a group on Sph R 3**

  private
    S3 = Sph R 3

    isSetV : isSet V
    isSetV = isOfHLevelVec 0 4 is-set

    isSetS3 : isSet S3
    isSetS3 = isSetΣ isSetV (λ _ → isProp→isSet (is-set _ _))

    ≡S3 : {p q : S3} → fst p ≡ fst q → p ≡ q
    ≡S3 = Σ≡Prop (λ _ → is-set _ _)

    _⊗_ : S3 → S3 → S3
    (p , np) ⊗ (q , nq) = qmul p q , norm-mul p q ∙ cong₂ _·_ np nq ∙ ·IdR 1r

    inv : S3 → S3
    inv (p , np) = qconj p , norm-conj p ∙ np

    e : S3
    e = qone , norm-one

  SU2 : Group ℓ-zero
  SU2 = makeGroup e _⊗_ inv isSetS3
    (λ p q s → ≡S3 (qassoc (fst p) (fst q) (fst s)))
    (λ p → ≡S3 (qrid (fst p)))
    (λ p → ≡S3 (qlid (fst p)))
    (λ p → ≡S3 (qrinv (fst p) ∙ cong (λ n → n ∷ 0r ∷ 0r ∷ 0r ∷ []) (snd p)))
    (λ p → ≡S3 (qlinv (fst p) ∙ cong (λ n → n ∷ 0r ∷ 0r ∷ 0r ∷ []) (snd p)))

  -- its underlying type is the 3-sphere
  SU2-carrier : fst SU2 ≡ Sph R 3
  SU2-carrier = refl
