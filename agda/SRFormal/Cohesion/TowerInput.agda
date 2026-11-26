{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Phase (d), item 1: Λ and the input as maps out of 𝔻 (Stage 16; card 122).

  P1 eq. (formal-disk): "𝚲(x) = 𝔻 := {ε ∈ R | ε² = 0}". §2.1: "It sends the pass word x^{⊗n} to
  𝔻ⁿ, its n infinitesimal steps, with the canonical comparison 𝔻^m × 𝔻^n ≃ 𝔻^{m+n}, so 𝚲 is strong
  monoidal." "Through the Yoneda embedding, 𝔻 is the functor of maps out of it, and a tower chooses
  at each step one such map 𝔻 → A, into a classifying object A of the base topos".

  Internally: Λ n = 𝔻ⁿ with Λ m × Λ n ≃ Λ (m + n); an input at a step is a map 𝔻 → A (a tangent
  vector of A); into R, by Kock–Lawvere, an input is a pair (value, derivative). Also:
  • ʃ𝔻 ≃ 1: 𝔻 is closed under scaling by R, so every point is R-path-connected to 0;
  • with ♭𝔻 ≃ 1 (card 104), every crisp infinitesimal is 0.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.PathSplit using (toIsEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ ; zero ; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms

module SRFormal.Cohesion.TowerInput (@♭ Rring : CommRing ℓ-zero) where

private
  R : Type
  R = fst Rring
  open CommRingStr (snd Rring)
  open RingTheory (CommRing→Ring Rring) using (0RightAnnihilates)

  S : Unit → Type
  S = Line Rring

------------------------------------------------------------------------
-- Λ n = 𝔻ⁿ, strong monoidal

Λ : ℕ → Type
Λ zero = Unit
Λ (suc n) = 𝔻 Rring × Λ n

Λ-monoidal : (m n : ℕ) → (Λ m × Λ n) ≃ Λ (m +ℕ n)
Λ-monoidal zero n = isoToEquiv (iso snd (λ a → tt , a) (λ _ → refl) (λ _ → refl))
Λ-monoidal (suc m) n = compEquiv Σ-assoc-≃ (Σ-cong-equiv-snd (λ _ → Λ-monoidal m n))

-- an input at a step: a map out of 𝔻 into the classifier in force
Input : Type → Type
Input A = 𝔻 Rring → A

------------------------------------------------------------------------
-- Into R, inputs are (value, derivative): Kock–Lawvere

KL-inputs : LineAxioms Rring → Input R ≃ (R × R)
KL-inputs ax = invEquiv (_ , LineAxioms.KL ax)

------------------------------------------------------------------------
-- ʃ𝔻 ≃ 1

0𝔻 : 𝔻 Rring
0𝔻 = 0r , 0RightAnnihilates 0r

private
  isSetR : isSet R
  isSetR = is-set

  scale : R → 𝔻 Rring → 𝔻 Rring
  scale t (d , p) = t · d , sq
    where
    sq : (t · d) · (t · d) ≡ 0r
    sq = sym (·Assoc t d (t · d)) ∙ cong (t ·_) (·Assoc d t d ∙ cong (_· d) (·Comm d t)
       ∙ sym (·Assoc t d d) ∙ cong (t ·_) p ∙ 0RightAnnihilates t) ∙ 0RightAnnihilates t

  scale-1 : (d : 𝔻 Rring) → scale 1r d ≡ d
  scale-1 (d , p) = Σ≡Prop (λ _ → isSetR _ _) (·IdL d)

  scale-0 : (d : 𝔻 Rring) → scale 0r d ≡ 0𝔻
  scale-0 (d , p) = Σ≡Prop (λ _ → isSetR _ _) (RingTheory.0LeftAnnihilates (CommRing→Ring Rring) d)

  -- a map from R into an R-null type is constant
  null-const : {N : Type} → isNull S N → (f : R → N) (a b : R) → f a ≡ f b
  null-const {N} nN f a b = sym (funExt⁻ s a) ∙ funExt⁻ s b
    where
    E : N ≃ (R → N)
    E = (λ x _ → x) , toIsEquiv _ (nN tt)
    s : (λ _ → invEq E f) ≡ f
    s = secEq E f

-- **ʃ𝔻 ≃ 1**: the infinitesimal step has trivial shape
ʃ𝔻-contr : isContr (Null S (𝔻 Rring))
ʃ𝔻-contr = ∣ 0𝔻 ∣ , elim (λ _ → isNull≡ (isNull-Null S))
  λ d → cong ∣_∣ (sym (scale-0 d)) ∙ null-const (isNull-Null S) (λ t → ∣ scale t d ∣) 0r 1r ∙ cong ∣_∣ (scale-1 d)

------------------------------------------------------------------------
-- With ♭𝔻 ≃ 1 (card 104): every crisp infinitesimal is 0

crisp-infinitesimal-is-0 : ♭𝔻≃1 Rring → (@♭ d : 𝔻 Rring) → d ≡ 0𝔻
crisp-infinitesimal-is-0 h d = cong ε (isContr→isProp h (con d) (con 0𝔻))
