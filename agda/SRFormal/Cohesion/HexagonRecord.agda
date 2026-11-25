{-# OPTIONS --cubical --safe --guardedness #-}
{-
  An Agda mirror of Stage 6's `Hexagon` (Lean card 54, SRFormal/Classes/Basic.lean), the
  hypotheses on class groups that P1 §3.3 uses (Stage 15, c5.2; card 116).

  Lean:  structure Hexagon (Be Bc F P L D) [AddCommGroup …] where
           θ : Be →+ F;  A : Be →+ Bc;  q : F →+ P;  ch : Bc →+ P;  j : L →+ Be;  d : D →+ F
           exact_left  : ∀ O, (θ O = 0 ∧ A O = 0) ↔ O ∈ j.range
           square      : ∀ O, q (θ O) = ch (A O)
           exact_right : ∀ f b, q f = ch b → ∃ O, θ O = f ∧ A O = b
           ker_q       : ∀ f, q f = 0 ↔ f ∈ d.range
  Here: the same fields, with ∃ the propositional truncation and ↔ a pair of maps. This is a
  cross-system correspondence: an instance below is an Agda proof of the Agda statement, not a
  formal discharge of the Lean hypotheses.
-}
module SRFormal.Cohesion.HexagonRecord where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

record Stage6Hexagon : Type₁ where
  field
    Be Bc F P L D : AbGroup ℓ-zero
    θ  : AbGroupHom Be F
    A  : AbGroupHom Be Bc
    q  : AbGroupHom F P
    ch : AbGroupHom Bc P
    j  : AbGroupHom L Be
    d  : AbGroupHom D F
    exact-left→ : (O : fst Be) → isInKer θ O → isInKer A O → isInIm j O
    exact-left← : (O : fst Be) → isInIm j O → isInKer θ O × isInKer A O
    square      : (O : fst Be) → fst q (fst θ O) ≡ fst ch (fst A O)
    exact-right : (f : fst F) (b : fst Bc) → fst q f ≡ fst ch b
                → ∥ Σ[ O ∈ fst Be ] (fst θ O ≡ f) × (fst A O ≡ b) ∥₁
    ker-q→      : (f : fst F) → isInKer q f → isInIm d f
    ker-q←      : (f : fst F) → isInIm d f → isInKer q f
