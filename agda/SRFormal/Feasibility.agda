{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Feasibility check for Stage 8.

  This file only imports Cubical.HITs.S1 and restates the library's ΩS¹ ≃ ℤ. It proves nothing
  new. It checks with --cubical --safe --guardedness, so no postulate and no unsafe pragma is
  used here or in anything it imports.
-}
module SRFormal.Feasibility where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ)
open import Cubical.HITs.S1

-- The loop space of the circle is the integers (cubical library, Cubical.HITs.S1.Base).
ΩS¹≃ℤ : ΩS¹ ≃ ℤ
ΩS¹≃ℤ = isoToEquiv ΩS¹Isoℤ

-- The forward map is the library's winding number, and its inverse is n ↦ loopⁿ (intLoop).
ΩS¹≃ℤ-fwd : (p : ΩS¹) → equivFun ΩS¹≃ℤ p ≡ winding p
ΩS¹≃ℤ-fwd p = refl

ΩS¹≃ℤ-inv : (n : ℤ) → invEq ΩS¹≃ℤ n ≡ intLoop n
ΩS¹≃ℤ-inv n = refl
