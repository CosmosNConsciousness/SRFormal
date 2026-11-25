{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Consequences of the form classifiers (Stage 14, c1; card 109). [My] = Myers, arXiv:2106.15390v2.

  [My] Lemma 3.1.5: "The n-form classifiers Λⁿ are contractible." [My]'s proof: "This follows
  immediately from the assumption that they are real vector spaces. By Lemma 6.9 of [40], to
  show that Λⁿ is contractible it suffices to give for every ω : Λⁿ a path γ : R → Λⁿ from ω to
  0. We can of course define γ(t) :≡ tω which gives our desired contraction."

  Here "contractible" means ʃ-connected: ʃΛⁿ = ∗. ʃΛⁿ is R-null, so the map t ↦ ∣ t ⋆ ω ∣ from R
  is constant, and joins ∣ ω ∣ = ∣ 1 ⋆ ω ∣ to ∣ 0 ∣ = ∣ 0 ⋆ ω ∣.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.Algebra.Module.Properties using (module ModuleTheory)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.NullLemmas using (const-isEquiv)
open import SRFormal.Cohesion.Cited

module SRFormal.Cohesion.Forms
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open FormClassifiers Rring char0

private
  S : Unit → Type
  S = Line Rring

  R : Type
  R = fst Rring

ʃ : Type → Type
ʃ X = Null S X

-- a map from R into an R-null type is constant
null-const : {B : Type} → isNull S B → (f : R → B) (a b : R) → f a ≡ f b
null-const nB f a b = sym (funExt⁻ (secEq e f) a) ∙ funExt⁻ (secEq e f) b
  where
  e : _ ≃ (R → _)
  e = (λ b _ → b) , const-isEquiv S nB tt

-- **[My] Lemma 3.1.5**: the form classifiers are contractible, ʃΛⁿ = ∗
Λ-contractible : (n : ℕ) → isContr (ʃ (L D n))
Λ-contractible n = ∣ 0L D n ∣ , elim (λ _ → isNull≡ (isNull-Null S)) to-ω
  where
  open LeftModuleStr (snd (FormData.Λ D n)) using (_⋆_ ; ⋆IdL)
  open ModuleTheory (CommRing→Ring Rring) (FormData.Λ D n) using (⋆AnnihilL)
  open CommRingStr (snd Rring) using (0r ; 1r)
  to-ω : (ω : L D n) → ∣ 0L D n ∣ ≡ ∣ ω ∣
  to-ω ω = cong ∣_∣ (sym (⋆AnnihilL ω))
         ∙ null-const (isNull-Null S) (λ t → ∣ t ⋆ ω ∣) 0r 1r
         ∙ cong ∣_∣ (⋆IdL ω)
