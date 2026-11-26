{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 Lem "Failure modes of the compactness condition", part (iii) (Stage 19; card 135).

  P1 (lem:compactness-failure (iii)): "(Vector factor.) If G ≅ K × ℝᵐ with K compact and m > 0,
  the factor ℝᵐ is contractible. It contributes nothing to E = π_k(G), so the delooping algorithm
  … finds no obstruction along it, while the corresponding directions of ℋ¹⊗𝔤 admit no large
  gauge quotient …, so the flat output along those directions is an unbounded continuum and the
  charge vanishes." And: "along the vector directions the level returns no discrete class in
  hofib(Γη_X) and no charge".

  Synthetically ℝᵐ is Rᵐ = (Fin m → R), and "contractible" is ʃRᵐ ≃ 1:
  • `ʃRᵐ-contr`: ʃRᵐ is contractible (every vector is joined to 0 by the R-path t ↦ t·v);
  • `proj-cell-invertible`: the cell along the vector directions, restriction along
    X × Rᵐ → X, is invertible at every discrete (R-null) family, so it carries no class
    (`no-class`: every fibre of the cell is contractible);
  • `no-charge`: the charge group of the vector factor, π₀(X → ʃRᵐ), is trivial for every X.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.PathSplit using (toIsEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData using (Fin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.HITs.Nullification
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms

module SRFormal.Cohesion.VectorFactor (@♭ Rring : CommRing ℓ-zero) where

private
  R : Type
  R = fst Rring
  open CommRingStr (snd Rring)
  open RingTheory (CommRing→Ring Rring) using (0LeftAnnihilates)

  S : Unit → Type
  S = Line Rring

  -- a map from R into an R-null type is constant
  null-const : {N : Type} → isNull S N → (f : R → N) (a b : R) → f a ≡ f b
  null-const {N} nN f a b = sym (funExt⁻ sq a) ∙ funExt⁻ sq b
    where
    E : N ≃ (R → N)
    E = (λ x _ → x) , toIsEquiv _ (nN tt)
    sq : (λ _ → invEq E f) ≡ f
    sq = secEq E f

module _ (m : ℕ) where

  Rᵐ : Type
  Rᵐ = Fin m → R

  0ᵐ : Rᵐ
  0ᵐ _ = 0r

  private
    scale : R → Rᵐ → Rᵐ
    scale t v i = t · v i

  -- **ʃRᵐ ≃ 1**
  ʃRᵐ-contr : isContr (Null S Rᵐ)
  ʃRᵐ-contr = ∣ 0ᵐ ∣ , elim (λ _ → isNull≡ (isNull-Null S)) λ v →
      cong ∣_∣ (funExt λ i → sym (0LeftAnnihilates (v i)))
    ∙ null-const (isNull-Null S) (λ t → ∣ scale t v ∣) 0r 1r
    ∙ cong ∣_∣ (funExt λ i → ·IdL (v i))

  -- maps from Rᵐ into a discrete (R-null) type are constant
  vec-const : {N : Type} → isNull S N → (h : Rᵐ → N) (v : Rᵐ) → h v ≡ h 0ᵐ
  vec-const nN h v = cong (rec nN h) (isContr→isProp ʃRᵐ-contr ∣ v ∣ ∣ 0ᵐ ∣)

  module _ {X N : Type} (nN : isNull S N) where

    -- the cell along the vector directions: restriction of sections along X × Rᵐ → X
    proj-cell : (X → N) → (X × Rᵐ → N)
    proj-cell f z = f (fst z)

    -- **it is invertible at every discrete family**
    proj-cell-invertible : isEquiv proj-cell
    proj-cell-invertible = isoToIsEquiv (iso proj-cell (λ g x → g (x , 0ᵐ))
      (λ g → funExt λ z → sym (vec-const nN (λ v → g (fst z , v)) (snd z)))
      (λ f → refl))

    -- **so it carries no class: every fibre is contractible**
    no-class : (g : X × Rᵐ → N) → isContr (fiber proj-cell g)
    no-class = equiv-proof proj-cell-invertible

  -- **no charge: π₀(X → ʃRᵐ) is trivial for every X**
  no-charge : (X : Type) → isContr ∥ (X → Null S Rᵐ) ∥₂
  no-charge X = ∣ (λ _ → fst ʃRᵐ-contr) ∣₂ ,
    ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ∣_∣₂ (funExt λ x → snd ʃRᵐ-contr (f x)))
