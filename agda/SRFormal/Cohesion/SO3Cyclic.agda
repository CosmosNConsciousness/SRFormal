{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P3 Lem 3.1's cyclic clause at SO(3), where E = π₁SO(3) ≅ ℤ/2 (card 212).

  Card 189's E at SO(3) (under the cited closed-manifold shape hypothesis 𝒞, ʃSO(3) ≃ ℝP³) and
  card 177's H²(ΠBSO(3); E) ≅ Hom(E, E) with the obstruction class ↦ id_E give, through
  `CyclicClause`, H²(ΠBSO(3); E) ≅ ℤ/2 with the obstruction class ↦ the generator 1.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso ; makeIsGroupHom ; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Instances.IntMod using (Bool≅ℤGroup/2)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.HITs.EilenbergMacLane1 using (embase)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited using (ClosedManifoldShape)
open import SRFormal.EMCorollaries using (πAb)
open import SRFormal.EMMapsGeneral using (fundamental-class)
open import SRFormal.CyclicClause using (module Clause ; gen/ ; spanℤ/)

module SRFormal.Cohesion.SO3Cyclic
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.SO3Level J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
  using (BSO3 ; BSO3-conn ; ʃSO3-conn ; SO3-E≅ℤ/2)
open import SRFormal.Cohesion.EGeneral J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
  using (ʃBG∙ ; ʃBG-1conn ; E-H²≅Hom ; E-obstruction↦id)

module _ (𝒞 : ClosedManifoldShape Rring ʃ) where
  private
    E : AbGroup ℓ-zero
    E = πAb (ʃBG∙ BSO3 embase BSO3-conn) 0

    X = ʃBG∙ BSO3 embase BSO3-conn

    -- the same groups, written two ways (identity maps; avoids unfolding the group laws)
    id₁ : GroupIso (AbGroup→Group E) (πGr 1 X)
    id₁ = idIso , makeIsGroupHom (λ _ _ → refl)

    id₂ : GroupIso (ℤGroup/ 2) (AbGroup→Group (ℤAbGroup/ 2))
    id₂ = idIso , makeIsGroupHom (λ _ _ → refl)

    φ : GroupIso (AbGroup→Group E) (AbGroup→Group (ℤAbGroup/ 2))
    φ = compGroupIso id₁ (compGroupIso (SO3-E≅ℤ/2 𝒞) (compGroupIso Bool≅ℤGroup/2 id₂))

    i₀ : Iso (coHom 2 E (ʃ BSO3)) (AbGroupHom E E)
    i₀ = E-H²≅Hom BSO3 embase BSO3-conn (ʃSO3-conn 𝒞)

    c₀ : coHom 2 E (ʃ BSO3)
    c₀ = fundamental-class (ʃBG∙ BSO3 embase BSO3-conn) (ʃBG-1conn BSO3 embase BSO3-conn (ʃSO3-conn 𝒞))

    p₀ : Iso.fun i₀ c₀ ≡ idGroupHom
    p₀ = E-obstruction↦id BSO3 embase BSO3-conn (ʃSO3-conn 𝒞)

  -- **P3 Lem 3.1's cyclic clause at SO(3), E ≅ ℤ/2**: H²(ΠBSO(3); E) ≅ Hom(E, E) ≅ ℤ/2, and the
  -- obstruction class c₀ (the fundamental class) goes to the generator. (i₀, c₀, p₀ are named
  -- with their types so that the final application compares names only.)
  SO3-cyclic : Σ[ i ∈ Iso (coHom 2 E (ʃ BSO3)) (fst (ℤAbGroup/ 2)) ] Iso.fun i c₀ ≡ gen/ 0
  SO3-cyclic = Clause.clause E (ℤAbGroup/ 2) (gen/ 0) (spanℤ/ 0) φ i₀ c₀ p₀
