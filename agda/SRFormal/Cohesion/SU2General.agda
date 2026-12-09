{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P3 Lem 3.1 and Thm 4.6 at the SU(2) level, k = 3, E = ℤ: the non-vacuity instance of the
  degree-general results (round of 9 December; cards 202, 203). Cited-dependent: given the
  closed-manifold shape hypothesis 𝒞 (card 167), as card 175.

  • `SU2-H⁴≅Hom`: H⁴(ʃBSU(2); A) ≅ Hom(ℤ, A) through the halting form τ_{≤4}ʃBSU(2) ≃∙ K(ℤ,4)
    (card 175's `SU2-halting`), and **`SU2-fundamental↦id`**: the fundamental class
    ʃBSU(2) → K(ℤ,4) goes to id_ℤ ∈ Hom(ℤ, ℤ): the class id_E of P1 §2.4.4 at k + 1 = 4.
  • Thm 4.6 at G = ʃSU(2) ≃ ΩʃBSU(2) (2-connected, π₃ ≅ ℤ): the Postnikov map ʃSU(2) → K(ℤ,3),
    the charge read through it is a bijection π₃(ʃSU(2)) ≃ ℤ (`SU2-χ≃`), and
    **`SU2-ηO-is-charge`**: [η]_O of a charge g : S³ →∙ ʃSU(2) — the class of
    S⁴ = ΣS³ → ΣK(ℤ,3) → K(ℤ,4) — is that charge, under H⁴(S⁴;ℤ) ≅ ℤ.
  Not here: the cell at K(ℤ,4) (no S-null K(ℤ,4) is constructed; P3 Rem 4.7 has the cell at
  k ≥ 2 relational), so the π₀ hofib part of Lem 3.1 is instantiated at U(1) only (card 124).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup using (AbGroup ; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Data.Int using (ℤ)
open import Cubical.HITs.EilenbergMacLane1 using (embase)
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited using (ClosedManifoldShape)
open import SRFormal.EMMapsAll using (module Delooped)
import SRFormal.ChargeGeneral as CG using (module Postnikov)
import SRFormal.ChargeGeneralHom as PH using (module PostnikovHom)

module SRFormal.Cohesion.SU2General
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.SU2Level J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
  using (BSU2 ; X∙ ; X∙-conn ; SU2-halting ; π₃≅ℤ)

module _ (𝒞 : ClosedManifoldShape Rring ʃ) where

  ----------------------------------------------------------------------
  -- Lem 3.1 / P1 §2.4.4 at k + 1 = 4: H⁴(ʃBSU(2); A) ≅ Hom(ℤ, A), the fundamental class is id_ℤ

  -- (instances by module application: checking them against written types did not finish)
  open Delooped (X∙ 𝒞) 2 ℤAbGroup (SU2-halting 𝒞) public
    using () renaming (Hⁿτ≅Hom to SU2-H⁴≅Hom ; fundamentalτ to SU2-fundamental
                     ; fundamentalτ↦id to SU2-fundamental↦id)
  -- SU2-H⁴≅Hom         : (A : AbGroup ℓ-zero) → Iso (coHom 4 A (ʃ BSU2)) (AbGroupHom ℤAbGroup A)
  -- SU2-fundamental    : X∙ 𝒞 →∙ EM∙ ℤAbGroup 4
  -- SU2-fundamental↦id : Iso.fun (pointedτ≅ … ℤAbGroup) SU2-fundamental ≡ idGroupHom   (id_ℤ)

  ----------------------------------------------------------------------
  -- Thm 4.6 at G = ʃSU(2) ≃ ΩʃBSU(2), k = 3

  private
    G∙ : Pointed ℓ-zero
    G∙ = Ω (X∙ 𝒞)

    G-conn : isConnected 4 (typ G∙)
    G-conn = isConnectedPath 4 (X∙-conn 𝒞) (pt (X∙ 𝒞)) (pt (X∙ 𝒞))

  open CG.Postnikov ℤAbGroup 2 G∙ G-conn (π₃≅ℤ 𝒞) public
    using () renaming (pmap to SU2-pmap ; χ≃ to SU2-χ≃ ; ηO to SU2-ηO ; ηO-is-charge to SU2-ηO-is-charge)
  -- SU2-pmap         : ʃSU(2) →∙ K(ℤ,3), the Postnikov map
  -- SU2-χ≃           : π' 3 ʃSU(2) ≃ ℤ, the charge read through it
  -- SU2-ηO-is-charge : (g : S₊∙ 3 →∙ ʃSU(2)) → Hⁿ[Sⁿ,G]≅G ([η]_O g) ≡ SU2-χ≃ ∣ g ∣₂

  -- Thm 4.6's group isomorphisms at k = 3 (card 207)
  open PH.PostnikovHom ℤAbGroup 2 G∙ G-conn (π₃≅ℤ 𝒞) public
    using () renaming (χ-hom to SU2-χ-hom ; χ-GroupIso to SU2-χ-GroupIso ; Φ-general to SU2-Φ-general)
  -- SU2-χ-hom       : SU2-χ (a · b) ≡ SU2-χ a + SU2-χ b
  -- SU2-χ-GroupIso  : GroupIso (π'Gr 2 ʃSU(2)) ℤ
  -- SU2-Φ-general   : GroupIso (π'Gr 2 ʃSU(2)) (πGr 3 (EM∙ ℤAbGroup 4))
