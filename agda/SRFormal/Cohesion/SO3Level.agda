{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The SO(3) level (Step 10a (a); card 176): SO(3) as an explicit crisp structure group, whose
  intrinsic cell is not invertible.

  P1 §2.3.1: "It is an equivalence precisely when c_ω is, that is, precisely when π₁(G)=0."
  P1 Rem classifying-objects-status: "a classifier that is not simply connected cannot enter with
  its intrinsic cell silent."

  • `BSO3 = EM₁ (SO3 R)`: the classifying type of the unit quaternions modulo ±1 (SO3.agda); its
    loops are the manifold RPSph3 = S³/±1.
  • With the cited shape hypothesis (Layer 2, instance SO(3) ≅ ℝP³; Cited.agda, card 176):
    ʃSO(3) ≃ RP 3, which is connected with π₁ ≠ 0 (RP3.agda). So **`SO3-not-silent`**: the
    intrinsic cell of SO(3) is not invertible. Together with `SU2-silent` (card 175), the double
    cover SU(2) → SO(3) shows both directions of "precisely when π₁(G) = 0" at real groups.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.CommRing
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation using (∥_∥₂)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited using (ClosedManifoldShape ; RPSph3)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.SO3 using (SO3)
open import SRFormal.RP3 using (RP3-conn ; RP3-π₁-nontrivial)
open import SRFormal.Cohesion.TowerMechanisms using (ηInvertible ; π*)

module SRFormal.Cohesion.SO3Level
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.GeneralG J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
  using (cω ; ʃG≃H ; manifold-cell≃π₁ ; Conn-equiv)

-- **SO(3) as a crisp structure group, and its classifier**
BSO3 : Type
BSO3 = EM₁ (SO3 Rring)

BSO3-conn : Conn BSO3
BSO3-conn = isConnected→Conn 0 (isConnectedEM₁ (SO3 Rring))

-- its loops are the manifold S³/±1
ΩBSO3≃RP : (embase ≡ embase) ≃ RPSph3 Rring
ΩBSO3≃RP = isoToEquiv (ΩEM₁Iso (SO3 Rring))

module _ (𝒞 : ClosedManifoldShape Rring ʃ) where
  open ClosedManifoldShape 𝒞

  private
    H : Type
    H = homotopyType (RPSph3 Rring) so3

    H-conn : Conn H
    H-conn = subst Conn (sym so3-type) RP3-conn

    H-π₁ : (x : H) → ¬ isContr ∥ x ≡ x ∥₂
    H-π₁ = subst (λ T → (x : T) → ¬ isContr ∥ x ≡ x ∥₂) (sym so3-type) RP3-π₁-nontrivial

  -- ʃSO(3) ≃ ℝP³ is connected
  ʃSO3-conn : Conn (ʃ (Path BSO3 embase embase))
  ʃSO3-conn = Conn-equiv (ʃG≃H 𝒞 BSO3 embase BSO3-conn (RPSph3 Rring) so3 ΩBSO3≃RP) H-conn

  -- **the intrinsic cell of SO(3) is not invertible (SO(3) cannot enter silently)**
  SO3-not-silent : ¬ ((Y : Type) → ηInvertible (cω BSO3 embase BSO3-conn) (π* (cω BSO3 embase BSO3-conn) Y))
  SO3-not-silent silent = H-π₁ _
    (equivFun (manifold-cell≃π₁ 𝒞 BSO3 embase BSO3-conn (RPSph3 Rring) so3 ΩBSO3≃RP ʃSO3-conn) silent)

  -- **E at SO(3)**: ΠBSO(3) is 1-connected, and H²(ΠBSO(3); π₂) ≅ Hom(π₂, π₂) with the obstruction
  -- class going to the identity (card 177, EGeneral); π₂ΠBSO(3) ≅ π₁ʃSO(3) = π₁ℝP³ ≠ 0
  module _ where
    open import Cubical.Algebra.AbGroup using (AbGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
    open import SRFormal.EMCorollaries using (πAb)
    open import SRFormal.Cohesion.EGeneral J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
      using (ʃBG∙ ; E-H²≅Hom ; ʃBG-1conn)

    SO3-E : Iso (coHom 2 (πAb (ʃBG∙ BSO3 embase BSO3-conn) 0) (ʃ BSO3))
                (AbGroupHom (πAb (ʃBG∙ BSO3 embase BSO3-conn) 0) (πAb (ʃBG∙ BSO3 embase BSO3-conn) 0))
    SO3-E = E-H²≅Hom BSO3 embase BSO3-conn ʃSO3-conn

  -- **π₁(ʃSO(3)) ≅ ℤ/2** (Step 2 of 3 December; card 189): ʃSO(3) ≃ ℝP³ (cited) and π₁ℝP³ ≅ ℤ/2
  module _ where
    open import Cubical.Foundations.Pointed using (Pointed)
    open import Cubical.Algebra.Group using (Group)
    open import Cubical.Algebra.Group.Morphisms using (GroupIso)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso ; GroupEquiv→GroupIso)
    open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
    open import Cubical.Homotopy.Group.Base using (πGr ; πIso)
    open import Cubical.HITs.Nullification using (∣_∣)
    open import Cubical.HITs.RPn using (RP)
    open import Cubical.Data.NatMinusOne using (ℕ→ℕ₋₁)
    open import SRFormal.RP3Pi1 using (π₁RP3≅ℤ/2-at)
    open import SRFormal.Cohesion.EGeneral J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
      using (ʃBG∙ ; π₂≅π₁)

    private
      e : ʃ (Path BSO3 embase embase) ≃ homotopyType (RPSph3 Rring) so3
      e = ʃG≃H 𝒞 BSO3 embase BSO3-conn (RPSph3 Rring) so3 ΩBSO3≃RP

      atType : (T : Type) → T ≡ RP (ℕ→ℕ₋₁ 3) → (t : T) → GroupIso (πGr 0 (T , t)) BoolGroup
      atType T p = subst (λ T' → (t : T') → GroupIso (πGr 0 (T' , t)) BoolGroup) (sym p) π₁RP3≅ℤ/2-at

    π₁ʃSO3≅ℤ/2 : GroupIso (πGr 0 (ʃ (Path BSO3 embase embase) , ∣ refl ∣)) BoolGroup
    π₁ʃSO3≅ℤ/2 = compGroupIso (GroupEquiv→GroupIso (πIso (e , refl) 0)) (atType _ so3-type _)

    -- **E at SO(3)**: the lowest homotopy group of the fibre, π₂ΠBSO(3) ≅ π₁ʃSO(3), is ℤ/2
    SO3-E≅ℤ/2 : GroupIso (πGr 1 (ʃBG∙ BSO3 embase BSO3-conn)) BoolGroup
    SO3-E≅ℤ/2 = compGroupIso (π₂≅π₁ BSO3 embase BSO3-conn) π₁ʃSO3≅ℤ/2
