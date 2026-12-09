{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The SU(2) level (Step 10a (a); card 175): SU(2) as an explicit crisp structure group, and its
  intrinsic cell.

  P1 Principle boundary-realization: "A non-compact G that is simply connected generates no intrinsic
  obstruction: … the cell η_cov is an equivalence precisely when π₁(G)=0"; P1 Rem classifying-objects-
  status: "A classifier may also enter silently, its cells equivalences on the data reached"; P1 Rem
  sm-app (SU(2) in the electroweak sector).

  • `BSU2 = EM₁ (SU2 R)`: the classifying type of the unit quaternions over the line (Quaternions).
  • **`SU2-silent`**: its intrinsic cell is invertible, from card 166's `S³-silent` and the cited
    Layer 2 hypothesis (the shape of the 3-sphere is S³; card 167). Cited-dependent.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited using (ClosedManifoldShape ; Sph)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.Quaternions using (SU2)
open import SRFormal.Cohesion.TowerMechanisms using (ηInvertible ; π*)

module SRFormal.Cohesion.SU2Level
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.GeneralG J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (cω ; S³-silent)

-- **SU(2) as a crisp structure group, and its classifier**
BSU2 : Type
BSU2 = EM₁ (SU2 Rring)

BSU2-conn : Conn BSU2
BSU2-conn = isConnected→Conn 0 (isConnectedEM₁ (SU2 Rring))

-- its loops are the unit quaternions, the 3-sphere
ΩBSU2≃S³ : (embase ≡ embase) ≃ Sph Rring 3
ΩBSU2≃S³ = isoToEquiv (ΩEM₁Iso (SU2 Rring))

-- **the intrinsic cell of SU(2) is invertible (SU(2) enters silently)**, given the cited shape
SU2-silent : (𝒞 : ClosedManifoldShape Rring ʃ)
  → (Y : Type) → ηInvertible (cω BSU2 embase BSU2-conn) (π* (cω BSU2 embase BSU2-conn) Y)
SU2-silent 𝒞 = S³-silent 𝒞 BSU2 embase BSU2-conn ΩBSU2≃S³

------------------------------------------------------------------------
-- The bottom Postnikov layer at the SU(2) level: τ_{≤4} ʃBSU(2) ≃∙ K(ℤ, 4) (given the cited shape)

module _ (𝒞 : ClosedManifoldShape Rring ʃ) where
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso)
  open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
  open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
  open import Cubical.HITs.Nullification using (∣_∣)
  open import Cubical.HITs.Sn using (S₊ ; S₊∙)
  open import Cubical.HITs.Sn.Properties using (sphereConnected)
  open import Cubical.HITs.Truncation using (hLevelTrunc∙)
  open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPoint2 ; isConnectedRetractFromIso)
  open import Cubical.Homotopy.Group.Base using (πGr ; π'Gr ; GrIso-πΩ-π ; π'Gr≅πGr ; πIso)
  open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅ℤ)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Algebra.Group.Morphisms using (GroupIso)
  open import Cubical.Algebra.AbGroup using (AbGroup→Group)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso ; invGroupIso)
  open import SRFormal.EMCorollaries using (halting)
  open import SRFormal.Cohesion.GeneralG J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃG≃H ; ʃG≃ΩʃBG ; ʃ-Conn)
  open ClosedManifoldShape 𝒞

  X∙ : Pointed ℓ-zero
  X∙ = ʃ BSU2 , ∣ embase ∣

  private
    -- ΩʃBSU(2) ≃ ʃSU(2) ≃ S³
    eΩ : typ (Ω X∙) ≃ S₊ 3
    eΩ = compEquiv (invEquiv (ʃG≃ΩʃBG BSU2 embase BSU2-conn))
           (compEquiv (ʃG≃H 𝒞 BSU2 embase BSU2-conn (Sph Rring 3) (sphere 3) ΩBSU2≃S³)
                      (pathToEquiv (sphere-type 3)))

    -- as a pointed equivalence onto (S³, north): loop spaces are homogeneous
    eΩ∙ : Ω X∙ ≃∙ S₊∙ 3
    eΩ∙ = subst (λ A → A ≃∙ S₊∙ 3) (sym (isHomogeneousPath _ refl (invEq eΩ (pt (S₊∙ 3)))))
            (eΩ , secEq eΩ _)

    -- ʃBSU(2) is 3-connected (4-connected in Cubical's indexing)
    conn : isConnected 5 (ʃ BSU2)
    conn = isConnectedPoint2 4 ∣ embase ∣ λ y →
      PT.rec isPropIsContr
        (λ p → isConnectedRetractFromIso 4
          (compIso (iso snd (λ q → tt , q) (λ _ → refl) (λ _ → refl))
                   (compIso (equivToIso (compEquiv (compPathrEquiv (sym p)) eΩ)) idIso))
          (sphereConnected 3))
        (ʃ-Conn BSU2-conn ∣ embase ∣ y)
      where
      open import Cubical.Data.Unit using (tt)
      open import Cubical.Foundations.Path using (compPathrEquiv)

    -- π₄ ʃBSU(2) ≅ π₃ S³ ≅ ℤ, in three steps
    i₁ : GroupIso (πGr 3 X∙) (πGr 2 (Ω X∙))
    i₁ = invGroupIso (GrIso-πΩ-π {A = X∙} 2)

    i₂ : GroupIso (πGr 2 (Ω X∙)) (πGr 2 (S₊∙ 3))
    i₂ = GroupEquiv→GroupIso (πIso {A = Ω X∙} {B = S₊∙ 3} eΩ∙ 2)

    i₃ : GroupIso (πGr 2 (S₊∙ 3)) ℤGroup
    i₃ = πₙSⁿ≅ℤ 2

  -- π₄ ʃBSU(2) ≅ π₃ S³ ≅ ℤ (exported, so that the ledger reads its type)
  π₄≅ℤ : GroupIso (πGr 3 X∙) ℤGroup
  π₄≅ℤ = compGroupIso i₁ (compGroupIso i₂ i₃)

  -- ʃBSU(2) is 3-connected (exported for the degree-general instances, card 202)
  X∙-conn : isConnected 5 (ʃ BSU2)
  X∙-conn = conn

  -- **P3 Thm 4.6 (EM part) and Cor 4.8 at the SU(2) level**: the delooping halts at K(ℤ, 4),
  -- τ_{≤4} ʃBSU(2) ≃∙ K(π₃ SU(2), 4) = K(ℤ, 4)
  SU2-halting : EM∙ ℤAbGroup 4 ≃∙ hLevelTrunc∙ 6 X∙
  SU2-halting = halting ℤAbGroup 3 X∙ conn π₄≅ℤ

  ------------------------------------------------------------------------
  -- **P3 Thm 4.6 at the SU(2) level (k = 3, E = ℤ)**: the charge [S³, ʃSU(2)] ≅ π₃ ≅ π₄(K(ℤ,4))

  open import Cubical.Homotopy.HSpace using (HSpace ; HSp)
  open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit)
  open import Cubical.Homotopy.Connected using (isConnectedPath)
  open import Cubical.HITs.SetTruncation as ST using (∥_∥₂)
  open import Cubical.Homotopy.Group.Base using (π)
  open import SRFormal.ChargeWitnessHSpace using (Φ-G ; Φ-G-hom)

  -- the loop space ΩʃBSU(2) ≃ ʃSU(2) is an H-space (path composition)
  ΩX-HSpace : HSpace (Ω X∙)
  ΩX-HSpace = HSp _∙_ (λ x → sym (lUnit x)) (λ x → sym (rUnit x)) refl

  ΩX-conn : (x : typ (Ω X∙)) → ∥ refl ≡ x ∥₁
  ΩX-conn x = isConnected→Conn 2 (isConnectedPath 4 conn ∣ embase ∣ ∣ embase ∣) refl x

  -- π₃(ʃSU(2)) ≅ π₃(S³) ≅ ℤ
  π₃≅ℤ : GroupIso (πGr 2 (Ω X∙)) ℤGroup
  π₃≅ℤ = compGroupIso i₂ i₃

  -- the charge, for the causal base ΠX ≃ S³: free homotopy classes S³ → ʃSU(2)
  Charge : Type
  Charge = ∥ (S₊ 3 → ʃ (Path BSU2 embase embase)) ∥₂

  private
    charge≅ : Iso Charge ∥ (S₊ 3 → typ (Ω X∙)) ∥₂
    charge≅ = ST.setTruncIso (equivToIso (equiv→ (idEquiv (S₊ 3)) (ʃG≃ΩʃBG BSU2 embase BSU2-conn)))

  -- **Φ : Charge ≅ π₄(K(ℤ,4))**, and from π₃ on a group isomorphism
  Φ-SU2 : Iso Charge (π 4 (EM∙ ℤAbGroup 4))
  Φ-SU2 = compIso charge≅ (Φ-G (Ω X∙) ΩX-HSpace ΩX-conn ℤAbGroup 2 π₃≅ℤ)

  Φ-SU2-hom : GroupIso (πGr 2 (Ω X∙)) (πGr 3 (EM∙ ℤAbGroup 4))
  Φ-SU2-hom = Φ-G-hom (Ω X∙) ΩX-HSpace ΩX-conn ℤAbGroup 2 π₃≅ℤ
