{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  E ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) for every crisp G with connected shape (Step 10a (a); card 177).

  P1 §2.4.4: "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is
  the universal obstruction to lifting a G-bundle along ρ".

  For a crisp pointed connected BG (G = ΩBG, card 166) whose shape ʃG is connected:
  • `ʃBG-1conn`: ΠBG = ʃBG is 1-connected (ʃBG is connected and ΩʃBG ≃ ʃG is connected).
  • `π₂≅π₁`: π₂(ΠBG) ≅ π₁(ΠG) as groups (ΩʃBG ≃∙ ʃG, [My] Lemma 2.4.1).
  • **`E-H²≅Hom`**: H²(ΠBG; π₂ΠBG) ≅ Hom(π₂ΠBG, π₂ΠBG), the second isomorphism of P1's chain with
    π₁G written as π₂ΠBG (they are identified by `π₂≅π₁`).
  • **`E-obstruction↦id`**: the class of ΠBG → τ_{≤2}ΠBG ≃ K(π₂ΠBG, 2) goes to the identity.
  This is EMMapsGeneral (card 177) at X = ΠBG. It needs no cited hypothesis; with the cited shape
  hypothesis, SU(2) and SO(3) have connected shape (cards 175, 176), U(1) too (card 108).
  Not here: the first isomorphism E = π₀ hofib(Γη) ≅ H²(ΠBG; π₁G) beyond U(1) (card 124, U(1) only).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.Truncation as Trunc using (∣_∣ₕ ; isOfHLevelTrunc)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPoint2 ; isConnectedRetractFromIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr ; GrIso-πΩ-π ; πIso)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)
open import SRFormal.EMCorollaries using (πAb)
open import SRFormal.EMMapsGeneral using (H²≅Hom ; fundamental-class ; fundamental-class↦id)

module SRFormal.Cohesion.EGeneral
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.Deloop J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (Ωʃ ; Ωʃ-σ)
open import SRFormal.Cohesion.GeneralG J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ-Conn)

module _ (@♭ BG : Type) (@♭ b₀ : BG) (@♭ conn : Conn BG) where

  ʃBG∙ : Pointed ℓ-zero
  ʃBG∙ = ʃ BG , ∣ b₀ ∣

  ʃG∙ : Pointed ℓ-zero
  ʃG∙ = ʃ (b₀ ≡ b₀) , ∣ refl ∣

  -- ΩʃBG ≃∙ ʃG
  ʃG≃∙ΩʃBG : ʃG∙ ≃∙ Ω ʃBG∙
  ʃG≃∙ΩʃBG = Ωʃ b₀ conn , Ωʃ-σ b₀ conn refl

  -- **π₂(ΠBG) ≅ π₁(ΠG)**
  π₂≅π₁ : GroupIso (πGr 1 ʃBG∙) (πGr 0 ʃG∙)
  π₂≅π₁ = compGroupIso (invGroupIso (GrIso-πΩ-π 0)) (GroupEquiv→GroupIso (πIso (invEquiv∙ ʃG≃∙ΩʃBG) 0))

  module _ (connʃG : Conn (ʃ (b₀ ≡ b₀))) where
    private
      ʃG-conn2 : isConnected 2 (ʃ (b₀ ≡ b₀))
      ʃG-conn2 = ∣ ∣ refl ∣ ∣ₕ , Trunc.elim (λ _ → isOfHLevelPath 2 (isOfHLevelTrunc 2) _ _)
        (λ y → PT.rec (isOfHLevelTrunc 2 _ _) (cong ∣_∣ₕ) (connʃG ∣ refl ∣ y))

    -- **ΠBG is 1-connected**
    ʃBG-1conn : isConnected 3 (ʃ BG)
    ʃBG-1conn = isConnectedPoint2 2 ∣ b₀ ∣ λ y →
      PT.rec isPropIsContr
        (λ p → isConnectedRetractFromIso 2
          (compIso (iso snd (λ q → tt , q) (λ _ → refl) (λ _ → refl))
                   (equivToIso (compEquiv (compPathrEquiv (sym p)) (invEquiv (Ωʃ b₀ conn)))))
          ʃG-conn2)
        (ʃ-Conn conn ∣ b₀ ∣ y)

    -- **H²(ΠBG; π₂ΠBG) ≅ Hom(π₂ΠBG, π₂ΠBG)**
    -- (π₂ΠBG is written πAb ʃBG∙ 0, literally as in EMMapsGeneral, so the next lemma is a plain instance)
    E-H²≅Hom : Iso (coHom 2 (πAb ʃBG∙ 0) (ʃ BG)) (AbGroupHom (πAb ʃBG∙ 0) (πAb ʃBG∙ 0))
    E-H²≅Hom = H²≅Hom ʃBG∙ ʃBG-1conn (πAb ʃBG∙ 0)

    -- **the universal obstruction class goes to the identity**
    E-obstruction↦id : Iso.fun E-H²≅Hom (fundamental-class ʃBG∙ ʃBG-1conn) ≡ idGroupHom
    E-obstruction↦id = fundamental-class↦id ʃBG∙ ʃBG-1conn
