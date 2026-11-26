{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) as groups, for the group structure of Be(X) (Stage 17 (c); card 130).

  P1 §3.3.5: "For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn …, J(X)=Hⁿ(X;ℝ)/Hⁿ(X;ℤ)." Card 118 proved this at n = 1,
  with the group structure that J(X) inherits as the image of H¹(X;♭ℝ) → H¹(X;♭U(1)). Card 116
  gives Being(X) its own group structure Be(X), from the delooping of BU(1)_conn (Ω³Y₄), and card
  118's HexagonLink shows J(X) is a subset of it. Here:
  • `Φ''` : H¹(X;♭ℝ) → Be(X), card 118's Φ followed by card 116's Being(X) ≃ Be(X), is a group
    homomorphism. The pointwise map K(♭ℝ,1) → ΩZ is pointed, and every pointed map out of K(A,1)
    into a 1-type is an H-map (`EMMaps.H-map`).
  • `ker-Φ''` : its kernel is the image of H¹(X; ℤ) (card 118's ker j = im H¹(X;ℤ), and Ψ injective).
  • `J-Be` : O ∈ J(X) exactly when Being≃Be O is in the image of Φ''.
  • `J≅quotient` : the image of Φ'' in Be(X) is isomorphic to H¹(X;♭ℝ)/ker Φ''.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.IsomorphismTheorems using (isoThm1 ; kerNormalSubgroup)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.QuotientGroup using (_/_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIso)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emsquash)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.FibreGroups using (Cl)
open import SRFormal.EMMaps using (H-map)
import SRFormal.Cohesion.HexagonLink

module SRFormal.Cohesion.JGroup
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  (@♭ res : FormClassifiers.FormResolution Rring char0 D)
  where

module HL = SRFormal.Cohesion.HexagonLink J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
open HL using (link ; link≡ ; link-pt)
module C = HL.C
module F = HL.F

open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭Ab)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn)
open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (Ω³Y₄ ; Ω³Y₄≃BU1conn)

private
  Z : Pointed ℓ-zero
  Z = C.CG.G∙

  eG : Ω³Y₄ ≃ (pt Z ≡ pt Z)
  eG = C.D3.eG

  gpdBU : isGroupoid BU1conn
  gpdBU = isOfHLevelΣ 3 emsquash (λ _ → isOfHLevelPath 3 emsquash _ _)

  gpdZ : isGroupoid (pt Z ≡ pt Z)
  gpdZ = isOfHLevelRespectEquiv 3 (compEquiv link eG) gpdBU

  -- j ∘ η is pointed: the base point goes to the trivial connection b₀
  jη₀ : F.j (F.η embase) ≡ F.b₀
  jη₀ = F.key embase ∙ cong ε (retEq F.♭fstU (con F.b₀))

  -- the pointwise map K(♭ℝ, 1) → ΩZ
  ρ₀ : F.K♭R → Ω³Y₄
  ρ₀ z = equivFun link (F.j (F.η z))

  eρ∙ : (F.K♭R , embase) →∙ ((pt Z ≡ pt Z) , refl)
  eρ∙ = (λ z → equivFun eG (ρ₀ z)) , cong (equivFun eG) (cong (equivFun link) jη₀ ∙ link-pt)

module _ (X : Type) where

  private
    GR : Group ℓ-zero
    GR = AbGroup→Group (F.H¹♭R X)

    Be : Group ℓ-zero
    Be = Cl X 0 Z

    -- Being(X) ≃ Be(X), through the link
    E : F.Being X ≃ fst Be
    E = compEquiv (isoToEquiv (setTruncIso (equivToIso (equivΠCod (λ _ → link))))) (C.βG.β X)

  -- **Φ'' : H¹(X; ♭ℝ) → Be(X) is a group homomorphism**
  Φ'' : GroupHom GR Be
  fst Φ'' a = equivFun E (F.Φ X a)
  snd Φ'' = makeIsGroupHom (ST.elim2 (λ _ _ → isProp→isSet (squash₂ _ _))
    λ a b → cong ∣_∣₂ (cong funExt (funExt λ x → H-map (♭Ab F.Rab) {w = pt Z} gpdZ eρ∙ (a x) (b x))))

  -- **its kernel is the image of H¹(X; ℤ)**
  ker-Φ'' : (a : fst GR) → (fst Φ'' a ≡ GroupStr.1g (snd Be)) ≃ ∥ Σ[ c ∈ F.H¹ℤ X ] F.gℤ X c ≡ a ∥₁
  ker-Φ'' a = propBiimpl→Equiv (GroupStr.is-set (snd Be) _ _) PT.squash₁ to from
    where
    0R = GroupStr.1g (snd GR)
    fH = F.fHom X
    to : fst Φ'' a ≡ GroupStr.1g (snd Be) → ∥ Σ[ c ∈ F.H¹ℤ X ] F.gℤ X c ≡ a ∥₁
    to p = F.ker⊂im X a (fHa ∙ IsGroupHom.pres1 (snd fH))
      where
      Φeq : F.Φ X a ≡ F.Φ X 0R
      Φeq = invEq (congEquiv E) (p ∙ sym (IsGroupHom.pres1 (snd Φ'')))
      fHa : fst fH a ≡ fst fH 0R
      fHa = F.Ψ₂-inj X _ _ (sym (F.Φ≡Ψf X a) ∙ Φeq ∙ F.Φ≡Ψf X 0R)
    from : ∥ Σ[ c ∈ F.H¹ℤ X ] F.gℤ X c ≡ a ∥₁ → fst Φ'' a ≡ GroupStr.1g (snd Be)
    from = PT.rec (GroupStr.is-set (snd Be) _ _) λ (c , q) →
      cong (equivFun E)
        (F.Φ≡Ψf X a ∙ cong (F.Ψ₂ X) (cong (fst fH) (sym q) ∙ F.im⊂ker X c ∙ sym (IsGroupHom.pres1 (snd fH)))
          ∙ sym (F.Φ≡Ψf X 0R))
      ∙ IsGroupHom.pres1 (snd Φ'')

  -- card 116's bijection Being(X) ≃ Be(X) is E
  Be≡E : (O : F.Being X) → equivFun (C.Being≃Be X) O ≡ equivFun E O
  Be≡E O = cong (λ e → equivFun (C.βG.β X) (equivFun (isoToEquiv (setTruncIso (equivToIso (equivΠCod (λ _ → e))))) O))
    (sym link≡)

  -- **J(X) is the image of Φ'' in Be(X)**
  J-Be : (O : F.Being X) → F.inJ X O ≃ isInIm Φ'' (equivFun (C.Being≃Be X) O)
  J-Be O = propBiimpl→Equiv PT.squash₁ PT.squash₁
    (λ h → PT.map (λ (a , p) → a , cong (equivFun E) p ∙ sym (Be≡E O)) (F.J→Φ X O h))
    (PT.rec PT.squash₁ λ (a , p) →
      subst (F.inJ X) (invEq (congEquiv E) (p ∙ Be≡E O)) (F.Φ→J X a))

  -- **J(X) ≅ H¹(X; ♭ℝ)/ker Φ'', as groups with Be(X)'s structure** (ker Φ'' = im H¹(X; ℤ))
  J≅quotient : GroupIso (imGroup {G = GR} {H = Be} Φ'') (GR / kerNormalSubgroup {G = GR} {H = Be} Φ'')
  J≅quotient = isoThm1 {G = GR} {H = Be} Φ''
