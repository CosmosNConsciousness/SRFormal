{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The modal fracture hexagon at U(1), and the absence of a section of q (Stage 14, c3–c4; card 112).
  [My] = Myers, arXiv:2106.15390v2.

  The hexagon of card 110 for BG = BU(1) = EM₁ U(1), with G = ΩBU(1) ≅ U(1) the quotient group of
  card 107. Its corners:
  • ʃG ≃ ʃU(1) ≃ S¹ (card 106);
  • g = fib(♭BU(1) → BU(1)), the infinitesimal remainder, is a set: (−)♭ : ♭U(1) → U(1) is
    injective (the resolution (3.1.1) is exact at ♭U(1), card 109);
  • Ω(ʃg) ≃ ♭G∞, from the top sequence (card 110);
  • ♭G∞ has two distinct crisp points, since ʃG ≃ S¹ has a loop that is not refl.

  P1 §3.1.2: the projection q : ♭_dR Ê_ω → Π♭_dR Ê_ω "is not canonically split, and it admits no
  splitting as a morphism of objects". Here q is the shape unit σg : g → ʃg, and `no-section`
  proves that it has no section: a section would make Ω(ʃg), hence ♭G∞, a proposition.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_ ; homotopyNatural)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit ; assoc ; lCancel)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; rotLoop ; winding ; toPropElim)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)

module SRFormal.Cohesion.HexagonU1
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

open import SRFormal.Cohesion.U1Group Rring char0 using (U1)
open import SRFormal.Cohesion.CircleU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃU1≃S¹)
open import SRFormal.Cohesion.FlatPath J♭crisp using (con≡ ; flat-path ; cong-ε-is-ε)
open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (♭-Conn)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ ; fiberFst)

private
  BU : Type
  BU = EM₁ U1

  @♭ connBU : Conn BU
  connBU = isConnected→Conn 0 (isConnectedEM₁ U1)

open import SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← BU embase connBU public

------------------------------------------------------------------------
-- ♭ preserves propositions and sets

♭-isProp : {@♭ A : Type} (@♭ pA : isProp A) → isProp (♭ A)
♭-isProp pA = ♭-ind (λ u → (v : ♭ _) → u ≡ v) (λ a → ♭-ind (λ v → con a ≡ v) (λ b → con≡ (pA a b)))

♭-isSet : {@♭ A : Type} (@♭ sA : isSet A) → isSet (♭ A)
♭-isSet sA = ♭-ind (λ u → (v : ♭ _) → isProp (u ≡ v))
  (λ a → ♭-ind (λ v → isProp (con a ≡ v))
    (λ b → isOfHLevelRespectEquiv 1 (invEquiv (isoToEquiv (flat-path a b))) (♭-isProp (sA a b))))

------------------------------------------------------------------------
-- G = ΩBU(1) ≅ U(1); (−)♭ : ♭G → G is injective

private
  e₁ : G ≃ fst U1
  e₁ = isoToEquiv (ΩEM₁Iso U1)

  isSetG : isSet G
  isSetG = isOfHLevelRespectEquiv 2 (invEquiv e₁) (GroupStr.is-set (snd U1))
    where open import Cubical.Algebra.Group using (GroupStr)

  ε-inj-U1 : (a b : ♭ (fst U1)) → ε a ≡ ε b → a ≡ b
  ε-inj-U1 = fst (fst (snd res))

  ♭e : ♭ G → ♭ (fst U1)
  ♭e = ♭-map (equivFun e₁)

  ♭e⁻ : ♭ (fst U1) → ♭ G
  ♭e⁻ = ♭-map (invEq e₁)

  ♭e-ret : (a : ♭ G) → ♭e⁻ (♭e a) ≡ a
  ♭e-ret = ♭-ind _ (λ x → con≡ (retEq e₁ x))

  ε-inj : (a b : ♭ G) → ε a ≡ ε b → a ≡ b
  ε-inj a b p = sym (♭e-ret a) ∙ cong ♭e⁻ (ε-inj-U1 (♭e a) (♭e b)
    (ε-natural (equivFun e₁) a ∙ cong (equivFun e₁) p ∙ sym (ε-natural (equivFun e₁) b))) ∙ ♭e-ret b

------------------------------------------------------------------------
-- ♭G∞ is not a proposition

private
  E : ʃ G ≃ S¹
  E = compEquiv (nullPreservesEquiv S e₁) ʃU1≃S¹

  loop≢refl : ¬ (loop ≡ refl)
  loop≢refl p = snotz (injPos (cong winding p))

  rotLoop≢refl : (y : S¹) → ¬ (rotLoop y ≡ refl)
  rotLoop≢refl = toPropElim (λ _ → isProp¬ _) loop≢refl
    where open import Cubical.Relation.Nullary using (isProp¬)

  -- a loop at ∣ refl ∣ in ʃG that is not refl
  congE : Path (ʃ G) ∣ refl ∣ ∣ refl ∣ ≃ (equivFun E ∣ refl ∣ ≡ equivFun E ∣ refl ∣)
  congE = congEquiv E

  q : Path (ʃ G) ∣ refl ∣ ∣ refl ∣
  q = invEq congE (rotLoop (equivFun E ∣ refl ∣))

  q≢refl : ¬ (q ≡ refl)
  q≢refl h = rotLoop≢refl (equivFun E ∣ refl ∣) (sym (secEq congE _) ∙ cong (equivFun congE) h)

  x₀ x₁ : G∞
  x₀ = refl , refl
  x₁ = refl , q

  x₀≢x₁ : ¬ (x₀ ≡ x₁)
  x₀≢x₁ P = q≢refl (sym (subst (λ (m : refl ≡ refl) → PathP (λ i → σG (m i) ≡ σG refl) refl q) (isSetG _ _ (cong fst P) refl) (cong snd P)))

♭G∞-not-prop : ¬ isProp (♭ G∞)
♭G∞-not-prop h = x₀≢x₁ (cong ε (h (con x₀) (con x₁)))

------------------------------------------------------------------------
-- **g is a set, and q = (−)ʃ : g → ʃg has no section** (P1 §3.1.2)

isSet-gU : isSet g
isSet-gU = isSet-g (λ x y → Cubical.HITs.EilenbergMacLane1.emsquash x y) ε-inj
  where import Cubical.HITs.EilenbergMacLane1

no-sectionU : ¬ (Σ[ s ∈ (ʃ g → g) ] ((y : ʃ g) → σg (s y) ≡ y))
no-sectionU = no-section (λ x y → Cubical.HITs.EilenbergMacLane1.emsquash x y) ε-inj ♭G∞-not-prop
  where import Cubical.HITs.EilenbergMacLane1
