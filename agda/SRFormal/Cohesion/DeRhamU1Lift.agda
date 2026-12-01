{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 §3.1.2's U(1) clause, completed (Step 1; card 143, second part).

  P1 §3.1.2: "The projection $\flat_{dR}\widehat{\mathbb{E}}_\omega \to \Pi\flat_{dR}\widehat{\mathbb{E}}_\omega$
  … On classes at a test object $X$ it is surjective … when
  $\pi_0\mathcal{E}_\omega(X,\Pi\flat_{dR}\widehat{\mathbb{E}}_\omega)=0$, as at the $U(1)$ level over
  $C_N$, where this group is $H^2(S^1;\mathbb{R})=0$."

  Card 143 proved the vanishing. This file adds the two remaining parts of the clause:
  • **`q-surjective`**: q = σg : ♭_dR Ê = g → ʃg = Π♭_dR Ê is surjective on classes at every circle
    test object X (ʃX ≃ S¹), with no de Rham hypothesis;
  • **`ΠdR≃K♭R₂`**: "this group is H²(S¹; ℝ)": the corner Π♭_dR Ê_ω at U(1) is K(♭ℝ, 2) as a pointed
    type (EM recognition, card 96), so π₀(X → Π♭_dR Ê_ω) = H²(X; ♭ℝ) by definition of cohomology.
  The loop-space equivalence Ω(Π♭_dR Ê) ≃ K(♭ℝ,1) of card 143 is re-pointed by a translation in the
  abelian H-space K(♭ℝ,1).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Nullification
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emsquash)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_ ; -ₖ_ ; rUnitₖ ; rCancelₖ ; lCancelₖ ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.EMRecognition using (Conn ; EM-recognition)
open import SRFormal.DeloopingNonAbelian using (π₁BE)

module SRFormal.Cohesion.DeRhamU1Lift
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

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭Ab)
open import SRFormal.Cohesion.DeRhamU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (module HL ; module Lk ; ΠdR ; ΠdR₀ ; ʃg-conn ; ΩΠdR≃K♭R ; classes-trivial)

------------------------------------------------------------------------
-- q is surjective on classes at every circle test object

q-classes : (X : Type) → ∥ (X → HL.g) ∥₂ → ∥ (X → ΠdR) ∥₂
q-classes X = ST.map (λ f x → ∣ f x ∣)

-- **P1 §3.1.2 at U(1): "On classes at a test object X it is surjective … as at the U(1) level"**
q-surjective : (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → (c : ∥ (X → ΠdR) ∥₂) → ∥ fiber (q-classes X) c ∥₁
q-surjective X eX c = ∣ ∣ (λ _ → HL.g₀) ∣₂ , isContr→isProp (classes-trivial X eX) _ c ∣₁

------------------------------------------------------------------------
-- "this group is H²(S¹; ℝ)": Π♭_dR Ê_ω ≃∙ K(♭ℝ, 2)

private
  G : AbGroup ℓ-zero
  G = ♭Ab Lk.F.Rab

  K1 : Type
  K1 = EM G 1

-- an opaque copy of the corner, so that conversion checks do not normalize it
opaque
  Π : Type
  Π = ΠdR

  Π₀ : Π
  Π₀ = ΠdR₀

  Π-conn : Conn Π
  Π-conn = ʃg-conn

  eΩ : (Π₀ ≡ Π₀) ≃ K1
  eΩ = ΩΠdR≃K♭R

private
  -- translation in the abelian H-space K(♭ℝ,1)
  shift : K1 → K1 ≃ K1
  shift k = isoToEquiv (iso (λ x → _+ₖ_ {G = G} {n = 1} x (-ₖ_ {G = G} {n = 1} k))
    (λ x → _+ₖ_ {G = G} {n = 1} x k)
    (λ x → sym (assocₖ {G = G} 1 x k (-ₖ_ {G = G} {n = 1} k)) ∙ cong (_+ₖ_ {G = G} {n = 1} x) (rCancelₖ {G = G} 1 k) ∙ rUnitₖ {G = G} 1 x)
    (λ x → sym (assocₖ {G = G} 1 x (-ₖ_ {G = G} {n = 1} k) k) ∙ cong (_+ₖ_ {G = G} {n = 1} x) (lCancelₖ {G = G} 1 k) ∙ rUnitₖ {G = G} 1 x))

  Πc∙ : Pointed ℓ-zero
  Πc∙ = Π , Π₀

  k₀ : K1
  k₀ = equivFun eΩ refl

  ΩΠ≃∙K : Ω Πc∙ ≃∙ EM∙ G 1
  ΩΠ≃∙K = compEquiv eΩ (shift k₀) , rCancelₖ {G = G} 1 k₀

  path≃K : (y : Π) → Π₀ ≡ y → (Π₀ ≡ y) ≃ K1
  path≃K y p = compEquiv (compPathrEquiv (sym p)) eΩ

  conn₃ : isConnected 3 Π
  conn₃ = isConnectedPoint2 2 Π₀ λ y →
    PT.rec isPropIsContr
      (λ p → isConnectedRetractFromIso 2
        (compIso (iso snd (λ q → tt , q) (λ _ → refl) (λ _ → refl)) (equivToIso (path≃K y p)))
        (isConnectedEM₁ (AbGroup→Group G)))
      (Π-conn Π₀ y)

  lvl₀ : (y : Π) → isOfHLevel 3 (Π₀ ≡ y)
  lvl₀ y = PT.rec (isPropIsOfHLevel 3)
    (λ p → isOfHLevelRespectEquiv 3 (invEquiv (path≃K y p)) (hLevelEM G 1))
    (Π-conn Π₀ y)

  lvl₄ : isOfHLevel 4 Π
  lvl₄ x y = PT.rec (isPropIsOfHLevel 3)
    (λ p → J (λ x _ → isOfHLevel 3 (x ≡ y)) (lvl₀ y) p)
    (Π-conn Π₀ x)

  π₂Π : GroupIso (πGr 1 Πc∙) (AbGroup→Group G)
  π₂Π =
    compGroupIso (invGroupIso (GrIso-πΩ-π 0))
    (compGroupIso (GroupEquiv→GroupIso (πIso ΩΠ≃∙K 0))
                  (invGroupIso (π₁BE (AbGroup→Group G))))

  Π≃K₂ : EM∙ G 2 ≃∙ Πc∙
  Π≃K₂ = EM-recognition G 1 Πc∙ conn₃ lvl₄ π₂Π

-- **Π♭_dR Ê_ω ≃∙ K(♭ℝ, 2) at U(1)**
opaque
  unfolding Π Π₀
  ΠdR≃K♭R₂ : EM∙ G 2 ≃∙ (ΠdR , ΠdR₀)
  ΠdR≃K♭R₂ = Π≃K₂
