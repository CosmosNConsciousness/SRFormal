{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 §3.1.2, the closed-manifold clause, conditional on de Rham's theorem (Step 3; card 164).

  P1 §3.1.2 (The Gauge-Fixing Lift): "The projection ♭_dR Ê_ω → Π♭_dR Ê_ω … On classes at a test
  object X it is surjective when X is a closed manifold, every real class having a closed
  representative (de~Rham's theorem), and when π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over
  C_N" (the second clause is card 143).

  • `lift-surjective`: if every class of H^{k+1}(X; ♭ℝ) has a closed representative, then the
    projection σg : g → ʃg (♭_dR → Π♭_dR of the hexagon, card 110) is surjective on classes at X,
    given [My] §3.3's identification of the projection with the de Rham map (`GaugeFixingLink`,
    Cited.agda).
  • `closed-manifold-clause`: hence, from `DeRham` (Cited.agda), at every closed manifold X.
  • `u1-closed-manifold-clause`: at the U(1) level (the hexagon of B(BU(1)_conn), card 143's HL).
  Both cited hypotheses are stated in Cited.agda; the clause is proved conditional on them and is
  not counted (cited-dependent).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited

module SRFormal.Cohesion.GaugeFixingLift where

-- **the lift is surjective on classes when every real class has a closed representative**
lift-surjective : {g ʃg : Type} (σg : g → ʃg) {X : Type} (E : ExactAtH♭)
  → ExactAtH♭.everyClassClosed E → GaugeFixingLink g ʃg σg X E
  → (y : ∥ (X → ʃg) ∥₂) → ∥ Σ[ c ∈ ∥ (X → g) ∥₂ ] ST.map (σg ∘_) c ≡ y ∥₁
lift-surjective σg E dr L y =
  PT.rec squash₁
    (λ (a , pa) → PT.map
      (λ (c , pc) → c , invEq (congEquiv toH) (comm c ∙ cong (fst per) pc ∙ pa))
      (toΛ-surj a))
    (dr (equivFun toH y))
  where
  open ExactAtH♭ E
  open GaugeFixingLink L

-- **P1 §3.1.2: surjective at closed manifolds, from de Rham's theorem**
closed-manifold-clause : {g ʃg : Type} (σg : g → ʃg) (𝒮 : DeRhamSetting) → DeRhamSetting.DeRham 𝒮
  → (X : Type) → DeRhamSetting.ClosedManifold 𝒮 X → (k : ℕ)
  → GaugeFixingLink g ʃg σg X (DeRhamSetting.seq 𝒮 X k)
  → (y : ∥ (X → ʃg) ∥₂) → ∥ Σ[ c ∈ ∥ (X → g) ∥₂ ] ST.map (σg ∘_) c ≡ y ∥₁
closed-manifold-clause σg 𝒮 dr X m k = lift-surjective σg (DeRhamSetting.seq 𝒮 X k) (dr X m k)

------------------------------------------------------------------------
-- At the U(1) level

module U1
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

  open import SRFormal.Cohesion.DeRhamU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
    using (module HL ; ΠdR)

  -- Π♭_dR Ê_ω = ʃg ≃ K(♭ℝ, 2) (card 143), so the degree is k + 1 = 2
  u1-closed-manifold-clause : (𝒮 : DeRhamSetting) → DeRhamSetting.DeRham 𝒮
    → (X : Type) → DeRhamSetting.ClosedManifold 𝒮 X
    → GaugeFixingLink HL.g ΠdR HL.σg X (DeRhamSetting.seq 𝒮 X 1)
    → (y : ∥ (X → ΠdR) ∥₂) → ∥ Σ[ c ∈ ∥ (X → HL.g) ∥₂ ] ST.map (HL.σg ∘_) c ≡ y ∥₁
  u1-closed-manifold-clause 𝒮 dr X m = closed-manifold-clause HL.σg 𝒮 dr X m 1
