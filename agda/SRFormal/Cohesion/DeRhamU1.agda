{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 §3.1.2's de Rham-free clause at the U(1) level (Stage 25, (4a); card 143).

  P1 §3.1.2 (The Gauge-Fixing Lift): "On classes at a test object X it is surjective when X is a
  closed manifold, every real class having a closed representative (de~Rham's theorem), and when
  π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N, where this group is H²(S¹;ℝ) = 0."

  At the U(1) level Ê_ω = BU(1)_conn, and Π♭_dR Ê_ω is the corner ʃg of the hexagon of its
  delooping B(BU(1)_conn) = Ω²Y₄ (card 110's dictionary; card 116's HL = ClassesU1's D3.L). The test
  object over C_N is the circle: the realization S¹ of the cycle graph, or the crisp smooth circle
  U(1) = R/ℤ with ʃ(R/ℤ) ≃ S¹ (card 106).
  • `ʃg-conn`: the corner is connected (CircleClasses, for every crisp hexagon).
  • `Ωʃg-conn`: its loop space is connected: Ω(ʃg) ≃ ♭G∞ (top sequence, card 110) ≃ K(♭ℝ, 1)
    (card 118, via card 119's link BU(1)_conn ≃ Ω³Y₄).
  • **`classes-trivial`**: for every X with ʃX ≃ S¹, π₀(X → Π♭_dR Ê_ω) is contractible; so is the
    class group Cl X 0 that card 116 puts on it. Instances: X = S¹ and X = U(1) = R/ℤ.
  • Non-vacuity: the corner itself is not contractible (its loop space contains K(♭ℝ, 1), and
    ♭ℝ has 0 ≠ 1 by characteristic 0); and the loop-space hypothesis is needed (CircleClasses).
  The form classifiers (Cited, card 109) enter only through BU(1)_conn itself, as in cards 116–120.
  No de Rham hypothesis is used.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂)
open import Cubical.HITs.Nullification
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emloop)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.FibreGroups using (Cl)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
import SRFormal.Cohesion.HexagonLink

module SRFormal.Cohesion.DeRhamU1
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
open import SRFormal.Cohesion.U1Group Rring char0 using (U1)
open import SRFormal.Cohesion.CircleU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃU1≃S¹)
open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (ΩY₄ ; connΩ²₄)
open import SRFormal.Cohesion.CircleClasses J♭crisp ♭crisp ∥∥crisp S¹crisp Rring r♭→ r♭←
  using (circle-classes ; module Corner ; Conn-equiv' ; ʃS¹≃S¹)

module Lk = SRFormal.Cohesion.HexagonLink J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
open Lk using (module C ; module F ; ♭G∞-link)
open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭Ab)

-- the hexagon of B(BU(1)_conn) = Ω²Y₄; its G is Ω³Y₄ ≃ BU(1)_conn
module HL = C.D3.L

-- P1's Π♭_dR Ê_ω at the U(1) level, with its base point
ΠdR : Type
ΠdR = ʃ HL.g

ΠdR₀ : ΠdR
ΠdR₀ = ∣ HL.g₀ ∣

------------------------------------------------------------------------
-- The corner is connected, and so is its loop space

ʃg-conn : Conn ΠdR
ʃg-conn = Corner.ʃg-conn (Path ΩY₄ refl refl) refl connΩ²₄

K♭R-conn : Conn F.K♭R
K♭R-conn = isConnected→Conn 0 (isConnectedEM₁ _)

-- Ω(Π♭_dR Ê_ω) ≃ K(♭ℝ, 1)
ΩΠdR≃K♭R : (ΠdR₀ ≡ ΠdR₀) ≃ F.K♭R
ΩΠdR≃K♭R = compEquiv HL.Ωʃg≃♭G∞ (compEquiv (invEquiv ♭G∞-link) (invEquiv F.K♭R≃♭G∞))

Ωʃg-conn : Conn (ΠdR₀ ≡ ΠdR₀)
Ωʃg-conn = Conn-equiv' ΩΠdR≃K♭R K♭R-conn

------------------------------------------------------------------------
-- **π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0 at a circle test object, with no de Rham hypothesis**

classes-trivial : (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → isContr ∥ (X → ΠdR) ∥₂
classes-trivial = circle-classes (isNull-Null S) ΠdR₀ ʃg-conn Ωʃg-conn

-- the same for the class group card 116 puts on this set
class-group-trivial : (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → isContr (fst (Cl X 0 C.CG.ʃg∙))
class-group-trivial X eX = isOfHLevelRespectEquiv 0 (C.βʃg.β X) (classes-trivial X eX)

-- the test objects over C_N: the realized circle, and the crisp smooth circle R/ℤ
classes-S¹ : isContr ∥ (S¹ → ΠdR) ∥₂
classes-S¹ = classes-trivial S¹ ∣ ʃS¹≃S¹ ∣₁

classes-U1 : isContr ∥ (fst U1 → ΠdR) ∥₂
classes-U1 = classes-trivial (fst U1) ∣ ʃU1≃S¹ ∣₁

------------------------------------------------------------------------
-- Non-vacuity: the corner is not contractible

private
  open CommRingStr (snd Rring)

  one≢zero : ¬ (1r ≡ 0r)
  one≢zero p = snotz (injPos (char0 (pos 1) (+IdR 1r ∙ p)))

corner-not-contr : ¬ isContr ΠdR
corner-not-contr c = one≢zero (cong ε con-eq)
  where
  cK : isContr F.K♭R
  cK = isOfHLevelRespectEquiv 0 ΩΠdR≃K♭R (isContr→isContrPath c ΠdR₀ ΠdR₀)

  Ĝ = AbGroup→Group (♭Ab F.Rab)

  con-eq : Path (♭ (fst Rring)) (con 1r) (con 0r)
  con-eq = sym (Iso.rightInv (ΩEM₁Iso Ĝ) (con 1r))
    ∙∙ cong (Iso.fun (ΩEM₁Iso Ĝ)) (isContr→isProp (isContr→isContrPath cK embase embase) (emloop (con 1r)) (emloop (con 0r)))
    ∙∙ Iso.rightInv (ΩEM₁Iso Ĝ) (con 0r)
