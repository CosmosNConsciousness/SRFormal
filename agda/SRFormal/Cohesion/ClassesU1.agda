{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The class sequences at U(1) as exact sequences of abelian groups (Stage 15, c5.2; card 116).

  Card 113's sequences for G = BU(1)_conn are those of the hexagon of a delooping B(BU(1)_conn).
  Take it to be Ω²Y₄ (DeloopU1: Ω³Y₄ ≃ BU(1)_conn, so Ω²Y₄ is a delooping of BU(1)_conn):
      HL := hexagon of Ω²Y₄       (card 113's sequences; its G is Ω³Y₄ ≃ BU(1)_conn)
      HU := hexagon of ΩY₄        (one degree up; its class groups Cl X 0 are groups)
      HT := hexagon of Y₄         (two degrees up; makes those groups abelian)
  • D3 = Deloop at ΩY₄ compares HL with Ω HU: each class set [X, HL.T] is in bijection with the
    group Cl X 0 (HU.T) = π₁(X → HU.T), the base class going to the unit, and card 113's maps
    become the group homomorphisms Post X 0 (−) (`β-…`, from `β-nat`).
  • D4 = Deloop at Y₄ shows each HU.T is a loop space, so these groups are abelian.
  • ClassGroups at HU (c5.1) gives the four exactness conditions as groups. Together they form an
    instance `U1-hexagon X` of the Agda mirror of Stage 6's `Hexagon` (HexagonRecord), for every
    test type X, whose Be is in bijection with Being(X) = π₀(X → BU(1)_conn).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIso)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.HITs.EilenbergMacLane1 using (embase)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.FibreGroups
open import SRFormal.Cohesion.HexagonRecord
import SRFormal.Cohesion.ClassGroups
import SRFormal.Cohesion.ClassSequences

module SRFormal.Cohesion.ClassesU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn)
open import SRFormal.Cohesion.Deloop J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (module Deloop)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)

module D4 = Deloop Y₄ pt₄ conn₄ connΩ₄
module D3 = Deloop ΩY₄ refl connΩ₄ connΩ²₄
module CG = SRFormal.Cohesion.ClassGroups J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← ΩY₄ refl connΩ₄
module CS = SRFormal.Cohesion.ClassSequences J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← Ω²Y₄ refl connΩ²₄

------------------------------------------------------------------------
-- The class groups one degree up are abelian

module _ (X : Type) where

  U1-hexagon : Stage6Hexagon
  U1-hexagon = CG.stage6 X
    (Cl-loop-comm X CG.G∙ D4.eG)
    (Cl-loop-comm X CG.ʃG∙ D4.eʃG)
    (Cl-loop-comm X CG.g∙ D4.eg)
    (Cl-loop-comm X CG.ʃg∙ D4.eʃg)
    (Cl-loop-comm X CG.L∙ (compEquiv D4.L.top D4.e♭G∞))
    (Cl-loop-comm X CG.G∞∙ D4.eG∞)

  -- the left corner as card 113 has it, ♭G∞, is abelian too
  ♭G∞∙ : Pointed ℓ-zero
  ♭G∞∙ = ♭ D3.U.G∞ , con (refl , refl)

  j♭∙ : ♭G∞∙ →∙ CG.G∙
  j♭∙ = (λ w → D3.U.π∞ (ε w)) , refl

  ♭G∞-comm : (a b : fst (Cl X 0 ♭G∞∙)) → GroupStr._·_ (snd (Cl X 0 ♭G∞∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 ♭G∞∙)) b a
  ♭G∞-comm = Cl-loop-comm X ♭G∞∙ D4.e♭G∞

  ----------------------------------------------------------------------
  -- Card 113's class sets are these groups

  module βG = LoopClasses X {Z = CG.G∙} refl D3.eG refl
  module βʃG = LoopClasses X {Z = CG.ʃG∙} (∣ refl ∣) D3.eʃG D3.eʃG-pt
  module βg = LoopClasses X {Z = CG.g∙} D3.L.g₀ D3.eg D3.eg-pt
  module βʃg = LoopClasses X {Z = CG.ʃg∙} (∣ D3.L.g₀ ∣) D3.eʃg D3.eʃg-pt
  module βD = LoopClasses X {Z = CG.G∞∙} (refl , refl) D3.eG∞ D3.eG∞-pt
  module βL = LoopClasses X {Z = ♭G∞∙} (con (refl , refl)) D3.e♭G∞ D3.e♭G∞-pt

  -- the six maps of card 113 are the homomorphisms Post X 0 (−)
  β-θ : (h : ∥ (X → D3.L.G) ∥₂) → equivFun βg.β (CS.map₂ X D3.L.θ h) ≡ Post X 0 CG.θ∙ .fst (equivFun βG.β h)
  β-θ = β-nat X D3.U.θ refl D3.eG refl D3.L.g₀ D3.eg D3.eg-pt D3.L.θ D3.θ-compat

  β-A : (h : ∥ (X → D3.L.G) ∥₂) → equivFun βʃG.β (CS.map₂ X D3.L.σG h) ≡ Post X 0 CG.σG∙ .fst (equivFun βG.β h)
  β-A = β-nat X D3.U.σG refl D3.eG refl (∣ refl ∣) D3.eʃG D3.eʃG-pt D3.L.σG D3.σG-compat

  β-q : (h : ∥ (X → D3.L.g) ∥₂) → equivFun βʃg.β (CS.map₂ X D3.L.σg h) ≡ Post X 0 CG.σg∙ .fst (equivFun βg.β h)
  β-q = β-nat X D3.U.σg D3.L.g₀ D3.eg D3.eg-pt (∣ D3.L.g₀ ∣) D3.eʃg D3.eʃg-pt D3.L.σg D3.σg-compat

  β-ch : (h : ∥ (X → ʃ D3.L.G) ∥₂) → equivFun βʃg.β (CS.map₂ X D3.L.ʃθ h) ≡ Post X 0 CG.ʃθ∙ .fst (equivFun βʃG.β h)
  β-ch = β-nat X D3.U.ʃθ (∣ refl ∣) D3.eʃG D3.eʃG-pt (∣ D3.L.g₀ ∣) D3.eʃg D3.eʃg-pt D3.L.ʃθ D3.ʃθ-compat

  β-d : (h : ∥ (X → D3.L.G∞) ∥₂) → equivFun βg.β (CS.map₂ X (CS.d X) h) ≡ Post X 0 CG.d∙ .fst (equivFun βD.β h)
  β-d = β-nat X (λ x → D3.U.θ (D3.U.π∞ x)) (refl , refl) D3.eG∞ D3.eG∞-pt D3.L.g₀ D3.eg D3.eg-pt
    (λ x → D3.L.θ (D3.L.π∞ x))
    (λ x → D3.θ-compat (D3.L.π∞ x) ∙ cong (cong D3.U.θ) (sym (D3.π∞-compat x)))

  β-j : (h : ∥ (X → ♭ D3.L.G∞) ∥₂) → equivFun βG.β (CS.map₂ X (CS.j X) h) ≡ Post X 0 j♭∙ .fst (equivFun βL.β h)
  β-j = β-nat X (λ w → D3.U.π∞ (ε w)) (con (refl , refl)) D3.e♭G∞ D3.e♭G∞-pt refl D3.eG refl
    (λ v → D3.L.π∞ (ε v)) (λ v → sym (D3.j-compat v))

  ----------------------------------------------------------------------
  -- Be is Being(X) = π₀(X → BU(1)_conn)

  embase' : BU1conn
  embase' = embase , refl

  Being : Type
  Being = ∥ (X → BU1conn) ∥₂

  Being≃Be : Being ≃ fst (Cl X 0 CG.G∙)
  Being≃Be = compEquiv
    (isoToEquiv (setTruncIso (equivToIso (equivΠCod (λ _ → invEquiv Ω³Y₄≃BU1conn)))))
    βG.β

  -- the trivial class (the trivial bundle with the trivial connection) is the unit
  Being≃Be-0 : equivFun Being≃Be ∣ (λ _ → embase' ) ∣₂ ≡ GroupStr.1g (snd (Cl X 0 CG.G∙))
  Being≃Be-0 = cong (λ w → equivFun βG.β ∣ (λ _ → w) ∣₂) inv-pt ∙ βG.β-0
    where
    inv-pt : invEq Ω³Y₄≃BU1conn embase' ≡ refl
    inv-pt = sym (cong (invEq Ω³Y₄≃BU1conn) Ω³Y₄≃BU1conn-pt) ∙ retEq Ω³Y₄≃BU1conn refl
