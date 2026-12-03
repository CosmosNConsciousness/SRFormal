{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 Lem "The extracted coefficient object is 1-truncated" at n = 1, and P3 Cor "Φ and the
  regulator close the pass on different data" at U(1) (Stage 17; cards 128, 129).

  P1 (lem:coefficient-truncated): "For the U(1) spectrum object Ê_ω …, on underlying objects,
  Ω^∞Γ(♭Ê_ω) ≃ Ω^∞ΓÊ_ω ≃ 𝐁U(1)^disc, the delooping of U(1) as a discrete group. In particular
  π_k(ΓÊ_ω) = 0 for every k ≥ 2, so the Analysis output of a pass carries no datum in degree two
  or above, and the map π₂(ΓÊ_ω) → π₂(ΠÊ_ω) induced by reg^intra is zero."

  Synthetically Ω^∞Ê_ω is BU(1)_conn (cards 111, 116), Γ on crisp data is ♭ (risk R2), Π is ʃ,
  and reg^intra is σε : ♭G → ʃG, u ↦ |ε u| (card 110's bottom map).
  • `Γ♭≃Γ`   : ♭♭BU(1)_conn ≃ ♭BU(1)_conn ([Sh] Thm 6.18)
  • `ΓÊ≃B♭U` : ♭BU(1)_conn ≃ K(♭U(1), 1) (card 118: ♭Λ¹ = ∗, [My] Lemma 2.1.4)
  • `π-vanish` : π_{k+2}(♭BU(1)_conn) = 0,  `reg-π₂-zero` : π₂(reg) = 0
  • `Φʃ` : ℤ ≅ π₂(ʃBU(1)_conn) (the target is not trivial)
  • `no-factorization` : Φ does not factor through reg on π₂ (P3: "Neither map substitutes for
    the other").
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; znots)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emsquash)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (π ; πGr ; πHom ; πIso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Delooping using (πEM)

module SRFormal.Cohesion.CoefficientTruncated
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

open import SRFormal.Cohesion.FlatFib J♭crisp ♭crisp using (♭-discrete)
open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭EM₁ ; ♭Ab)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (BU1conn ; ʃBU1conn∙ ; ʃBU1conn≃∙K₂)
open import SRFormal.Cohesion.FlatHolonomyJ J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (b₀ ; ♭fstU ; U1ab ; K♭U)

------------------------------------------------------------------------
-- Ω^∞Γ(♭Ê) ≃ Ω^∞ΓÊ ≃ 𝐁U(1)^disc

Γ♭≃Γ : ♭ (♭ BU1conn) ≃ ♭ BU1conn
Γ♭≃Γ = ε , ♭-discrete

ΓÊ≃B♭U : ♭ BU1conn ≃ K♭U
ΓÊ≃B♭U = compEquiv ♭fstU (invEquiv (♭EM₁ U1ab))

-- ΓÊ∙, isGroupoid-ΓÊ, π-vanish, reg∙, reg-π₂-zero, Φʃ and no-factorization do not use the form
-- resolution; since item 3 after the review of #55–#58 they are stated in RegIntraU1.agda
-- (isGroupoid-ΓÊ there from the h-level of BU(1)_conn, not from ΓÊ≃B♭U) and re-exported here.
open import SRFormal.Cohesion.RegIntraU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D public
