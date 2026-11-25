{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  BU(1)_conn and its shape (Stage 14, c3; card 111). [My] = Myers, arXiv:2106.15390v2.

  BU(1)_conn classifies U(1)-bundles with connection. With the form classifiers of card 109,
  d : U(1) → Λ¹ (d log) is a group homomorphism, so it deloops to Bd : BU(1) → BΛ¹. Define
      BU(1)_conn := fib(Bd : BU(1) → BΛ¹),
  a U(1)-bundle P together with a point of the Λ¹-torsor Bd(P) — the torsor of connections on P,
  on which a gauge transformation u acts by A ↦ A + d u. Equivalently BU(1)_conn is the action
  groupoid Λ¹ // U(1).
  • The projection BU(1)_conn → BU(1) has fibres merely ΩBΛ¹ ≃ Λ¹, and Λ¹ is ʃ-contractible
    ([My] Lemma 3.1.5, card 109). So the projection is a ʃ-equivalence (NullLemmas `null-equiv`).
  • Hence ʃBU(1)_conn ≃ ʃBU(1) ≃ K(ℤ,2) (card 108), for BU(1)_conn itself.

  Of the form classifiers, only the data are used: Λ¹ as an R-vector space and d : U(1) → Λ¹ as a
  group homomorphism. Neither exactness nor infinitesimality is needed here.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash ; emloop-comp)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso)

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.NullLemmas using (isNullConn ; Null-map ; null-equiv)

module SRFormal.Cohesion.BU1Conn
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open FormClassifiers Rring char0
open import SRFormal.Cohesion.U1Group Rring char0 using (U1)
open import SRFormal.Cohesion.U1Fibre Rring char0 using (BU)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃBU∙ ; ʃBU≃∙K₂)
open import SRFormal.Cohesion.Forms Rring char0 D using (Λ-contractible)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (fiberFst)

private
  S : Unit → Type
  S = Line Rring

ʃ : Type → Type
ʃ X = Null S X

-- Λ¹ as a group, and its delooping
Λ¹ : Group ℓ-zero
Λ¹ = LeftModule→Group (FormData.Λ D 0)

BΛ¹ : Type
BΛ¹ = EM₁ Λ¹

-- d : U(1) → Λ¹ and its delooping
Bd : BU → BΛ¹
Bd = EM₁.rec' U1 emsquash embase (λ u → emloop (fst (FormData.d₀ D) u))
  (λ u v → cong emloop (IsGroupHom.pres· (snd (FormData.d₀ D)) u v) ∙ emloop-comp Λ¹ _ _)

-- **BU(1)_conn := fib(Bd)**
BU1conn : Type
BU1conn = fiber Bd embase

BU1conn∙ : Pointed ℓ-zero
BU1conn∙ = BU1conn , (embase , refl)

-- forgetting the connection
forget : BU1conn → BU
forget = fst

------------------------------------------------------------------------
-- The fibres of forget are merely Λ¹, which is ʃ-contractible

private
  fiber-forget : (x : BU) → fiber forget x ≃ (Bd x ≡ embase)
  fiber-forget x = fiberFst (λ x → Bd x ≡ embase) x

  ΩBΛ¹≃Λ¹ : Path BΛ¹ embase embase ≃ L D 0
  ΩBΛ¹≃Λ¹ = isoToEquiv (ΩEM₁Iso Λ¹)

  -- ʃ-connectedness is invariant under equivalence
  conn-equiv : {A B : Type} → A ≃ B → isNullConn S B → isNullConn S A
  conn-equiv e c = isOfHLevelRespectEquiv' 0 (invEquiv (nullPreservesEquiv S e)) c
    where
    open import Cubical.Foundations.HLevels using () renaming (isOfHLevelRespectEquiv to isOfHLevelRespectEquiv')

  forget-conn : (x : BU) → isNullConn S (fiber forget x)
  forget-conn = EM₁.elimProp U1 (λ _ → isPropIsContr)
    (conn-equiv (compEquiv (fiber-forget embase) ΩBΛ¹≃Λ¹) (Λ-contractible 0))

-- **forget : BU(1)_conn → BU(1) is a ʃ-equivalence**
ʃforget : ʃ BU1conn ≃ ʃ BU
ʃforget = Null-map S forget forget-conn , null-equiv S forget forget-conn

-- **card 108 for BU(1)_conn: ʃBU(1)_conn ≃∙ K(ℤ,2)**
ʃBU1conn∙ : Pointed ℓ-zero
ʃBU1conn∙ = ʃ BU1conn , ∣ embase , refl ∣

ʃBU1conn≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU1conn∙
ʃBU1conn≃∙K₂ = compEquiv∙ ʃBU≃∙K₂ (invEquiv∙ (ʃforget , refl))
