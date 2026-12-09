{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The two-level tower run: the U(1) pass, then one promotion to SU(2) (card 214).

  P1 §2 describes a promotion (Def mech-obs-gen, §2.3.1 "The relational comparison", Def
  minimal-resolving, Prop mu-eta, Def reg-inter): the tower has reached ω₁; the classifier ω₂ of
  the new symmetry is appended; the minimal resolving classifier is the product A_{ω₁} × A_{ω₂};
  the relational cell of the base-point section s : A_{ω₁} → A_{ω₁} × A_{ω₂} is read "on the object
  of such comparisons" of the accumulated data X₁, X₂; "The promotion datum is … the homotopy fiber
  of the relational cell at the data the tower has accumulated"; reg^inter extracts E from it and
  deloops, seeding the next level.

  `two-level m Θ X₂`, under the closed-manifold shape hypothesis 𝒞 (d), with ω₁ = U(1) (classifier
  ʃBU(1)) and ω₂ = SU(2) (classifier ʃBSU(2)):
  1. level 1: `pass-U1 m Θ` (card 209/210), which reads the charge n;
  2. SU(2)'s intrinsic cell is silent (card 175), so SU(2) enters by Mechanism 2;
  3. the minimal resolving classifier is the product (`product-universal`);
  4. the fibre of s is ΩʃBSU(2), 3-connected with π₃ ≅ ℤ: the invariant of q = s is E = ℤ, k = 3,
     and τ_{≤4}ʃBSU(2) ≃ K(ℤ,4) (card 175);
  5. the promotion datum, read on the comparison object of level 1's accumulated datum (the charge
     n, ℤ-valued) with any SU(2)-side data X₂, is contractible: the passive case;
  6. so no extraction with E = ℤ exists there: reg^inter is not defined on these data, and the
     second pass is not seeded.
  Item 5 holds for any level-1 data whose values are 2-types (`passive-Cmp`), since ʃBSU(2) is
  4-connected. The step P1 needs and the repository does not have: accumulated data on which the
  relational cell of s is not invertible (P1 points to [P5 §4.2] and [P5 Prop 6.1]).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Int using (ℤ ; pos ; isSetℤ)
open import Cubical.Data.Int.Properties using (injPos)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom ; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Truncation using (hLevelTrunc∙)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.TowerContexts using (Fam ; Γ/ ; q*)
open import SRFormal.Cohesion.TowerCells using (s ; promotion-datum ; product-universal)
open import SRFormal.Cohesion.PromotionPassive using (Cmp ; fiber-s ; passive-Cmp)
open import SRFormal.Cohesion.TowerMechanisms using (ηInvertible ; π*)
open import Cubical.HITs.EilenbergMacLane1 using (embase)

module SRFormal.Cohesion.TwoLevel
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

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃBU∙)
open import SRFormal.Cohesion.SU2Level J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭←
  using (BSU2 ; BSU2-conn ; SU2-silent ; X∙ ; X∙-conn ; π₃≅ℤ ; SU2-halting)
open import SRFormal.Cohesion.GeneralG J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (cω)
open import SRFormal.Cohesion.TowerRegulator J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (Extraction ; module Extraction)
open import SRFormal.Cohesion.LiftU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (GaugeR)
open import SRFormal.Cohesion.PassU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (PassU1 ; pass-U1 ; n)

------------------------------------------------------------------------
-- a contractible promotion datum admits no extraction with E = ℤ

homℤ-nontrivial : isContr (AbGroupHom ℤAbGroup ℤAbGroup) → ⊥
homℤ-nontrivial c = snotz (injPos (cong (λ f → fst f (pos 1)) (isContr→isProp c idGroupHom zero)))
  where
  zero : AbGroupHom ℤAbGroup ℤAbGroup
  zero = (λ _ → pos 0) , makeIsGroupHom (λ _ _ → refl)

module _ {A₁ A₂ : Type} (a₂ : A₂) (X : Fam (A₁ × A₂)) (σ : Γ/ (q* (s a₂) X))
  (c : isContr (promotion-datum a₂ X σ)) where

  extraction-trivial : (ext : Extraction a₂ X σ) → isContr (AbGroupHom (Extraction.E ext) (Extraction.E ext))
  extraction-trivial ext = isOfHLevelRespectEquiv 0 (Extraction.π₀≃Hom ext) c₂
    where
    c₂ : isContr ∥ promotion-datum a₂ X σ ∥₂
    c₂ = ∣ fst c ∣₂ , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ x → cong ∣_∣₂ (snd c x))

  no-extraction-ℤ : (ext : Extraction a₂ X σ) → Extraction.E ext ≡ ℤAbGroup → ⊥
  no-extraction-ℤ ext p = homℤ-nontrivial (subst (λ G → isContr (AbGroupHom G G)) p (extraction-trivial ext))

------------------------------------------------------------------------
-- the promotion U(1) → SU(2), with the closed-manifold shape hypothesis 𝒞 (d)

module _ (𝒞 : ClosedManifoldShape Rring ʃ) where

  A₁ : Type
  A₁ = typ ʃBU∙

  A₂ : Type
  A₂ = typ (X∙ 𝒞)

  a₂ : A₂
  a₂ = pt (X∙ 𝒞)

  -- the fibre of s : A₁ → A₁ × A₂ over the base point is ΩʃBSU(2): 3-connected, π₃ ≅ ℤ
  fiber-s-SU2 : (a₁ : A₁) → Iso (fiber (s a₂) (a₁ , a₂)) (typ (Ω (X∙ 𝒞)))
  fiber-s-SU2 a₁ = fiber-s a₂ a₁ a₂

  fiber-conn : isConnected 4 (typ (Ω (X∙ 𝒞)))
  fiber-conn = isConnectedPath 4 (X∙-conn 𝒞) a₂ a₂

  module _ (m : ℕ) (Θ : GaugeR (suc m)) (X₂ : Fam A₂) where

    -- level 1's accumulated datum: the charge n read by pass-U1, over the level-1 classifier
    X₁ : Fam A₁
    X₁ _ = ℤ

    σ₁ : Γ/ (q* (s a₂) (Cmp a₂ X₁ X₂))
    σ₁ a₁ _ = n m Θ

    private
      t0 : (Y : Type) → ηInvertible (cω BSU2 embase BSU2-conn) (π* (cω BSU2 embase BSU2-conn) Y)
      t0 = SU2-silent 𝒞
      t1 : PassU1 m Θ
      t1 = pass-U1 m Θ
      t2 : (C : Type) → ((C → A₁) × (C → A₂)) ≃ (C → A₁ × A₂)
      t2 C = product-universal C A₁ A₂
      t3 : (a₁ : A₁) → Iso (fiber (s a₂) (a₁ , a₂)) (typ (Ω (X∙ 𝒞)))
      t3 = fiber-s-SU2
      t4 : isConnected 4 (typ (Ω (X∙ 𝒞)))
      t4 = fiber-conn
      t5 : GroupIso (πGr 2 (Ω (X∙ 𝒞))) ℤGroup
      t5 = π₃≅ℤ 𝒞
      t6 : EM∙ ℤAbGroup 4 ≃∙ hLevelTrunc∙ 6 (X∙ 𝒞)
      t6 = SU2-halting 𝒞
      t7 : isContr (promotion-datum a₂ (Cmp a₂ X₁ X₂) σ₁)
      t7 = passive-Cmp a₂ 4 (X∙-conn 𝒞) X₁ X₂ (λ _ → isOfHLevelSuc 3 (isOfHLevelSuc 2 isSetℤ)) σ₁
      t8 : (ext : Extraction a₂ (Cmp a₂ X₁ X₂) σ₁) → Extraction.E ext ≡ ℤAbGroup → ⊥
      t8 = no-extraction-ℤ a₂ (Cmp a₂ X₁ X₂) σ₁ t7

    -- **the two-level run, up to the step the repository does not have** (a product, as pass-U1)
    TwoLevel : Type₁
    TwoLevel =
      -- (1) level 1: the U(1) pass on C_N, which reads the charge n
        PassU1 m Θ
      -- (2) SU(2) is simply connected: its intrinsic cell is silent, so it enters by Mechanism 2
      × ((Y : Type) → ηInvertible (cω BSU2 embase BSU2-conn) (π* (cω BSU2 embase BSU2-conn) Y))
      -- (3) the minimal resolving classifier is the product
      × ((C : Type) → ((C → A₁) × (C → A₂)) ≃ (C → A₁ × A₂))
      -- (4) q = s: its fibre is ΩʃBSU(2), 3-connected with π₃ ≅ ℤ (E = ℤ, k = 3), and the corner
      -- the second pass would read is τ_{≤4}ʃBSU(2) ≃ K(ℤ,4)
      × ((a₁ : A₁) → Iso (fiber (s a₂) (a₁ , a₂)) (typ (Ω (X∙ 𝒞))))
      × isConnected 4 (typ (Ω (X∙ 𝒞)))
      × GroupIso (πGr 2 (Ω (X∙ 𝒞))) ℤGroup
      × (EM∙ ℤAbGroup 4 ≃∙ hLevelTrunc∙ 6 (X∙ 𝒞))
      -- (5) the promotion datum at level 1's accumulated datum is contractible: the passive case
      × isContr (promotion-datum a₂ (Cmp a₂ X₁ X₂) σ₁)
      -- (6) so reg^inter has no extraction with E = ℤ there: the second pass is not seeded
      × ((ext : Extraction a₂ (Cmp a₂ X₁ X₂) σ₁) → Extraction.E ext ≡ ℤAbGroup → ⊥)

    two-level : TwoLevel
    two-level = t1 , t0 , t2 , t3 , t4 , t5 , t6 , t7 , t8
