{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Phase (d), items 6 and 7: halting via card 97 applied to ʃ, and the inter-node regulator
  (Stage 16; card 125).

  P1 eq. (halting): "𝐁^{k+1}E ≃ τ_{≤k+1}ΠÊ_ω". P1 Def reg-inter (text of 2 December): "The
  composite assignment just described --- extract by the long exact sequence the invariant E (the
  lowest homotopy group of the fiber of the comparison, whose identity is the class in
  π₀hofib(Γη_X) ≅ Hom(E,E), §sec:deloop_detect) for the cell η seeding level ω_{n+1} at its test
  object X (…), which for a relational cell is built from the spectral data σ_{≤n} the tower has
  accumulated, select the minimal resolving classifier, and deloop until (halting) holds --- is
  the inter-node regulator reg^inter : Γ(♭Ê_{ω_n}) ↦ ΠÊ_{ω_{n+1}}. It is an assignment between
  levels rather than a morphism in a single topos: it carries the discrete output of one tower
  level to the topological input of the next."

  Formal object. For a relational cell, the data are a family X over the product context
  A₁ × A₂ and the accumulated section σ along the base-point section s (card 123). The extraction
  is an abelian group E and a degree k, with π₀(promotion datum) ≃ Hom(E,E) carrying the class of
  the cell to id_E. Then
      regInter X σ ext = K(E, k+1),
  a function from data over the product context into pointed types. With the next shape corner
  satisfying card 97's hypotheses, it is τ_{≤k+1} of that corner (`regInter-halts`).
  At U(1): card 97 applies to ʃBU(1) (card 108's hypotheses), giving K(ℤ,2) ≃∙ τ_{≤2} ʃBU(1).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; suc ; _+_)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetTruncation using (∥_∥₂)
open import Cubical.HITs.Truncation using (hLevelTrunc∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.TowerContexts using (Fam ; Γ/ ; q*)
open import SRFormal.Cohesion.TowerCells using (s ; promotion-datum)
open import SRFormal.EMCorollaries using (halting)

module SRFormal.Cohesion.TowerRegulator
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃBU∙ ; ʃBU-isConnected ; π₂ʃBU≅ℤ)

------------------------------------------------------------------------
-- Item 6: halting via card 97 applied to ʃ, at U(1)

-- **K(ℤ,2) ≃∙ τ_{≤2} ʃBU(1)**: card 97 with E = ℤ, k = 1, X = ʃBU(1)
halting-U1 : EM∙ ℤAbGroup 2 ≃∙ hLevelTrunc∙ 4 ʃBU∙
halting-U1 = halting ℤAbGroup 1 ʃBU∙ ʃBU-isConnected π₂ʃBU≅ℤ

------------------------------------------------------------------------
-- Item 7: the inter-node regulator

module _ {A₁ A₂ : Type} (a₂ : A₂) (X : Fam (A₁ × A₂)) where

  -- what the long exact sequence returns for the cell at (X, σ): the invariant E (the lowest
  -- homotopy group of the fiber of the comparison) and its degree k, with π₀ of the promotion
  -- datum identified with Hom(E,E) and the class of the cell going to id_E
  record Extraction (σ : Γ/ (q* (s a₂) X)) : Type₁ where
    field
      E : AbGroup ℓ-zero
      k : ℕ
      π₀≃Hom : ∥ promotion-datum a₂ X σ ∥₂ ≃ AbGroupHom E E
      cls : ∥ promotion-datum a₂ X σ ∥₂
      cls↦id : fst π₀≃Hom cls ≡ idGroupHom

  -- **reg^inter**: extract E, deloop k+1 times
  regInter : (σ : Γ/ (q* (s a₂) X)) → Extraction σ → Pointed ℓ-zero
  regInter σ ext = EM∙ (Extraction.E ext) (suc (Extraction.k ext))

  -- with the next shape corner satisfying card 97's hypotheses, reg^inter is its truncation
  regInter-halts : (σ : Γ/ (q* (s a₂) X)) (ext : Extraction σ) (Ŝ : Pointed ℓ-zero)
    → isConnected (2 + Extraction.k ext) (typ Ŝ)
    → GroupIso (πGr (Extraction.k ext) Ŝ) (AbGroup→Group (Extraction.E ext))
    → regInter σ ext ≃∙ hLevelTrunc∙ (3 + Extraction.k ext) Ŝ
  regInter-halts σ ext Ŝ conn e = halting (Extraction.E ext) (Extraction.k ext) Ŝ conn e

------------------------------------------------------------------------
-- The U(1) level as a halting datum (card 126)

open import SRFormal.Cohesion.TowerVerification using (HaltingDatum)

U1-level : HaltingDatum
HaltingDatum.corner U1-level = ʃBU∙
HaltingDatum.k U1-level = 1
HaltingDatum.E U1-level = ℤAbGroup
HaltingDatum.conn U1-level = ʃBU-isConnected
HaltingDatum.π≅E U1-level = π₂ʃBU≅ℤ
