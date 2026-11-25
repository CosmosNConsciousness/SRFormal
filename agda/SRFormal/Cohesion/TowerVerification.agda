{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Phase (d), items 8 and 9: P3 Cor 4.8 (Structural Verification of the Tower) and P3 Cor
  "Constructive Sufficiency" (Stage 16; card 126).

  P3 Cor 4.8: "At every level the explicit evaluation of the semantic function Φ carries the
  extracted charge to the class in π_{k+1}(ΠÊ_ω) that cancels the obstruction produced by the long
  exact sequence …, the corner being ΠÊ_ω ≃ K(E,k+1). The delooping halts at that corner by the
  halting condition …, a condition on the chosen Ê_ω."

  P3 Cor DCCT-suffices: "The Spectral Realization framework operates within standard Differential
  Cohesive Homotopy Type Theory (DCCT). It requires no passage to directed HoTT, because Spectral
  Realization *constructs* the missing inverse 2-cells at each step of the tower".

  Item 8: for a tower whose every level carries card 97's halting datum (a corner Ŝ n, a degree
  k n, a group E n, connectivity, π_{k+1} ≅ E), every level halts: K(E n, k n + 1) ≃∙ τ_{≤k+1} Ŝ n,
  and the corner's π_{k+1} is E n, the group in which the obstruction class lies. The per-level
  cancellation is card 85 (U(1)); Φ's group isomorphism is card 100.
  Item 9: the internal statement "an inverse 2-cell exists" is trivial in any type (`inverse-2cell`);
  the content of Constructive Sufficiency is the identification of the computed class with that
  inverse, which is card 85 at U(1).
-}
module SRFormal.Cohesion.TowerVerification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Nat using (ℕ ; suc ; _+_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.Truncation using (hLevelTrunc∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)

open import SRFormal.EMCorollaries using (halting)

------------------------------------------------------------------------
-- Item 8: every level halts

-- the halting datum of a level (card 97's hypotheses for its shape corner)
record HaltingDatum : Type₁ where
  field
    corner : Pointed ℓ-zero
    k : ℕ
    E : AbGroup ℓ-zero
    conn : isConnected (2 + k) (typ corner)
    π≅E : GroupIso (πGr k corner) (AbGroup→Group E)

-- **P3 Cor 4.8, structurally**: at every level of the tower the delooping of the extracted group
-- halts at the shape corner, and the corner's π_{k+1} is that group
module _ (level : ℕ → HaltingDatum) (n : ℕ) where
  private module L = HaltingDatum (level n)

  tower-halts : EM∙ L.E (suc L.k) ≃∙ hLevelTrunc∙ (3 + L.k) L.corner
  tower-halts = halting L.E L.k L.corner L.conn L.π≅E

  obstruction-group : GroupIso (πGr L.k L.corner) (AbGroup→Group L.E)
  obstruction-group = L.π≅E

------------------------------------------------------------------------
-- Item 9: "constructs the missing inverse 2-cells"

-- internally, every 2-cell has an inverse; the statement alone carries no content
inverse-2cell : {A : Type} {a : A} (ob : Path (a ≡ a) refl refl) → Σ[ σ ∈ Path (a ≡ a) refl refl ] ob ∙ σ ≡ refl
inverse-2cell ob = sym ob , rCancel ob
