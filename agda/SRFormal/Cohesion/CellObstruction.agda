{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P3 Thm 3.5 (Bidirectional Stability) at U(1), on the tower's cell (round of 9 December; card 201).

  Card 124 constructs the intrinsic cell of the U(1) level concretely: restriction along the cover
  Bπ : BR → BU(1), at the discrete test object K = ʃBU(1) (`cell Bπ Kfam`). Its extracted
  invariant is E = π₀ fib(cell) over the constant map, with the trivial element e₀ and the class
  e₁ of the shape unit (P1's id_{π₁G}); E ≃ ℤ with e₁ ↦ 1. Under `fib≃` an element of the fibre is
  a pointed self-map of ʃBU(1), e₁ the identity and e₀ the constant map.

  Card 85 defines the obstruction on a state from the gauge transformation g alone:
  [η]_O := (ε ∘ Σg)*ι ∈ H²(S²). Here the state of charge n is the shape of the U(1)-bundle on S²
  clutched by g, `state g = ε ∘ Σg : S² → ʃBU(1)` (through K(ℤ,2) ≃∙ ʃBU(1)), and the cell's class
  e ∈ E is evaluated on it by composition, `obs e g`. Then
  • `obs-e₁`     : obs e₁ g ≡ [η]_O(g): the class of the tower's cell, evaluated on the state, is
                   card 85's [η]_O;
  • `obs-e₀`     : obs e₀ g ≡ 0, and `obs-separates`: for charge ≠ 0 the two differ;
  • `obs-charge` : the class is the charge of g in π₀(S¹ → ʃU(1)) ≅ ℤ;
  • `bidirectional-cell` : η̄ · σ⁻¹ = refl in Ω²ʃBU(1), with η̄ the 2-loop of the cell's class.
  The witness of P3 Cor 4.9 (card 131) is restated in ʃBU(1), the corner on which `halting-U1`
  holds (`witness-cell`, `halting-corner`).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int using (ℤ ; pos ; -_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.S1 using (base)
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.Truncation as Tr using (hLevelTrunc∙ ; ∣_∣ₕ)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK ; coHomK-ptd ; coHom)
open import Cubical.ZCohomology.GroupStructure using (0ₖ ; 0ₕ)

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.TowerCells using (cell)
open import SRFormal.Suspension using (χ₂)
open import SRFormal.LargeGauge using (θ)
open import SRFormal.Bidirectional using (ε ; Σg ; [η]O ; [σ] ; class-equation ; class-is-charge)

module SRFormal.Cohesion.CellObstruction
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.U1Fibre Rring char0 using (Bπ)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (y₀ ; ʃBU∙ ; ʃBU-isConnected)
open import SRFormal.Cohesion.ExtractE J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (K ; Kfam ; E ; e₀ ; e₁ ; fib≃ ; fib≃-σ ; fib≃-const)
open import SRFormal.Cohesion.Rebase J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃU1∙ ; ʃBU1∙ ; ʃU1≃∙S¹ ; coHomK₂≃∙ʃBU1 ; gK ; charge-gK ; π₀Map-S¹-ʃU1≅ℤ ; θʃ ; charge-θʃ
       ; module Stepsʃ ; σʃ ; σʃ⁻¹-class)
open import SRFormal.Cohesion.TowerRegulator J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (halting-U1)

------------------------------------------------------------------------
-- The corner and the state

-- K(ℤ,2) ≃ ʃBU(1), the corner of the U(1) level (card 108); kept opaque so that conversion
-- checking does not unfold it
opaque
  φ : coHomK 2 ≃ K
  φ = fst coHomK₂≃∙ʃBU1

  φ-pt : equivFun φ (0ₖ 2) ≡ y₀
  φ-pt = snd coHomK₂≃∙ʃBU1

-- the charge of a gauge transformation g : S¹ →∙ ʃU(1)
charge : S₊∙ 1 →∙ ʃU1∙ → ℤ
charge g = Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂

-- the state of charge n: the shape of the U(1)-bundle on S² clutched by g
state : S₊∙ 1 →∙ ʃU1∙ → S₊ 2 → K
state g = equivFun φ ∘ ε ∘ Σg (gK g)

------------------------------------------------------------------------
-- The class of the cell, evaluated on the state

private
  Fib : Type
  Fib = fiber (cell Bπ Kfam) (λ _ → y₀)

  -- a self-map of ʃBU(1) acts on the state by composition (stated pointwise, so that the
  -- endpoints below match syntactically)
  obsFun : (K → K) → S₊∙ 1 →∙ ʃU1∙ → coHom 2 (S₊ 2)
  obsFun h g = ∣ (λ x → invEq φ (h (state g x))) ∣₂

  obsFib : Fib → S₊∙ 1 →∙ ʃU1∙ → coHom 2 (S₊ 2)
  obsFib x g = obsFun (fst (equivFun fib≃ x)) g

-- an element e of E acts on the state by composition with its pointed self-map of ʃBU(1)
obs : E → S₊∙ 1 →∙ ʃU1∙ → coHom 2 (S₊ 2)
obs = ST.rec (isSetΠ λ _ → squash₂) obsFib

-- **the class of the tower's cell (the shape unit, P1's id_{π₁G}), evaluated on the state, is
-- card 85's [η]_O**
obs-e₁ : (g : S₊∙ 1 →∙ ʃU1∙) → obs e₁ g ≡ [η]O (gK g)
obs-e₁ g = cong (λ h → obsFun h g) fib≃-σ
         ∙ cong ∣_∣₂ (funExt λ x → retEq φ (ε (Σg (gK g) x)))

-- the trivial element gives the trivial class
obs-e₀ : (g : S₊∙ 1 →∙ ʃU1∙) → obs e₀ g ≡ 0ₕ 2
obs-e₀ g = cong (λ h → obsFun h g) fib≃-const
         ∙ cong ∣_∣₂ (funExt λ _ → cong (invEq φ) (sym φ-pt) ∙ retEq φ (0ₖ 2))

-- **the class is the charge**
obs-charge : (g : S₊∙ 1 →∙ ʃU1∙) → Iso.fun (fst χ₂) (obs e₁ g) ≡ charge g
obs-charge g = cong (Iso.fun (fst χ₂)) (obs-e₁ g) ∙ class-is-charge (gK g) ∙ charge-gK g

-- for a non-zero charge, the cell's class is non-trivial on the state
obs-separates : (g : S₊∙ 1 →∙ ʃU1∙) → ¬ (charge g ≡ pos 0) → ¬ (obs e₁ g ≡ obs e₀ g)
obs-separates g ne p = ne (sym (obs-charge g) ∙ cong (Iso.fun (fst χ₂)) (p ∙ obs-e₀ g)
                         ∙ IsGroupHom.pres1 (snd χ₂))

------------------------------------------------------------------------
-- Bidirectional Stability on the cell (P3 Thm 3.5, Steps 2′ and 3), in Ω²ʃBU(1)

module _ (g : S₊∙ 1 →∙ ʃU1∙) where

  -- the obstruction 2-loop of the cell: the 2-loop of its class on the state
  η̄cell : typ ((Ω^ 2) ʃBU1∙)
  η̄cell = Stepsʃ.loopOf (Iso.fun (fst χ₂) (obs e₁ g))

  -- it has class n, the charge of g
  η̄cell-class : Stepsʃ.Ψf ∣ η̄cell ∣₂ ≡ charge g
  η̄cell-class = Stepsʃ.loopOf-has-class _ ∙ obs-charge g

  opaque
    unfolding σʃ

    -- **Step 3 on the cell: the obstruction 2-loop of the cell composed with the return 2-path
    -- σ⁻¹ is refl_refl**
    bidirectional-cell : η̄cell ∙ sym (σʃ g) ≡ refl
    bidirectional-cell = Stepsʃ.loop-sym-cancel
      (cong (Iso.fun (fst χ₂)) (obs-e₁ g ∙ sym (class-equation (gK g))))

  -- the return 2-cell σ⁻¹ has class Φ(−n) (card 127, in ʃBU(1))
  return-path-cell : ∣ sym (σʃ g) ∣₂ ≡ Stepsʃ.Φf (- charge g)
  return-path-cell = sym (Iso.leftInv (fst Stepsʃ.Ψ) ∣ sym (σʃ g) ∣₂) ∙ cong Stepsʃ.Φf (σʃ⁻¹-class g)

  -- Φ(n) · Φ(−n) = 1, realized by the cell's 2-loop and the return 2-path
  return-cancels-cell : ·π 1 ∣ η̄cell ∣₂ ∣ sym (σʃ g) ∣₂ ≡ 1π 2
  return-cancels-cell = cong ∣_∣₂ bidirectional-cell

------------------------------------------------------------------------
-- P3 Cor 4.9 (the witness, card 131) in ʃBU(1), and the halting corner

-- the winding-n gauge transformation, into ʃU(1), based
θʃ∙ : ℤ → S₊∙ 1 →∙ ʃU1∙
θʃ∙ n = θʃ n , cong (invEq (fst ʃU1≃∙S¹)) (sym (snd ʃU1≃∙S¹)) ∙ retEq (fst ʃU1≃∙S¹) (pt ʃU1∙)

-- **for θ⁽ⁿ⁾: the charge is n, the return 2-cell has class Φ(−n), and it cancels the cell's
-- obstruction**
witness-cell : (n : ℤ)
  → (charge (θʃ∙ n) ≡ n)
  × (∣ sym (σʃ (θʃ∙ n)) ∣₂ ≡ Stepsʃ.Φf (- n))
  × (·π 1 ∣ η̄cell (θʃ∙ n) ∣₂ ∣ sym (σʃ (θʃ∙ n)) ∣₂ ≡ 1π 2)
witness-cell n = charge-θʃ n
  , return-path-cell (θʃ∙ n) ∙ cong (λ m → Stepsʃ.Φf (- m)) (charge-θʃ n)
  , return-cancels-cell (θʃ∙ n)

-- the witness lives in the corner on which `halting-U1` holds: it is the same pointed type
witness-corner : ʃBU1∙ ≡ ʃBU∙
witness-corner = refl

-- the corner is 2-truncated, so halting gives K(ℤ,2) ≃∙ ʃBU(1) itself
private
  ʃBU-lvl : isOfHLevel 4 K
  ʃBU-lvl = isOfHLevelRespectEquiv 4 φ (Tr.isOfHLevelTrunc 4)

  unit≃ : hLevelTrunc∙ 4 ʃBU∙ ≃∙ ʃBU∙
  unit≃ = isoToEquiv (iso (Tr.rec ʃBU-lvl (λ x → x)) ∣_∣ₕ (λ _ → refl)
            (Tr.elim (λ _ → isOfHLevelPath 4 (Tr.isOfHLevelTrunc 4) _ _) (λ _ → refl))) , refl

halting-corner : EM∙ ℤAbGroup 2 ≃∙ ʃBU1∙
halting-corner = compEquiv∙ halting-U1 unit≃
