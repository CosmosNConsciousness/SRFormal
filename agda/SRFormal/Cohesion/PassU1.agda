{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  One pass at U(1) on C_N, end to end (round of 9 December, item 4; card 209).

  One statement, `pass-U1 m n : PassU1 m n`, chains the existing results at the U(1) level over the
  cycle graph C_N (N = m + 1, the HIT `Cyc m` with m + 1 vertices). Every link holds in this
  --cohesion layer:

  (1) the test datum: the lifted gauge transformation θ⁽ⁿ⁾ of the winding sector A⁽ⁿ⁾, in
      turns, has winding n, computed without choice (card 196, plain cubical);
  (2) the discrete→cohesive bridge: the winding is read in the cohesive ʃU(1) (card 106's shape of
      U(1) = R/ℤ). The gauge transformation of winding w on C_N is the map
      gN = θʃ w ∘ (C_N ≃ S¹) : C_N → ʃU(1); its class in π₀(C_N → ʃU(1)) ≅ ℤ is w (cards 91, 82
      re-based), and so is the charge of the pointed map g = θʃ∙ w on S¹ that the cell reads;
  (3) the Synthesis lift at X = C_N on card 116's U(1) hexagon (card 197's record, card 204). Over
      C_N the corner P = π₀(C_N → Π♭_dR Ê) is contractible (card 143), so the constant section h = 0
      of q is a section, built here and not assumed. Every shape datum p has a gauge-fixed
      preimage O (card 197), and every gauge-fixed O is flat: θ O = h(ch p) = 0 (P3 Rem
      flatness-holds, "flatness holds dimensionally");
  (4) the intrinsic cell and [η]_O: the class e₁ of the tower's cell, evaluated on the state of g,
      is card 85's [η]_O (card 201);
  (5) [η]_O = the charge n (P3 Thm 4.6 at k = 1; cards 201, 85, 131);
  (6) Φ(−n) cancels it on 2-cells: the return 2-path σ⁻¹ has class Φ(−n), and η̄ · σ⁻¹ = refl
      (P3 Thm 3.5, Bidirectional Stability; card 201);
  (7) the regulator returns the shape datum that seeds the next pass: for the gauge-fixed O over
      p, reg^intra(σ♭) = p, where σ♭ is the flat output of O (P3 Lem roundtrip; cards 62, 120), and
      p has again a gauge-fixed preimage, so the next Synthesis can start from it.

  The regulator is card 113's reg = map₂ σε on [X, ♭G], carried to the class groups of card 116 by
  the bijections β (ClassesU1). The link between (3) and (4) is not formal: see card 209, "The
  missing link".
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua ; pathToEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Int using (ℤ ; pos ; -_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Loopspace
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.HITs.Sn using (S₊)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.WindingConstructive using (GaugeTurns ; winding ; θ⁽ⁿ⁾ ; winding-θ⁽ⁿ⁾)
open import SRFormal.CycleGraph using (Cyc ; Cyc≅S¹ ; Cyc≃S¹)
open import SRFormal.Suspension using (χ₂)
open import SRFormal.Bidirectional using ([η]O)
open import SRFormal.HexagonSynthesis using (Hexagon ; module Hexagon)
import SRFormal.Cohesion.ClassesU1
import SRFormal.Cohesion.AeqU1
import SRFormal.HexagonSynthesis as HS

module SRFormal.Cohesion.PassU1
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

-- the shape modality of the hexagon (nullification at the crisp line)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)
open import SRFormal.Cohesion.CircleClasses J♭crisp ♭crisp ∥∥crisp S¹crisp Rring r♭→ r♭← using (ʃS¹≃S¹)

-- the cell side (card 201) and the cohesive U(1) (cards 106, 82, 91 re-based)
open import SRFormal.Cohesion.Rebase J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃU1∙ ; ʃBU1∙ ; gK ; θʃ ; charge-θʃ ; π₀Map-S¹-ʃU1≅ℤ ; π₀Map-Cyc-ʃU1≅ℤ ; module Stepsʃ ; σʃ)
open import SRFormal.Cohesion.ExtractE J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (e₁)
open import SRFormal.Cohesion.CellObstruction J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (charge ; obs ; obs-e₁ ; obs-charge ; θʃ∙ ; η̄cell ; η̄cell-class ; bidirectional-cell
       ; return-path-cell ; return-cancels-cell)

-- the hexagon side (cards 116, 120, 143, 197, 204)
open import SRFormal.Cohesion.HexagonU1Bridge J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (U1-Hexagon ; U1-gaugeFixed-exists)
open import SRFormal.Cohesion.DeRhamU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (class-group-trivial)
open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (Ω³Y₄)
module C = SRFormal.Cohesion.ClassesU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
module Aq = SRFormal.Cohesion.AeqU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
module CS = Aq.CS
module H = Aq.H

------------------------------------------------------------------------
-- (2) The discrete→cohesive bridge

-- the gauge transformation of winding w on C_N, into the cohesive ʃU(1)
gN : (m : ℕ) → ℤ → Cyc m → typ ʃU1∙
gN m w = θʃ w ∘ Iso.fun (Cyc≅S¹ m)

-- its class in π₀(C_N → ʃU(1)) ≅ ℤ is w
gN-class : (m : ℕ) (w : ℤ) → Iso.fun (π₀Map-Cyc-ʃU1≅ℤ m) ∣ gN m w ∣₂ ≡ w
gN-class m w = cong (λ f → Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ f ∣₂) (funExt λ x → cong (θʃ w) (Iso.rightInv (Cyc≅S¹ m) x))
             ∙ charge-θʃ w

-- ʃ C_N ≃ S¹
ʃCyc≃S¹ : (m : ℕ) → ʃ (Cyc m) ≃ S¹
ʃCyc≃S¹ m = compEquiv (pathToEquiv (cong ʃ (ua (Cyc≃S¹ m)))) ʃS¹≃S¹

------------------------------------------------------------------------
-- (3) The Synthesis lift over C_N, with the section built from P = 0, and flatness

module _ (X : Type) where
  private
    module Hx = Hexagon (U1-Hexagon X)

  0F : fst Hx.F
  0F = AbGroupStr.0g (snd Hx.F)

  -- a section of q when the corner P = π₀(X → Π♭_dR Ê) is contractible
  section-of-contr : isContr (fst Hx.P) → HS.Section (U1-Hexagon X)
  section-of-contr cP = record
    { h = λ _ → 0F
    ; qh = λ x → isContr→isProp cP _ x
    ; h0 = refl }

  ----------------------------------------------------------------------
  -- (7) The regulator on the class groups: reg = map₂ σε (card 113), through the bijections β

  private
    -- O as a class of maps X → Ω³Y₄ (≃ BU(1)_conn)
    lowO : fst Hx.Be → ∥ (X → Ω³Y₄) ∥₂
    lowO O = invEq (C.βG.β X) O

  flat-low : (O : fst Hx.Be) → fst Hx.θ O ≡ 0F → CS.map₂ X H.θ (lowO O) ≡ CS.0g X
  flat-low O f = invEq (congEquiv (C.βg.β X))
    ( C.β-θ X (lowO O)
    ∙ cong (fst Hx.θ) (secEq (C.βG.β X) O)
    ∙ f
    ∙ sym (C.βg.β-0 X))

  -- σ♭: the flat output of a flat O (P3 eq. flat-output)
  flatOutput : (O : fst Hx.Be) → fst Hx.θ O ≡ 0F → ∥ (X → ♭ Ω³Y₄) ∥₂
  flatOutput O f = CS.flatOut X (Aq.ε-inj-G X) (lowO O) (flat-low O f)

  -- reg^intra(σ♭) ∈ Bc
  reg : (O : fst Hx.Be) → fst Hx.θ O ≡ 0F → fst Hx.Bc
  reg O f = equivFun (C.βʃG.β X) (CS.map₂ X H.σε (flatOutput O f))

  -- **P3 Lem roundtrip on the class groups**: reg(σ♭) = A O
  reg-A : (O : fst Hx.Be) (f : fst Hx.θ O ≡ 0F) → reg O f ≡ fst Hx.A O
  reg-A O f = cong (equivFun (C.βʃG.β X)) (sym (Aq.A-eq-U1 X (lowO O) (flat-low O f)))
            ∙ C.β-A X (lowO O)
            ∙ cong (fst Hx.A) (secEq (C.βG.β X) O)

------------------------------------------------------------------------
-- The pass

module _ (m : ℕ) where
  X : Type
  X = Cyc m

  private
    module Hx = Hexagon (U1-Hexagon X)

  -- P = π₀(C_N → Π♭_dR Ê) is contractible (card 143)
  cP : isContr (fst Hx.P)
  cP = class-group-trivial X ∣ ʃCyc≃S¹ m ∣₁

  -- the section h = 0 of q over C_N (card 143's P = 0)
  σ₀ : HS.Section (U1-Hexagon X)
  σ₀ = section-of-contr X cP

  GF : fst Hx.Bc → fst Hx.Be → Type
  GF = HS.GaugeFixedOver (U1-Hexagon X) σ₀

  -- every gauge-fixed O is flat: θ O = h(ch p) = h(0) = 0, since ch p = 0 in the contractible P
  -- (this uses only h0, so it holds for every section, not just σ₀)
  gf-flat : (p : fst Hx.Bc) (O : fst Hx.Be) → GF p O → fst Hx.θ O ≡ 0F X
  gf-flat p O gf = snd gf
    ∙ cong (HS.Section.h {H = U1-Hexagon X} σ₀) (isContr→isProp cP (fst Hx.ch p) (AbGroupStr.0g (snd Hx.P)))
    ∙ HS.Section.h0 {H = U1-Hexagon X} σ₀

  module _ (n : ℤ) where
    -- the test datum and the gauge transformation it gives
    w : ℤ
    w = winding (suc m) (θ⁽ⁿ⁾ m n)

    g : S₊∙ 1 →∙ ʃU1∙
    g = θʃ∙ w

    -- The pass as one type. (A product, not a record: Agda's checks on a record declaration
    -- unfold the hexagon's definitions and do not finish in reasonable time.)
    PassU1 : Type
    PassU1 =
      -- (1) the test datum: the lifted gauge transformation of A⁽ⁿ⁾ on C_N has winding n
        (w ≡ n)
      -- (2) discrete → cohesive: the cohesive gauge transformation on C_N, and the pointed one
      -- on S¹ that the cell reads, both have charge n
      × (Iso.fun (π₀Map-Cyc-ʃU1≅ℤ m) ∣ gN m w ∣₂ ≡ n)
      × (charge g ≡ n)
      -- (3) the Synthesis lift: every shape datum p has a gauge-fixed preimage over C_N, and
      -- every gauge-fixed preimage is flat
      × ((p : fst Hx.Bc) → ∥ Σ[ O ∈ fst Hx.Be ] GF p O ∥₁)
      × ((p : fst Hx.Bc) (O : fst Hx.Be) → GF p O → fst Hx.θ O ≡ 0F X)
      -- (4) the intrinsic cell: its class e₁, evaluated on the state of g, is [η]_O
      × (obs e₁ g ≡ [η]O (gK g))
      -- (5) [η]_O is the charge n (Thm 4.6 at k = 1), and so is the class of its 2-loop η̄
      × (Iso.fun (fst χ₂) (obs e₁ g) ≡ n)
      × (Stepsʃ.Ψf ∣ η̄cell g ∣₂ ≡ n)
      -- (6) Bidirectional Stability: σ⁻¹ has class Φ(−n), and it cancels η̄ on 2-cells
      × (∣ sym (σʃ g) ∣₂ ≡ Stepsʃ.Φf (- n))
      × (·π 1 ∣ η̄cell g ∣₂ ∣ sym (σʃ g) ∣₂ ≡ 1π 2)
      × (η̄cell g ∙ sym (σʃ g) ≡ refl)
      -- (7) the regulator returns the shape datum p, and p seeds the next Synthesis
      × ((p : fst Hx.Bc) (O : fst Hx.Be) (gf : GF p O) → reg X O (gf-flat p O gf) ≡ p)
      × ((p : fst Hx.Bc) (O : fst Hx.Be) (gf : GF p O)
          → ∥ Σ[ O' ∈ fst Hx.Be ] GF (reg X O (gf-flat p O gf)) O' ∥₁)

    -- **the end-to-end U(1) pass**
    pass-U1 : PassU1
    pass-U1 =
        winding-θ⁽ⁿ⁾ m n
      , gN-class m w ∙ winding-θ⁽ⁿ⁾ m n
      , charge-θʃ w ∙ winding-θ⁽ⁿ⁾ m n
      , U1-gaugeFixed-exists X σ₀
      , gf-flat
      , obs-e₁ g
      , obs-charge g ∙ charge-θʃ w ∙ winding-θ⁽ⁿ⁾ m n
      , η̄cell-class g ∙ charge-θʃ w ∙ winding-θ⁽ⁿ⁾ m n
      , return-path-cell g ∙ cong (λ k → Stepsʃ.Φf (- k)) (charge-θʃ w ∙ winding-θ⁽ⁿ⁾ m n)
      , return-cancels-cell g
      , bidirectional-cell g
      , (λ p O gf → reg-A X O (gf-flat p O gf) ∙ fst gf)
      , (λ p O gf → U1-gaugeFixed-exists X σ₀ (reg X O (gf-flat p O gf)))
