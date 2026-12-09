{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  One pass at U(1) on C_N, end to end (card 209; restated as one composite in card 210).

  One statement, `pass-U1 m Θ : PassU1 m Θ`, chains the existing results at the U(1) level over
  the cycle graph C_N (N = m + 1, the HIT `Cyc m`), for a lifted gauge transformation Θ of C_N
  with values in the line R (P2 Def 6.9). Every link holds in this --cohesion layer, and the
  links pass through one state:

  (3) the Synthesis lift at X = C_N on card 116's U(1) hexagon. Over C_N the corners
      P = π₀(C_N → Π♭_dR Ê) (card 143) and Bc = π₀(C_N → ʃBU(1)_conn) are contractible, so the
      constant section h = 0 of q is a section and the Synthesis map S p := O₀ is a Synthesis
      map (card 197's record), with O₀ = [f₀] the class of the trivial state f₀ (trivial
      bundle, trivial connection). Every gauge-fixed O is flat (P3 Rem flatness-holds);
  (1) the lift: Θ gives an R-valued lift ℓ of the same f₀ along BR → BU(1) (LiftU1, card 210),
      and the integer read off ℓ is the winding w(Θ) = (Θ_N − Θ_0)/2π of Def 6.9;
  (2) the discrete→cohesive bridge: ℓ's class in π₀(C_N → ʃU(1)) is that of the gauge
      transformation gN of winding n := (the integer read off ℓ), and the pointed map
      g = θʃ∙ n on S¹ that the cell reads has charge n;
  (4) the intrinsic cell and [η]_O: e₁ evaluated on the state of g is card 85's [η]_O (card 201);
  (5) [η]_O = n (P3 Thm 4.6 at k = 1): the charge read in part (5) is the winding of the lift ℓ
      of the state S produced in part (3);
  (6) Φ(−n) cancels it on 2-cells (P3 Thm 3.5; card 201);
  (7) the regulator returns the shape datum: reg^intra(σ♭(O₀)) = p (P3 Lem roundtrip), and S
      starts the next pass from it.

  The harmonic θ⁽ⁿ⁾ of the winding sector A⁽ⁿ⁾ is one such Θ when 1/N exists in R (LiftU1
  `HarmonicR`, under the ℚ-algebra hypothesis, ledger group (c)); the charge read off its lift is
  n (`wind-θR⁽ⁿ⁾`), the winding of card 196's θ⁽ⁿ⁾ in ℚ.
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
open import SRFormal.CycleGraph using (Cyc ; Cyc≃S¹)
open import SRFormal.EMRecognition using (isConnected→Conn)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Nullification using (∣_∣ ; isNull-Null)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedRetract ; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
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
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.CircleClasses J♭crisp ♭crisp ∥∥crisp S¹crisp Rring r♭→ r♭← using (ʃS¹≃S¹ ; circle-classes)

-- the lift along BR → BU(1) and its winding (card 210)
open import SRFormal.Cohesion.LiftU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (GaugeR ; windingR ; f₀ ; LiftR ; liftθ ; wind ; windℤ ; gN ; gN-class ; wind-liftθ ; wind-liftθ-class)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (ʃBU1conn≃∙K₂)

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
open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (Ω³Y₄ ; Ω³Y₄≃BU1conn)
module C = SRFormal.Cohesion.ClassesU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
module Aq = SRFormal.Cohesion.AeqU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
module CS = Aq.CS
module H = Aq.H

------------------------------------------------------------------------
-- C_N as a circle test object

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

  ----------------------------------------------------------------------
  -- Bc = π₀(C_N → ʃBU(1)_conn) is contractible: ʃBU(1)_conn ≃ K(ℤ,2) and H²(S¹; ℤ) = 0

  private
    ʃG≃K₂ : ʃ Ω³Y₄ ≃ EM ℤAbGroup 2
    ʃG≃K₂ = compEquiv (pathToEquiv (cong ʃ (ua Ω³Y₄≃BU1conn))) (invEquiv (fst ʃBU1conn≃∙K₂))

    ʃG-conn3 : isConnected 3 (ʃ Ω³Y₄)
    ʃG-conn3 = isConnectedRetract 3 (equivFun ʃG≃K₂) (invEq ʃG≃K₂) (retEq ʃG≃K₂) (isConnectedEM {G' = ℤAbGroup} 2)

    z₀ : ʃ Ω³Y₄
    z₀ = ∣ refl ∣

  Bc-contr : isContr (fst Hx.Bc)
  Bc-contr = isOfHLevelRespectEquiv 0 (C.βʃG.β X)
    (circle-classes (isNull-Null S) z₀ (isConnected→Conn 1 ʃG-conn3)
      (isConnected→Conn 0 (isConnectedPath 2 ʃG-conn3 z₀ z₀)) X ∣ ʃCyc≃S¹ m ∣₁)

  ----------------------------------------------------------------------
  -- The Synthesis map over C_N, and its state O₀ = [f₀]

  -- the class of the trivial state f₀ (trivial bundle, trivial connection) in Be = π₀(C_N → BU(1)_conn)
  O₀ : fst Hx.Be
  O₀ = equivFun (C.Being≃Be X) ∣ f₀ X ∣₂

  O₀-unit : O₀ ≡ AbGroupStr.0g (snd Hx.Be)
  O₀-unit = C.Being≃Be-0 X

  O₀-gf : (p : fst Hx.Bc) → GF p O₀
  O₀-gf p = isContr→isProp Bc-contr (fst Hx.A O₀) p
          , cong (fst Hx.θ) O₀-unit ∙ IsGroupHom.pres1 (snd Hx.θ)
          ∙ sym (HS.Section.h0 {H = U1-Hexagon X} σ₀)
          ∙ cong (HS.Section.h {H = U1-Hexagon X} σ₀) (isContr→isProp cP (AbGroupStr.0g (snd Hx.P)) (fst Hx.ch p))

  -- **the Synthesis lift** over C_N: S p = O₀ for every shape datum p (card 197's record)
  synth : HS.SynthesisMap (U1-Hexagon X) σ₀
  synth = record { S = λ _ → O₀ ; gf = O₀-gf ; S0 = O₀-unit }

  Synth : fst Hx.Bc → fst Hx.Be
  Synth = HS.SynthesisMap.S {H = U1-Hexagon X} {σ = σ₀} synth

  module _ (Θ : GaugeR (suc m)) where
    -- the lift of the state f₀ (whose class S produces) given by Θ, and the integer read off it
    ℓ : LiftR (f₀ X)
    ℓ = liftθ m Θ

    n : ℤ
    n = windℤ m ℓ

    g : S₊∙ 1 →∙ ʃU1∙
    g = θʃ∙ n

    -- The pass as one type. (A product, not a record: Agda's checks on a record declaration
    -- unfold the hexagon's definitions and do not finish in reasonable time.)
    PassU1 : Type
    PassU1 =
      -- (3) the Synthesis lift: S is a Synthesis map over C_N; the state it produces, for every
      -- shape datum p, is the class of f₀; every gauge-fixed state is flat
        ((p : fst Hx.Bc) → GF p (Synth p))
      × ((p : fst Hx.Bc) → Synth p ≡ equivFun (C.Being≃Be X) ∣ f₀ X ∣₂)
      × ((p : fst Hx.Bc) (O : fst Hx.Be) → GF p O → fst Hx.θ O ≡ 0F X)
      -- (1) P2 Def 6.9: ℓ lifts f₀ along BR → BU(1), and the integer read off it is
      -- w(Θ) = (Θ_N − Θ_0)/2π
      × (n ≡ windingR (suc m) Θ)
      -- (2) discrete → cohesive: ℓ's class in π₀(C_N → ʃU(1)) is that of the gauge transformation
      -- of winding n, and the pointed map g on S¹ that the cell reads has charge n
      × (wind ℓ ≡ ∣ gN m n ∣₂)
      × (charge g ≡ n)
      -- (4) the intrinsic cell: its class e₁, evaluated on the state of g, is [η]_O
      × (obs e₁ g ≡ [η]O (gK g))
      -- (5) the charge read off [η]_O (Thm 4.6 at k = 1) is the winding of the lift ℓ, and so is
      -- the class of its 2-loop η̄
      × (Iso.fun (fst χ₂) (obs e₁ g) ≡ windℤ m ℓ)
      × (Stepsʃ.Ψf ∣ η̄cell g ∣₂ ≡ windℤ m ℓ)
      -- (6) Bidirectional Stability: σ⁻¹ has class Φ(−n), and it cancels η̄ on 2-cells
      × (∣ sym (σʃ g) ∣₂ ≡ Stepsʃ.Φf (- n))
      × (·π 1 ∣ η̄cell g ∣₂ ∣ sym (σʃ g) ∣₂ ≡ 1π 2)
      × (η̄cell g ∙ sym (σʃ g) ≡ refl)
      -- (7) the regulator returns the shape datum p from the state S produced, and S starts the
      -- next pass from it; the same holds for every gauge-fixed state
      × ((p : fst Hx.Bc) → reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p)) ≡ p)
      × ((p : fst Hx.Bc) → GF (reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p))) (Synth (reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p)))))
      × ((p : fst Hx.Bc) (O : fst Hx.Be) (gf : GF p O) → reg X O (gf-flat p O gf) ≡ p)

    -- the parts, each with its type (assembling the tuple from named parts keeps checking fast)
    private
      p3a : (p : fst Hx.Bc) → GF p (Synth p)
      p3a = O₀-gf
      p3b : (p : fst Hx.Bc) → Synth p ≡ equivFun (C.Being≃Be X) ∣ f₀ X ∣₂
      p3b _ = refl
      p3c : (p : fst Hx.Bc) (O : fst Hx.Be) → GF p O → fst Hx.θ O ≡ 0F X
      p3c = gf-flat
      p1 : n ≡ windingR (suc m) Θ
      p1 = wind-liftθ m Θ
      p2a : wind ℓ ≡ ∣ gN m n ∣₂
      p2a = wind-liftθ-class m Θ ∙ cong (λ k → ∣ gN m k ∣₂) (sym (wind-liftθ m Θ))
      p2b : charge g ≡ n
      p2b = charge-θʃ n
      p4 : obs e₁ g ≡ [η]O (gK g)
      p4 = obs-e₁ g
      p5a : Iso.fun (fst χ₂) (obs e₁ g) ≡ windℤ m ℓ
      p5a = obs-charge g ∙ charge-θʃ n
      p5b : Stepsʃ.Ψf ∣ η̄cell g ∣₂ ≡ windℤ m ℓ
      p5b = η̄cell-class g ∙ charge-θʃ n
      p6a : ∣ sym (σʃ g) ∣₂ ≡ Stepsʃ.Φf (- n)
      p6a = return-path-cell g ∙ cong (λ k → Stepsʃ.Φf (- k)) (charge-θʃ n)
      p6b : ·π 1 ∣ η̄cell g ∣₂ ∣ sym (σʃ g) ∣₂ ≡ 1π 2
      p6b = return-cancels-cell g
      p6c : η̄cell g ∙ sym (σʃ g) ≡ refl
      p6c = bidirectional-cell g
      p7a : (p : fst Hx.Bc) → reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p)) ≡ p
      p7a p = reg-A X (Synth p) (gf-flat p (Synth p) (O₀-gf p)) ∙ fst (O₀-gf p)
      p7b : (p : fst Hx.Bc) → GF (reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p))) (Synth (reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p))))
      p7b p = O₀-gf (reg X (Synth p) (gf-flat p (Synth p) (O₀-gf p)))
      p7c : (p : fst Hx.Bc) (O : fst Hx.Be) (gf : GF p O) → reg X O (gf-flat p O gf) ≡ p
      p7c p O gf = reg-A X O (gf-flat p O gf) ∙ fst gf

    -- **the end-to-end U(1) pass, as one composite**
    pass-U1 : PassU1
    pass-U1 = p3a , p3b , p3c , p1 , p2a , p2b , p4 , p5a , p5b , p6a , p6b , p6c , p7a , p7b , p7c
