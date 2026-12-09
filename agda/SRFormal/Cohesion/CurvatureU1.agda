{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P3 Rem flatness-holds: the curvature corner over the 1-dimensional base (card 211).

  "In the U(1) sector, flatness holds dimensionally: since θ extracts a curvature 2-form and the
  base C_N (limiting to S¹) is 1-dimensional, ♭_dR Ê_ω evaluated there vanishes identically,
  independent of n." And of the residual ε_O = θ(O) − h(ch(u(O))): "it vanishes identically over
  the one-dimensional base."

  The curvature corner of card 116's U(1) hexagon at a test type X is F(X) = π₀(X → g), with g the
  infinitesimal remainder fib(♭B → B) of B = B(BU(1)_conn) ([My] Def 2.3.1; ♭_dR of the hexagon).
  Proved here, from the cohesion axioms alone (no form classifier):

  • ♭g = ∗ (`♭g-contr`), for the hexagon of any crisp pointed connected BG;
  • every crisp map S¹ → g, and every crisp map C_N → g, is constant (`crisp-S¹-null`,
    `crisp-Cyc-null`): C_N is discrete, so a crisp map factors through ♭g;
  • so the class in F(C_N) of every crisp curvature datum is 0 (`curvature-zero`), the curvature
    θ O of every crisp state O = [f] over C_N is 0 (`flat-crisp`), for every state and not only
    the gauge-fixed ones, and the residual ε_O = θ O − h(ch(A O)) of every crisp state vanishes,
    for every gauge-fixing section h (`residual-zero`).

  What is not proved, and why: F(C_N) = 0 as a type. F(C_N) has π₀(g) as a retract, by the
  constant maps (`F-retract`), so F(C_N) = 0 would force π₀(g) = 0. Under Myers' form classifiers
  (`FormResolution`, LongExact), π₀(g) is Λ¹/d₀U(1) ≅ the closed 2-forms, which in the intended
  model is the sheaf Ω²_cl, non-zero on probes of dimension ≥ 2. The base C_N here is discrete:
  maps C_N → g are N-tuples of points of g, and "the base is 1-dimensional" has no formal content
  for it. The vanishing is at the level of crisp (global) points, where it comes from ♭g = ∗,
  i.e. the probe of a global point is 0-dimensional, not from the dimension of the base.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.HITs.S1 using (S¹)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.FinData using (zero)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import SRFormal.CycleGraph using (Cyc ; v ; Cyc≃S¹)
open import SRFormal.HexagonSynthesis using (Hexagon ; module Hexagon)
import SRFormal.HexagonSynthesis as HS
open import SRFormal.Cohesion.Cited
import SRFormal.Cohesion.ClassesU1

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)

module SRFormal.Cohesion.CurvatureU1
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

open import SRFormal.Cohesion.FlatFib J♭crisp ♭crisp using (♭-discrete ; flat-fib)
open import SRFormal.Cohesion.Discrete J♭crisp S¹crisp using (isEquiv-εS¹)

module Generic (@♭ BG : Type) (@♭ pt : BG) (@♭ conn : Conn BG) where
  open import SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← BG pt conn using (g ; g₀)

  private
    ♭ε≡ε : (u : ♭ (♭ BG)) → ♭-map (ε {A = BG}) u ≡ ε u
    ♭ε≡ε = ♭-ind (λ u → ♭-map ε u ≡ ε u) aux
      where
      aux : (@♭ w : ♭ BG) → con (ε w) ≡ w
      aux = fst (♭crisp (λ w → Path (♭ BG) (con (ε w)) w) (λ _ → refl))

    ♭ε-equiv : isEquiv (♭-map (ε {A = BG}))
    ♭ε-equiv = subst isEquiv (sym (funExt ♭ε≡ε)) ♭-discrete

  -- **♭g = ∗**: the infinitesimal remainder has no crisp points but the base point
  ♭g-contr : isContr (♭ g)
  ♭g-contr = isOfHLevelRespectEquiv 0 (invEquiv (flat-fib ε pt)) (equiv-proof ♭ε-equiv (con pt))

  -- **a crisp map from the (discrete) circle into g is constant**
  crisp-S¹-null : (@♭ h : S¹ → g) (x : S¹) → h x ≡ g₀
  crisp-S¹-null h x =
      cong h (sym (secEq (ε , isEquiv-εS¹) x))
    ∙ sym (ε-natural h (invEq (ε , isEquiv-εS¹) x))
    ∙ cong ε (isContr→isProp ♭g-contr (♭-map h (invEq (ε , isEquiv-εS¹) x)) (con g₀))

------------------------------------------------------------------------
-- At U(1) over C_N: card 116's hexagon of B(BU(1)_conn) = Ω²Y₄

open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (ΩY₄ ; connΩ²₄ ; Ω³Y₄)
open import SRFormal.Cohesion.HexagonU1Bridge J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (U1-Hexagon)
module C = SRFormal.Cohesion.ClassesU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
module HL = C.D3.L
open Generic (Path ΩY₄ refl refl) refl connΩ²₄ using (♭g-contr ; crisp-S¹-null)

module _ (@♭ m : ℕ) where
  private
    X = Cyc m
    module Hx = Hexagon (U1-Hexagon X)

  -- **a crisp map C_N → g (a crisp curvature datum on the base) is constant**
  crisp-Cyc-null : (@♭ f : X → HL.g) (x : X) → f x ≡ HL.g₀
  crisp-Cyc-null f x = cong f (sym (retEq (Cyc≃S¹ m) x))
    ∙ crisp-S¹-null (f ∘ invEq (Cyc≃S¹ m)) (equivFun (Cyc≃S¹ m) x)

  -- **its class in the curvature corner F(C_N) = π₀(C_N → ♭_dR Ê) is zero**
  curvature-zero : (@♭ f : X → HL.g) → equivFun (C.βg.β X) ∣ f ∣₂ ≡ AbGroupStr.0g (snd Hx.F)
  curvature-zero f = cong (λ k → equivFun (C.βg.β X) ∣ k ∣₂) (funExt (crisp-Cyc-null f)) ∙ C.βg.β-0 X

  -- **the curvature θ O of every crisp state O = [f] over C_N vanishes** (P3 Rem flatness-holds)
  flat-crisp : (@♭ f : X → Ω³Y₄) → fst Hx.θ (equivFun (C.βG.β X) ∣ f ∣₂) ≡ AbGroupStr.0g (snd Hx.F)
  flat-crisp f = sym (C.β-θ X ∣ f ∣₂) ∙ curvature-zero (HL.θ ∘ f)

  -- F(C_N) has π₀(g) as a retract (the constant maps): F(C_N) = 0 would force π₀(g) = 0
  F-retract : isContr (fst Hx.F) → isContr ∥ HL.g ∥₂
  F-retract c = isContrRetract (ST.map (λ y (_ : X) → y)) (ST.map (λ k → k (v zero)))
    (ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl))
    (isOfHLevelRespectEquiv 0 (invEquiv (C.βg.β X)) c)

  -- **the residual ε_O = θ O − h(ch(A O)) of every crisp state over C_N is 0**, for every
  -- gauge-fixing section h (P3 Rem flatness-holds, last paragraph; P1 Thm 3.4)
  residual : HS.Section (U1-Hexagon X) → fst Hx.Be → fst Hx.F
  residual σ O = AbGroupStr._-_ (snd Hx.F) (fst Hx.θ O)
    (HS.Section.h {H = U1-Hexagon X} σ (fst Hx.ch (fst Hx.A O)))

  residual-zero : (σ : HS.Section (U1-Hexagon X)) (@♭ f : X → Ω³Y₄)
    → residual σ (equivFun (C.βG.β X) ∣ f ∣₂) ≡ AbGroupStr.0g (snd Hx.F)
  residual-zero σ f =
      cong₂ (AbGroupStr._-_ (snd Hx.F)) θ0
        ( cong (HS.Section.h {H = U1-Hexagon X} σ)
            (sym (Hx.square O) ∙ cong (fst Hx.q) θ0 ∙ IsGroupHom.pres1 (snd Hx.q))
        ∙ HS.Section.h0 {H = U1-Hexagon X} σ)
    ∙ AbGroupStr.+InvR (snd Hx.F) (AbGroupStr.0g (snd Hx.F))
    where
    O = equivFun (C.βG.β X) ∣ f ∣₂
    θ0 = flat-crisp f
