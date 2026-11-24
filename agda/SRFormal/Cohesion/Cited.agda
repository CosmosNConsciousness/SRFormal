{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Cited hypotheses (Phase E of docs/CohesivePlan.md). Each is a *type*: a result that holds in
  the model but that the synthetic theory does not prove. A development that needs one takes it
  as a parameter. Nothing is postulated.

  [My] = Myers, "Orbifolds as microlinear types in synthetic differential cohesive homotopy type
  theory", arXiv:2106.15390v2.

  ── de Rham's theorem for closed manifolds ────────────────────────────────────────────────────

  P1 uses it twice:
  • §3.1.2 (The Gauge-Fixing Lift): "On classes at a test object X it is surjective when X is a
    closed manifold, every real class having a closed representative (de~Rham's theorem), …"
  • §3.2.1 (Extraction): "Physically, this isolates the connection forms on trivial bundles."
    This reads Π_dR classes as forms modulo exact forms.
  Both hold in the model (smooth ∞-stacks, where de Rham's theorem is classical).

  Why it is a hypothesis. [My] §3.3 has, for every type X, the exact sequence
      0 → Hᵏ(X; ♭ℝ) → H^{0,k}_∇(X; ℝ) → Λ^{k+1}_cl(X) → H^{k+1}(X; ♭ℝ) → H^{1,k}_∇(X; ℝ) → ⋯
  and says (p. 39): "the surjectivity of the map Λ^{k+1}_cl(X) → H^{k+1}(X; ♭ℝ) is controlled by
  the vanishing of the map H^{k+1}(X; ♭ℝ) → H^{1,k}_∇(X; ℝ)." The vanishing is open:
      [My] Conjecture 3.3.8. "Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ) vanishes
      for all k."
  and it fails for general types: [My] Prop 3.3.6, "The de Rham theorem does not hold for the
  delooping ♭Bℝ of the discrete additive …".

  So de Rham's theorem enters here in two forms, with the implication between them proved:
  • `DeRham`: P1's form. For each closed manifold X, every class in H^{k+1}(X; ♭ℝ) has a closed
    representative.
  • `Conj-3-3-8`: [My]'s form. H^{1,k}_∇(X; ℝ) vanishes for each manifold X.
  • `conj→deRham`: [My]'s exact sequence turns the second into the first.
  The groups and the exact sequence are data of a `DeRhamSetting`, the setting of [My] §3.3; the
  predicate "X is a crisp closed smooth manifold" is a field. In the model all of it is
  [My]'s construction.
-}
module SRFormal.Cohesion.Cited where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

-- the part of [My]'s exact sequence at H^{k+1}(X; ♭ℝ):
--   Λ^{k+1}_cl(X) --per--> H^{k+1}(X; ♭ℝ) --δ--> H^{1,k}_∇(X; ℝ)
record ExactAtH♭ : Type₁ where
  field
    Λcl H♭ H1∇ : AbGroup ℓ-zero
    per : AbGroupHom Λcl H♭
    δ : AbGroupHom H♭ H1∇
    -- exactness at H♭: the kernel of δ is the image of per
    exact : (b : fst H♭) → fst δ b ≡ AbGroupStr.0g (snd H1∇) → ∥ Σ[ a ∈ fst Λcl ] fst per a ≡ b ∥₁

  -- every real class has a closed representative
  everyClassClosed : Type
  everyClassClosed = (b : fst H♭) → ∥ Σ[ a ∈ fst Λcl ] fst per a ≡ b ∥₁

  -- H^{1,k}_∇ vanishes
  vanishes : Type
  vanishes = isContr (fst H1∇)

  -- [My] p. 39: vanishing of H^{1,k}_∇ gives surjectivity
  vanishes→everyClassClosed : vanishes → everyClassClosed
  vanishes→everyClassClosed c b = exact b (isContr→isProp c _ _)

-- the setting of [My] §3.3
record DeRhamSetting : Type₂ where
  field
    -- "X is a crisp closed smooth manifold"
    ClosedManifold : Type → Type₁
    -- the exact sequence at H^{k+1}(X; ♭ℝ), for each X and k
    seq : (X : Type) (k : ℕ) → ExactAtH♭

  -- P1 §3.1.2: de Rham's theorem for closed manifolds
  DeRham : Type₁
  DeRham = (X : Type) → ClosedManifold X → (k : ℕ) → ExactAtH♭.everyClassClosed (seq X k)

  -- [My] Conj 3.3.8, restricted to closed manifolds
  Conj-3-3-8 : Type₁
  Conj-3-3-8 = (X : Type) → ClosedManifold X → (k : ℕ) → ExactAtH♭.vanishes (seq X k)

  conj→deRham : Conj-3-3-8 → DeRham
  conj→deRham c X m k = ExactAtH♭.vanishes→everyClassClosed (seq X k) (c X m k)
