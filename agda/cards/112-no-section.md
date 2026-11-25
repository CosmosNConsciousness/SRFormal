# Card 112 — q has no section as a morphism (P1 §3.3.2); the hexagon at U(1)

**Status:** proved. In general for crisp higher groups, and at U(1) with no crispness condition on
the section. Checked with `--cubical --safe --guardedness --cohesion`. No postulates.

**Paper reference:** P1 §3.3.2 (Synthesis and Analysis on Classes): "Recall from §3.1.2 that the
gauge-fixing lift selects a curvature representative of each real characteristic class, that is,
a section of q. No such section exists as a morphism h : Π♭_dR Ê_ω → ♭_dR Ê_ω with q ∘ h ≃ id
unless Π♭_dR Ê_ω ≃ 0." And P1 §3.1.2: "It is not canonically split, and it admits no splitting
as a morphism of objects." [My] = Myers, arXiv:2106.15390v2, Prop 2.3.8. Stage 14 brief, c4.

**Agda files:** `agda/SRFormal/Cohesion/Hexagon.agda` (general), `HexagonU1.agda` (U(1))

## Agda statements

```agda
-- general, for a crisp higher group (card 110's setting); q = σg : g → ʃg
♭g-contr : isContr (♭ g)                                       -- [My] Prop 2.3.8, ♭g = ∗
no-crisp-section : (@♭ h : ʃ g → g) → ((y : ʃ g) → σg (h y) ≡ y) → isContr (ʃ g)
Ωʃg≃♭G∞ : Path (ʃ g) ∣ g₀ ∣ ∣ g₀ ∣ ≃ ♭ G∞
isSet-g : (BG a groupoid) → ((−)♭ : ♭G → G injective) → isSet g
no-section : … → ¬ isProp (♭ G∞) → ¬ (Σ[ s ∈ (ʃ g → g) ] ((y : ʃ g) → σg (s y) ≡ y))
-- at BG = BU(1)
isSet-gU : isSet g                 -- (−)♭ : ♭U(1) → U(1) is injective (card 109, exactness)
♭G∞-not-prop : ¬ isProp (♭ G∞)     -- ʃG ≃ S¹ has a loop that is not refl
no-sectionU : ¬ (Σ[ s ∈ (ʃ g → g) ] ((y : ʃ g) → σg (s y) ≡ y))
```

## Differences from the paper

1. **The general statement is P1's,** for [My]'s unstable hexagon. "As a morphism" is read as
   "crisp" (a global map). The proof is P1's in modal form: a crisp h factors through ♭g, and ♭g
   is contractible ([My] Prop 2.3.8), so id_{ʃg} factors through a point. P1 uses Disc ⊣ Γ and
   Γ♭_dR Ê ≃ 0.
2. **At U(1) it is stronger:** no section at all, crisp or not. A section would make Ω(ʃg) ≃ ♭G∞ a
   proposition, but ♭G∞ has two distinct crisp points. This uses that g is a set, which needs the
   resolution (3.1.1) to be exact at ♭U(1) (card 109).
3. **Restricted: unstable** (crisp higher groups, not Ê_ω ∈ Stab(𝓔_ω)), and at degree 1 (G = U(1))
   rather than P1's BⁿU(1)_conn.
4. **Axioms used:** crisp Id-, ♭- and truncation-induction, and R♭ in both directions. At U(1) also
   crisp S¹-induction, R with characteristic 0, and the form resolution's exactness at ♭U(1).

**Sign-off:** ☐ approved ☐ changes requested
