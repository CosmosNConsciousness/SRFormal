# Card 113 — Exactness of the class sequences from the fracture squares

**Status:** proved, as statements about pointed sets, for every test type X and every crisp higher
group. Checked with `--cubical --safe --guardedness --cohesion`. No postulates.

**Paper reference:** P1 §3.3 (Spectral Realization on classes). The exactness that Stage 6 takes
as hypotheses (Lean card 54, `Hexagon` in `Classes/Basic.lean`). P1 §2.3: "The hexagon is homotopy
exact: its two interior squares are homotopy pullbacks, … and its top and bottom outer sequences
are long homotopy fiber sequences", applied to classes π₀𝓔_ω(X, −). Stage 14 brief, c4.

**Agda file:** `agda/SRFormal/Cohesion/ClassSequences.agda`

## Agda statements

For X : Type, with [X, A] = ∥ X → A ∥₂, `map₂ f = ST.map (f ∘_)`, and 0 the class of the
constant map at the base point. The dictionary with Stage 6: Be = G, Bc = ʃG (A = (−)ʃ),
F = g (θ), P = ʃg (q = (−)ʃ, ch = ʃθ), L = ♭G∞ (j = π∞ ∘ (−)♭), D = G∞ (d = θ ∘ π∞).

```agda
square      : (O : [ X , G ]) → map₂ σg (map₂ θ O) ≡ map₂ ʃθ (map₂ σG O)
exact-right : map₂ σg f ≡ map₂ ʃθ b → ∥ Σ[ O ∈ [ X , G ] ] (map₂ θ O ≡ f) × (map₂ σG O ≡ b) ∥₁
ker-q→      : map₂ σg f ≡ 0ʃg → ∥ Σ[ δ ∈ [ X , G∞ ] ] map₂ d δ ≡ f ∥₁
ker-q←      : (δ : [ X , G∞ ]) → map₂ σg (map₂ d δ) ≡ 0ʃg
exact-left→ : map₂ θ O ≡ 0g → map₂ σG O ≡ 0ʃG → ∥ Σ[ v ∈ [ X , ♭ G∞ ] ] map₂ j v ≡ O ∥₁
exact-left← : (v : [ X , ♭ G∞ ]) → (map₂ θ (map₂ j v) ≡ 0g) × (map₂ σG (map₂ j v) ≡ 0ʃG)
```

## Differences from the paper

1. **Pointed sets, not abelian groups** (as of Stage 14; **Stage 15 update below**). Stage 6's `Hexagon` asks for additive groups and
   homomorphisms. Here the four conditions are exactness of pointed sets, with kernel meaning the
   preimage of the base point. The group structures need G deloopable twice and the hexagon
   continued to BG ([My] Thm 2.4.2, last sentence), which is not formalized. So this does not yet
   discharge Stage 6's hypotheses; it shows they hold at the level of pointed sets.
2. **Restricted: unstable,** for a crisp higher group G, not the spectrum Ê_ω.
3. **The test object X is any type.** P1 takes objects of 𝓔_ω, which internally are types.
4. **The proofs** read each condition off card 110:
   - `exact-right` is the right square being a pullback;
   - `ker-q` is the top sequence at g;
   - `exact-left` is the top sequence at G∞, with the left corner mapping to G through ♭G.

**Sign-off:** ☒ approved — 2026-11-25

## Stage 15 update

Item 1 is resolved by cards 115 and 116:
- For any crisp higher group with B²G, the six class sets are in bijection with groups one degree
  up, compatibly with the maps (card 115, `Deloop`, `LoopClasses`). The four conditions hold for
  those groups (`ClassGroups`).
- At G = BU(1)_conn the groups are abelian, and `U1-hexagon X` is an Agda instance of Stage 6's
  `Hexagon` for every X (card 116).
- That is a cross-system correspondence with the Lean hypotheses of cards 54–60, not a formal
  discharge. Item 2 (unstable) remains.

**Sign-off (Stage 15 update):** ☒ approved — 2026-11-25
