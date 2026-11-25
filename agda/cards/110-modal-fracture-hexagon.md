# Card 110 — The modal fracture hexagon (Myers Thm 2.4.2)

**Status:** proved, for crisp higher groups (unstable). Checked with `--cubical --safe --guardedness
--cohesion` (Agda 2.8.0, agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The axioms
are crisp module parameters (card 104).

**Paper reference:** P1 §2.3, after Figure 1: "The hexagon is homotopy exact: its two interior
squares are homotopy pullbacks, its two diagonals are homotopy fiber sequences of the Maurer–Cartan
form θ_Ê_ω and its dual, and its top and bottom outer sequences are long homotopy fiber sequences
[Schreiber2013, Prop. 4.1.17]." And P1 eq. (fibq): "fib(q) ≃ Π_dR Ê_ω, fib(reg^intra) ≃
LeftCorner." [My] = Myers, arXiv:2106.15390v2, Theorem 2.4.2. Stage 14 brief, c2.

**Agda files:** `agda/SRFormal/Cohesion/FlatFib.agda`, `GoodFib.agda`, `Hexagon.agda`

## Statement ([My] Thm 2.4.2)

> For a crisp ∞-group G, there is a modal fracture hexagon [G∞ → g on top, ♭G → ʃG on the bottom,
> ♭G∞ on the left, G in the middle, ʃg on the right] where θ : G → g is the infinitesimal remainder
> of G, the quotient G // ♭G, and π : G∞ → G is the universal (contractible) ∞-cover of G.
> Moreover,
> 1. The middle diagonal sequences are fiber sequences.
> 2. The top and bottom sequences are fiber sequences.
> 3. Both squares are pullbacks.
>
> Furthermore, the homotopy type of g is a delooping of ♭G∞: ʃg = ♭BG∞.

The dictionary with P1's Figure 1 ([My]'s hexagon is CohesivePlan §4's):

| P1 | [My], here |
|---|---|
| Ê_ω | G = Ω(BG, pt) |
| Π_dR Ê_ω = fib(Ê → ΠÊ) | G∞ = fib(G → ʃG) |
| ♭_dR Ê_ω | g = fib(♭BG → BG), the infinitesimal remainder |
| Π♭_dR Ê_ω | ʃg = ♭BG∞ |
| LeftCorner = ♭Π_dR Ê_ω | ♭G∞ |
| θ_Ê_ω | θ : G → g |
| reg^intra : ♭Ê → ΠÊ | σε : ♭G → ʃG |
| q | σg : g → ʃg |

## Agda statements

```agda
-- FlatFib: [My] Lemma 2.1.1, 2.1.2; [Sh] Thm 6.18
♭-discrete : isEquiv (ε {A = ♭ A})
flat-fib : (@♭ f : X → Y) (@♭ y : Y) → ♭ (fiber f y) ≃ fiber (♭-map f) (con y)
flat-fib-triangle : δ f (con y) (equivFun (flat-fib f y) w) ≡ ε w
flat-pullback : ((@♭ y : Y) → isEquiv (ε {A = fiber f y})) → (u : ♭ Y) → isEquiv (δ f u)
-- GoodFib: [My] Prop 2.2.3, Lemma 2.4.1
isInfCover π = (b : B) → isEquiv (φ π b)          -- the ʃ-naturality square is a pullback
infCover : (@♭ F) (@♭ nF : isNull S F) (π : E → B) → ((b : B) → ∥ fiber π b ≃ F ∥₁) → isInfCover π
shape-fibre : (@♭ f : X → BG) (@♭ pt) (@♭ conn : Conn BG) → fiber (ʃ-map f) ∣ pt ∣ ≃ ʃ (fiber f pt)
-- Hexagon, for (@♭ BG : Type) (@♭ pt : BG) (@♭ conn : Conn BG)
G = pt ≡ pt    G∞ = fiber σG ∣ refl ∣    BG∞ = fiber σBG ∣ pt ∣    g = fiber (ε {A = BG}) pt
θ l = (con pt , l)    π∞ = fst    ♭π = ♭-map π∞    σε u = ∣ ε u ∣    ʃθ = ʃ-map θ    σg = ∣_∣
-- 1. diagonals
diag-G∞ : fiber σG ∣ refl ∣ ≡ G∞
fibθ : fiber θ g₀ ≃ ♭ G               fibθ-ε : fst w ≡ ε (equivFun fibθ w)
-- 3. squares
left-square : (u : ♭ G) → isEquiv (δ π∞ u)      right-square : isInfCover θ
-- 2. top and bottom
top : fiber (θ ∘ π∞) g₀ ≃ ♭ G∞        top-ε : ε (equivFun top w) ≡ fst w
top-g : G∞ ≃ fiber σg ∣ g₀ ∣          top-g-θ : fst (equivFun top-g x) ≡ θ (π∞ x)
bottom-♭G : ♭ G∞ ≃ fiber σε ∣ refl ∣  bottom-♭π : fst (equivFun bottom-♭G v) ≡ ♭π v
bottom-ʃG : fiber ʃθ ∣ g₀ ∣ ≃ ♭ G     bottom-σε : fst w ≡ σε (equivFun bottom-ʃG w)
-- ʃg = ♭BG∞
ʃg≃♭BG∞ : ʃ g ≃ ♭ BG∞
```

Each fibre sequence is an equivalence with the fibre, together with a proof that the projection
is the stated map. Each pullback is the statement that the canonical maps on fibres are
equivalences.

## Library results used

`Cubical.HITs.Nullification`, `Cubical.Foundations.Univalence` (`ua→`, `pathToEquiv`),
`Cubical.Data.Sigma` (`Σ-cong-equiv`, `Σ-cong-equiv-fst`); cards 104, 105 (`flat-path`,
`cong-ε-is-ε`, `♭-Conn`, `conn-discrete`), 107 (`descent`).

## Differences from the paper

1. **Restricted: unstable.** P1's hexagon is for the spectrum Ê_ω in Stab(𝓔_ω). This is [My]'s
   hexagon for a crisp ∞-group G (CohesivePlan risk R3). [My] continues it to Bᵏ G when G is
   k-commutative; that continuation is not formalized, so the sequences are proved at the four
   inner positions, not as long sequences.
   **Stage 15 update:** the continuation is now formalized one step at a time (card 115,
   `Deloop.agda`). Each corner of the hexagon of ΩBG is the loop space of the matching corner of
   the hexagon of BG, compatibly with the maps. The long sequences on classes are the long exact
   sequences of mapping spaces (card 115, `ClassGroups.agda`). It stays unstable.
2. **G is general.** It is not yet instantiated at P1's Ê_ω. Card 108's U(1) instance is the
   subject of c3.
3. **"Homotopy pullback" is the fibrewise form:** the canonical maps on fibres of the square are
   equivalences.
4. **Unity of Opposites ([My] Axiom 2) is not assumed.** For ʃ = R-nullification it follows from
   R♭ (`UoO`, one direction, which is all that is used).
5. **Crisp ♭-induction is used** (for [Sh] Thm 6.18, ♭♭A ≃ ♭A). This is its first use in the
   repository.
6. **Axioms used:** crisp Id-, ♭- and truncation-induction, and R♭ in both directions. The ring
   axioms are not used, nor are Kock–Lawvere, characteristic 0 or the form classifiers.

**Sign-off:** ☒ approved — 2026-11-25

**Sign-off (Stage 15 update, item 1):** ☒ approved — 2026-11-25
