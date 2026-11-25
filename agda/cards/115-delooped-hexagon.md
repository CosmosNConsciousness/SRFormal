# Card 115 — The delooped hexagon and the class groups

**Status:** proved, for crisp higher groups (unstable). Checked with `--cubical --safe --guardedness
--cohesion` (Agda 2.8.0, agda/cubical v0.9). No postulates, no unsafe pragmas, no holes. The axioms
are crisp module parameters (card 104). `FibreGroups.agda` and `HexagonRecord.agda` do not use
`--cohesion`.

**Paper reference:** P1 §2.3, after Figure 1: "… and its top and bottom outer sequences are long
homotopy fiber sequences [Schreiber2013, Prop. 4.1.17]." [My] = Myers, arXiv:2106.15390v2,
Thm 2.4.2, last sentence: "Therefore, if G is k-commutative for k ≥ 1 (that is, admits futher
deloopings B^{k+1}G), then we may continue the modal fracture hexagon on to B^k G." [My] p. 22:
"It follows that ʃBG is a delooping of ʃG for crisp higher groups G, and that this can continue for
higher deloopings." Stage 15 brief, item 1.

**Agda files:** `agda/SRFormal/Cohesion/FibreGroups.agda`, `ClassGroups.agda`, `Deloop.agda`,
`HexagonRecord.agda`; one lemma added to `GoodFib.agda`

## Statement (plain language)

1. **The hexagon continues one step.** Let BG be a crisp pointed connected type whose loop space
   is connected. Then each corner of the hexagon of the higher group Ω(ΩBG) is the loop space of
   the matching corner of the hexagon of ΩBG. Under these identifications the six maps are the
   loop maps.
2. **Mapping a test type X into the hexagon gives exact sequences of groups.** The class groups
   are Cl X n A := π_{n+1}(X → A). The four exactness conditions of Stage 6 hold for them, in
   every degree n. The groups are abelian for n ≥ 1, and for n = 0 whenever the target is a loop
   space.
3. **So card 113's class sets are groups.** π₀(X → corner) is in bijection with Cl X 0 of the
   corner one degree up. The base class goes to the unit, and card 113's maps become group
   homomorphisms.

## Agda statements

```agda
-- FibreGroups (no cohesion)
Cl X n A = πGr n (Map∙ X A)        Post X n f = πHom n (post X f)      -- class groups, homs
Cl-comm : … (Cl X (suc n) A) abelian                                   -- Eckmann–Hilton
FibSeq.ker⊂im, FibSeq.im⊂ker                                          -- LES on mapping spaces
Ωfib≃ : fiber f (f a) ≃ Ω (fiber f' (f' a'))                           -- Ω commutes with fibres
LoopClasses.β : ∥ X → T ∥₂ ≃ Cl X 0 Z    (for e : T ≃ ΩZ)   β-0, β-nat (naturality)
Cl-loop-comm : typ A ≃ (z ≡ z) → Cl X 0 A abelian

-- ClassGroups, for crisp BG, pt, Conn BG; every X and n (group level of card 113)
square, ker-q→, ker-q←, exact-left→, exact-left←, exact-right
stage6 : (six commutativity proofs) → Stage6Hexagon                  -- HexagonRecord, n = 0

-- GoodFib
shape-fibre-φ : equivFun shape-fibre (φ f pt w) ≡ ∣ w ∣

-- Deloop, for crisp BG, pt, conn : Conn BG, connΩ : Conn (pt ≡ pt);
--   L = hexagon of (pt ≡ pt , refl),  U = hexagon of (BG , pt)
Ωʃ : ʃ (a ≡ a) ≃ (∣ a ∣ ≡ ∣ a ∣)       Ωʃ-σ : equivFun Ωʃ ∣ p ∣ ≡ cong ∣_∣ p   -- crisp connected A
eG : L.G ≃ Ω U.G      eʃG : ʃ L.G ≃ Ω ʃU.G      eg : L.g ≃ Ω U.g      eʃg : ʃ L.g ≃ Ω ʃU.g
eG∞ : L.G∞ ≃ Ω U.G∞   e♭G∞ : ♭ L.G∞ ≃ Ω ♭U.G∞    -- each sending the base point to refl (…-pt)
θ-compat, σG-compat, σg-compat, ʃθ-compat, π∞-compat, j-compat           -- the six maps
g-conn : Conn U.g
```

## Library results used

`Cubical.Homotopy.Group.LES` (`πLES`, `Ω^fibf→A≡`), `Cubical.Homotopy.Group.Base` (`πGr`,
`πHom`, `πIso`, `IsoSphereMapΩ`, `Ω^→≈post∘∙`), `Cubical.Homotopy.Loopspace` (`EH`,
`Ω^→∘∙`), `Cubical.HITs.SetTruncation.Properties` (`PathIdTrunc₀Iso`, `setTruncIso`); cards 105
(`flat-path`, `ε-decode`, `con≡`, `♭-Conn`), 110 (the hexagon, `gap`, `top-g`), 113.

## Differences from the paper

1. **Restricted: unstable.** These are [My]'s hexagons for crisp higher groups, not P1's
   spectrum Ê_ω (CohesivePlan risk R3).
2. **"Continue the hexagon on to B^k G", one step.** The continuation is proved as the comparison
   of the hexagon of ΩBG with the loop space of the hexagon of BG, corner by corner and map by
   map. Further steps are the same theorem applied again (card 116 uses two). The long sequences
   are the long exact sequences of homotopy groups of mapping spaces (library `πLES`), not an
   explicit infinite diagram.
3. **The hypotheses are BG connected and ΩBG connected,** i.e. a 0-connected delooping of a
   0-connected type. [My]'s "k-commutative" is the existence of the deloopings.
4. **Which deloopings give what.** Take card 113's sets for a higher group G = ΩBG, and suppose
   B²G exists. Then Deloop at B²G makes the six class sets groups (Cl X 0 one degree up). For
   abelian groups the corners one degree up must be loop spaces.
   - For the corners G, ʃG, G∞ and ♭G∞, B²G already suffices: they are ΩB²G, Ωʃ(B²G), a fibre
     of a loop map, and its ♭.
   - For g = fib(♭B²G → B²G) and ʃg, the argument here uses B³G (Deloop once more).
   This answers the brief's "abelian when G is 2-fold deloopable" exactly: for four corners at
   B²G, and for all six at B³G. At U(1) all deloopings exist (card 116).
5. **Stage 6's four conditions as groups** (ClassGroups) are new to Stage 15. Card 113 proved
   them on pointed sets. `exact-right` lifts sphere maps through the pullback of the right square.
   The other three come from the library's long exact sequence on mapping spaces.
6. **Axioms used:** crisp Id-, ♭- and truncation-induction, and R♭ in both directions. No ring
   axiom, no Kock–Lawvere, no form classifiers.

**Sign-off:** ☒ approved — 2026-11-25
