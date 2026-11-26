# Card 122 — Phase (d), item 1: Λ and the inputs as maps out of 𝔻

**Status:** specified (Stage 16 audit: the P1 sentences are matched by classes (b) and (c) only;
one supporting content statement, ʃ𝔻 ≃ 1). Checked with `--cubical --safe --guardedness
--cohesion`. No postulates.

**Paper reference:** P1 eq. (formal-disk): "𝚲(x) = 𝔻 := {ε ∈ R | ε² = 0}". P1 §2.1: "It sends the
pass word x^{⊗n} to 𝔻ⁿ, its n infinitesimal steps, with the canonical comparison
𝔻^m × 𝔻^n ≃ 𝔻^{m+n}, so 𝚲 is strong monoidal." "Through the Yoneda embedding, 𝔻 is the functor of
maps out of it, and a tower chooses at each step one such map 𝔻 → A, into a classifying object A
of the base topos". P1 §2.2: "The points D are infinitesimal: a map from an ordinary Cartesian
space into D factors uniquely through its point". CohesivePlan §8, item 1.

**Agda file:** `agda/SRFormal/Cohesion/TowerInput.agda`

## Agda statements

```agda
Λ : ℕ → Type        Λ zero = Unit ;  Λ (suc n) = 𝔻 × Λ n          -- 𝔻ⁿ
Λ-monoidal : (Λ m × Λ n) ≃ Λ (m + n)                               -- strong monoidal
Input A = 𝔻 → A                                                     -- the input at a step
KL-inputs : LineAxioms → Input R ≃ (R × R)          -- inputs into R are (value, derivative)
ʃ𝔻-contr : isContr (ʃ 𝔻)                            -- the infinitesimal step has trivial shape
crisp-infinitesimal-is-0 : ♭𝔻≃1 → (@♭ d : 𝔻) → d ≡ 0𝔻                 -- with the new axiom
```

## Fidelity audit (Stage 16 review)

Classes:
- **(a) content:** proves something beyond unfolding definitions.
- **(b) specification:** defines the paper's object faithfully but proves nothing about it.
- **(c) restatement:** true by definition, or by a generic library fact.

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `Λ` | (b) | eq. (formal-disk): "𝚲(x) = 𝔻 := {ε ∈ R \| ε² = 0}"; §2.1: "It sends the pass word x^{⊗n} to 𝔻ⁿ, its n infinitesimal steps" |
| `Λ-monoidal` | (c): associativity of ×, by induction | §2.1: "with the canonical comparison 𝔻^m × 𝔻^n ≃ 𝔻^{m+n}, so 𝚲 is strong monoidal." |
| `Input` | (b) | §2.1: "a tower chooses at each step one such map 𝔻 → A, into a classifying object A of the base topos" |
| `KL-inputs` | (c): the Kock–Lawvere axiom, inverted | not given in P1 (supporting) |
| `ʃ𝔻-contr` | (a): every infinitesimal is joined to 0 by scaling, and null types see R-paths as constant | not given in P1. The nearest sentence, §2.2 "The points D are infinitesimal: a map from an ordinary Cartesian space into D factors uniquely through its point", is a different claim. |
| `crisp-infinitesimal-is-0` | (c): the axiom ♭𝔻 ≃ 1, restated | §2.1: "over ordinary Cartesian spaces it collapses to the point" |

**Verdict:** the one content statement, ʃ𝔻 ≃ 1, has no P1 sentence. Every P1 sentence on the card
is matched only by (b) or (c). The card is a **specification**.

## Differences from the paper

1. **Λ is a function ℕ → Type** with the comparison equivalences, not a map of ∞-operads over
   Assoc^⊗ (risk R5). 𝒟 is discrete, so the operad structure is external.
2. **ℑ is not in the layer.** P1's "the objects that are modal for the discrete modality … are
   coreduced, that is, modal for the infinitesimal modality ℑ" has no counterpart. ʃ𝔻 ≃ 1 is
   proved instead: scaling by R connects every infinitesimal to 0.
3. **♭𝔻 ≃ 1** is the axiom added in Stage 16 (card 104). It is used only for
   `crisp-infinitesimal-is-0`.
4. **Axioms used:** the ring R; Kock–Lawvere for `KL-inputs`; ♭𝔻 ≃ 1 for the last statement.

**Sign-off:** ☐ approved ☐ changes requested
(Not ticked: the Stage 16 audit classes this card as a specification; see the audit section.)
