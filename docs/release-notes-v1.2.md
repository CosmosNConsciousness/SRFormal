# SRFormal v1.2: P1–P3 closed, with the cohesive layer and the fidelity audit

> **Superseded draft, kept as a record.** The tag `v1.2` this note was written for was never
> created. The release now being prepared is v1.0, described in
> [`ReleaseNote.md`](ReleaseNote.md); do not paste this note into a release.

Draft release notes for v1.2, for the author to publish. Paste everything below the line into a
GitHub release with tag `v1.2` on `main` and the title "SRFormal v1.2: P1–P3 closed, with the
cohesive layer and the fidelity audit". The links point to the `v1.2` tag. v1.2 covers Stages
12–19, the work since v1.1.

---

## What is new since v1.1

With v1.2, the formalization of P1–P3 is closed. Every theorem-like statement of the three papers
falls in one of three groups:
- counted content, with a card;
- specified, with its object defined but nothing proved beyond definitions;
- out of reach, with the missing theory named.

### The synthetic cohesive layer (Stages 12–16)

The layer is in `agda/SRFormal/Cohesion/` and uses Agda's `--cohesion` flag together with
`--cubical --safe --guardedness`. It follows Shulman 2018 (real cohesion) and Myers 2021 (the
modal fracture hexagon). The axioms are module parameters, never postulates:
- a Kock–Lawvere line R;
- ʃ, defined as R-nullification;
- the crisp axioms of real cohesion;
- ♭𝔻 ≃ 1;
- "R is a ℚ-algebra".

There are two cited hypotheses. Both are types in `Cohesion/Cited.agda`:
- de Rham's theorem for closed manifolds (Myers' open Conjecture 3.3.8);
- Myers' Assumption 1, the form classifiers.

The plan is [`CohesivePlan.md`](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.2/docs/CohesivePlan.md).

- **Stage 12, the plan.** The axiom record has a common model in SynthDiff∞Grpd. P1's seven
  hexagon entries were compared with Myers, and none differs.
- **Stage 13, the shape of U(1)** (cards 104–108):
  - Shulman's Thm 9.2 for free ℤ-actions on sets;
  - R/ℤ ≃ U(1);
  - ʃU(1) ≃ S¹ and ʃBU(1) ≃∙ K(ℤ,2), both from the axioms;
  - cards 80–82, 85, 86, 91, 99 and 103 re-based on ʃU(1).
- **Stage 14, Myers' hexagon** (cards 109–114):
  - Thm 2.4.2 for crisp higher groups;
  - BU(1)_conn := fib(Bd), with ʃBU(1)_conn ≃∙ K(ℤ,2);
  - no section of q (P1 §3.3.2), for crisp sections in general and for all sections at U(1);
  - exactness of the class sequences on pointed sets.
- **Stage 15, the delooped hexagon** (cards 115–117):
  - the hexagon of ΩBG is the loop space of the hexagon of BG;
  - exact sequences of class groups;
  - at U(1), a tower Y_k with Y₁ ≃ BU(1)_conn;
  - `U1-hexagon X : Stage6Hexagon` for every X. This is a cross-system correspondence with Lean
    cards 54–60.
- **Stage 16, J(X) and phase (d)** (cards 118–126):
  - J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) at n = 1, for every X;
  - J(X) is divisible;
  - A_eq at U(1);
  - P1's tower stated internally: slices, promotion, cells, and reg^inter;
  - at U(1), the intrinsic cell is not invertible and the extracted E is ℤ, with id ↦ 1.

### The fidelity audit (after Stage 16)

Every card was classed by what it proves
([`Audit.md`](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.2/docs/Audit.md)):
- **(a) content:** it proves something beyond unfolding definitions;
- **(b) specification:** it defines the paper's object and proves nothing about it;
- **(c) restatement:** it is true by definition or by a generic library fact.

**Only (a) is counted.** Rows of class (b) or (c) stay in the PaperMap, marked as such, under
"specified, not counted". Each new card since the audit carries a non-vacuity note. The note says
why the conclusion does not follow by unfolding definitions, or which hypothesis it fails
without.

The audit also produced a list of the 25 theorem-like statements of P1–P3 that had no content
card. Stages 17–19 worked through that list.

### Stages 17–19: the remaining work

- **Stage 17** (cards 127–133):
  - the computed return path Φ(−n) = −Φ(n);
  - the coefficient object is 1-truncated at n = 1;
  - Φ and the regulator close the pass on different data;
  - J(X) as groups, with Be(X)'s structure;
  - at U(1): the witness resolution, P3 Cor 4.8 and Constructive Sufficiency;
  - the exact valuation of each pass;
  - the cubic vertex ℓ₃ on C_N, from the lattice gauge generator.
- **Stage 18:**
  - the blueprint site (below);
  - the 1-categorical Lurie form for the discrete CFA, judged a restatement of cards 65–68 and
    skipped.
- **Stage 19** (cards 134–136):
  - P1 Prop "Stability is a property of the seeding mechanism", at U(1). The intrinsic cell's
    class depends only on the classifier, so it is constant across passes. The relational part
    varies: one family has a contractible promotion datum at one pass and an empty one at
    another.
  - P1 Lem "Failure modes of the compactness condition", part (iii). ʃRᵐ ≃ 1, so vector factors
    carry no class and no charge.
  - In Lean, P2's edge gauge generator as the full Bernoulli series in ad_A, at every nilpotency
    order. It agrees with card 133 through ℓ₃.

### The blueprint

[`site/index.html`](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.2/site/index.html)
is a static page generated by `scripts/blueprint.py` from the PaperMap and the cards. It has one
row per P1–P3 statement, showing:
- its class;
- its category (counted, specified, out of reach, cited);
- its cards, with status and sign-off;
- its formal names, linked to their declarations.

`scripts/blueprint.py --check` fails in four cases:
- a Lean or Agda name is not declared in the file the PaperMap gives;
- a card is missing;
- a row has no class;
- the site is stale.

It is part of `scripts/check.sh`.

### Corrections and open points

No paper statement was found false as written in Stages 12–19. Recorded corrections:
- **Card 42's master equation is vacuous in the even model.** `master_equation` holds for every
  S, so it is now classed (c). `hamiltonian_SBV` stays (a).
- **"Abelian when G is 2-fold deloopable" holds in part.** The corners G, ʃG, G∞ and ♭G∞ are
  abelian with B²G; g and ʃg use B³G.
- **De Rham is not needed for J(X) = H¹(X; ♭ℝ)/H¹(X; ℤ).** It is needed only for smooth
  representatives.

Open for the author: a candidate rewording of P1 Def reg-inter, "an assignment between levels
rather than a morphism in a single topos" (card 125). Formally, reg^inter is a morphism over the
product context.

## The counts

v1.1 counted every formalized row. v1.2 counts only class (a) rows, so the two columns are on
different bases. Under the audit, the v1.1 rows of class (b) or (c) moved to "specified".

| Paper | v1.1: formalized (Lean, Agda) / as stated / restricted / out of reach | v1.2: counted (Lean, Agda) / as stated / restricted / out of reach / specified |
|---|---|---|
| P1 — Spectral Realization | 34 (29, 5) / 15 / 19 / 4 | 34 (20, 14) / 10 / 24 / 5 / 13 |
| P2 — Causal Factorization Algebras | 48 (47, 1) / 25 / 23 / 7 | 42 (41, 1) / 23 / 19 / 7 / 6 |
| P3 — Causal Topological Quantum Field Theory | 19 (13, 6) / 10 / 9 / 4 | 19 (8, 11) / 5 / 14 / 2 / 5 |
| **Total** | 101 (89, 12) / 50 / 51 / 15 | 95 (69, 26) / 38 / 57 / 14 / 24 |

A separate table lists the three rows that rest on a cited hypothesis (de Rham, and the form
classifiers); those rows are not among the 95. The theorems proved from the form classifiers
(cards 111, 112) are counted in their own rows.

- The Lean results are still free of `sorry`, and each depends only on `propext`,
  `Classical.choice` and `Quot.sound`. `scripts/Axioms.lean` checks all **574** of them (556 in
  v1.1).
- In Agda, 26 counted rows are checked with `--cubical --safe --guardedness`; the cohesive cards
  add `--cohesion`.
- "Restricted" means an extra hypothesis, a special case such as U(1) or n = 1, or a homotopy-type
  model of a smooth object. Each card says which.
- See the [PaperMap](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.2/docs/PaperMap.md)
  for every row.

## What remains out of reach

These are the 14 statements with no formal form (P1 5, P2 7, P3 2), each with its missing
theory. That theory is in neither Mathlib nor agda/cubical v0.9.

Since v1.1, these items left the list:
- eq. u1-shape, now in the cohesive layer;
- the exactness of the class sequences;
- the non-existence of a section;
- Constructive Sufficiency and P3 Cor 4.8, at U(1).

The audit added P1's Thm 5.1 corollaries, the compactness lemma and the stability proposition.
In Stage 19 the stability proposition (at U(1)) and part (iii) of the compactness lemma left
again. P2's "ℓ_k for k ≥ 3" narrowed to the L∞-relations alone.

| Paper | Statement | Missing theory |
|---|---|---|
| P1 | Thm 5.1 (Lie differentiation of the synthesized state; the Atiyah Lie algebroid) | Lie algebroids, Lie differentiation of smooth groupoids, the Atiyah sequence |
| P1 | Cor "Emergence of the BRST Operator" | Thm 5.1 (Lie algebroid differentials) |
| P1 | Cor "Emergence of the Ghost Field" | Thm 5.1 (isotropy bundles of Lie algebroids) |
| P1 | Cor "The Russian Formula" | Thm 5.1 (connection forms on Lie algebroids) |
| P1 | Lem "Failure modes of the compactness condition", parts (i) and (ii) | (i) spectral theory of Laplacians on non-compact manifolds; (ii) invariant forms on non-compact semisimple Lie algebras and gauge-covariant operators on ad P |
| P2 | Thm "Lurie" | ∞-operads, E₁-algebras and factorization algebras in Ch(k) (cited, not formalized) |
| P2 | Thm "Cubical Dold–Kan" | cubical sets with connections and their normalization |
| P2 | Main Theorem (iii), the regulator after rationalization | rational homotopy theory (𝓜(ΠÊ), K(ℚ,2)) |
| P2 | the HPL on the cofree coalgebra Ŝ(A[1]) (§6.6) | completed symmetric coalgebras and coderivations |
| P2 | the L∞-relations of the structure extending ℓ₁ (§6.6) | Grassmann-odd ghosts: with even ghosts the ghost bracket ½[c,c] vanishes and the relations say nothing. The vertices ℓ_k themselves are formalized at all orders (cards 133, 136) |
| P2 | the quantum BV pushforward | the BV Laplacian and Berezin integration over odd fibres |
| P2 | the master equation ⇔ Q_BV² = 0 | Grassmann-odd ghosts (graded-commutative function algebras with odd derivations) |
| P3 | §6, the directed HoTT comparison | directed type theory, Rezk completeness |
| P3 | "the Cobordism Hypothesis does not determine Z_CTQFT" | the cobordism hypothesis for (∞,n)-categories |

## Deferred (author decisions)

These items are not out of reach. The author has deferred them.

| Item | Note |
|---|---|
| Deriving Myers' Assumption 1 (form classifiers) from the KL line and real cohesion | stays the cited hypothesis of card 109. It needs tiny infinitesimals, which are not available under `--safe` in Agda 2.8 |
| Myers' B²_∇U(1) (the Deligne complex U(1) → Λ¹ → Λ²) as a separate instance | not needed at P1's U(1) level, because it is not a delooping of BU(1)_conn. It would be the hexagon for P1's Ê at n = 2 |
| ♯, and P1's slice stability condition ♯∅ ≃ ∅ (§2.3.1) | Agda's `--cohesion` has no ♯, and `--flat-split` is not `--safe` |
| Grassmann-odd ghosts in Lean, and P2's master equation ⇔ Q_BV² = 0 (est. 3–4 weeks) | this would also give the L∞-relations on C_N |

See [`docs/Roadmap.md`](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.2/docs/Roadmap.md)
for the per-stage notes.

## Building

- Lean: `lake exe cache get`, then `lake build`. The axiom check is
  `lake env lean scripts/Axioms.lean`.
- Agda: `agda/install.sh` (once), then `agda/build.sh`.
- Everything, including the blueprint check: `scripts/check.sh`.
- The cited sources (Shulman 2018, Myers 2021) are not in the repository. They are arXiv:1509.07584
  and arXiv:2106.15390.
