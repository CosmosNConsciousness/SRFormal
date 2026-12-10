# SRFormal v1.0: release note

**Status: prepared for v1.0, not yet tagged.** The author makes the repository public, connects
Zenodo and tags `v1.0` on `main`; the release DOI is minted by Zenodo then and goes into
[`CITATION.cff`](../CITATION.cff) (a commented placeholder until then; [`.zenodo.json`](../.zenodo.json)
needs none, since Zenodo assigns it).
State of `main` after the final re-sync before release: the papers under `papers/` are the
published versions of P1–P3 on Zenodo (below). Against the texts of 9 December 2026 with item 90
(the end of P1's Rem "Relation to the classical Atiyah sequence", citing Borsten et al. 2026),
the published texts change the abstracts, cite P1 §2.2's fully faithful embedding to SGA 4 and
HTT in place of the Stacks Project, and carry the published DOIs in their bibliographies. No
numbered statement changed; one PaperMap row was re-quoted (card 187, cited) and no count moved.
The paper files are the author's, copied unchanged; the repository's work edits none of them. Before release the repository had two outside,
read-only audits (of 82a1779 and of 98034d8; `docs/Audit.md`, the last two sections), each
answered by a round of pull requests (§6).

SRFormal checks the three Spectral Realization papers in two proof assistants:

- P1, *Spectral Realization: A Constructive Traversal of the Differential Cohomology Hexagon*,
  doi:[10.5281/zenodo.25066823](https://doi.org/10.5281/zenodo.25066823);
- P2, *Causal Factorization Algebras and the BV Pushforward: Deriving the L∞ Quasi-Isomorphism
  from Cohesive Topology*, doi:[10.5281/zenodo.25066950](https://doi.org/10.5281/zenodo.25066950);
- P3, *Directed Causality, Bidirectional Stability, and the Type Theory of Causal Topological
  Quantum Field Theories (CTQFTs)*, doi:[10.5281/zenodo.25067027](https://doi.org/10.5281/zenodo.25067027).

All three are by Barclay L. Shaw. The other papers of the series, cited by P1–P3 and not
formalized: P0 [10.5281/zenodo.25066598](https://doi.org/10.5281/zenodo.25066598),
P4 [10.5281/zenodo.25067103](https://doi.org/10.5281/zenodo.25067103),
P5 [10.5281/zenodo.25067180](https://doi.org/10.5281/zenodo.25067180),
P6 [10.5281/zenodo.25067279](https://doi.org/10.5281/zenodo.25067279),
P9 [10.5281/zenodo.25067612](https://doi.org/10.5281/zenodo.25067612); and, not cited by P1–P3,
P7 [10.5281/zenodo.25067390](https://doi.org/10.5281/zenodo.25067390) and
P8 [10.5281/zenodo.25067492](https://doi.org/10.5281/zenodo.25067492). Titles are in the README
("The papers").

The algebra and combinatorics are in Lean 4 with Mathlib. The homotopy-theoretic and cohesive
parts are in Cubical Agda (`--safe`). Every formal result has a statement card that quotes the paper
and lists the differences; every card behind a counted row is signed (four specification cards,
121–123 and 126, carry an open sign-off line). `docs/PaperMap.md` is the map from paper statements to
cards.

## 0. In brief

**What is proved.** At the first level, U(1) on the cycle graph C_N, one complete pass is a single
Agda statement in the `--cohesion` layer: `pass-U1` (cards 209, 210). Its content, stated plainly:
- Over C_N the shape-class group Bc = π₀(C_N → ʃBU(1)_conn) = H²(S¹; ℤ) and the de Rham corner
  P(C_N) are both trivial (card 143; `Bc-contr`, card 209). So the Synthesis map is constant,
  Synth p = [f₀], and reg ∘ Synth = id holds in a one-point set, on π₀ classes.
- The charge n lives in the gauge transformations: π₀ of the R-valued lifts of the trivial state
  f₀ is ℤ (card 210). It is read off the lift selected by the input Θ, as the winding
  w(Θ) = (Θ_N − Θ_0)/2π. This is how P2 Def 6.9 and P3 Thm 4.9 read it.
- The intrinsic cell's class [η]_O on that gauge transformation is n, and Φ(−n) cancels it on
  2-cells.

The dynamics around it are in Lean:
- At U(1), `u1_dynamics` (card 215): if ℓ_k = 0 for every k ≥ 2, the interaction δ vanishes, the
  HPL returns the free data and the pass chain is constant. The hypothesis is supplied by cards
  73, 79 and 205 for the components the repository constructs, not for one constructed family of
  brackets. That `pass-U1` is then the whole pass is a matching of the Lean and Agda statements
  through the PaperMap (r094, r129), not a formal bridge.
- At non-abelian 𝔤 the chain and the HPL are proved order by order in ϰ: each coefficient is a
  finite sum, the n-th pass changes only order ≥ n, and the coefficientwise limit is the unique
  gauge-fixed fixed point (cards 50, 132, 178, 184, 208).
- The HPL itself is the filtered HPL on P2's Π_m Sym^m at the cochain/SDR level (cards 190, 208).
  The coalgebra and L∞-morphism statements (i_δ, p_δ coalgebra maps, ∂_B^δ a coderivation) are
  proved for an abstract coalgebra with a number operator, with deconcatenation as coproduct
  (card 198).

Also proved:
- the directed bordism category Bord^dir_1: the free symmetric monoidal 1-category on one
  endomorphism, for functors into symmetric monoidal 1-categories (r011, restricted); End(x) ≅ ℕ,
  no duals;
- P3 Lem 3.1 for every k ≥ 1 with P1's E: τ_{≤k+1}ʃBG ≃ K(E, k+1), π₀hofib ≅ Hom(E, E), the class
  id_E (card 202), and its cyclic clause (card 212);
- P3 Thm 4.6 for every k ≥ 1: χ a bijection and a group isomorphism, [η]_O read through the
  Postnikov map is the charge (cards 203, 207). Card 207's Φ agrees with card 100's Φ_G up to a
  twist u ∈ Aut(E), which is ±1 at ℤ and not decided (card 213).

**Scope boundary.** The scope is P1–P3. It ends at the two-level run of card 214 (#83, recorded as
the boundary in #84). After the U(1) pass, the promotion to SU(2) is passive on the data P1–P3
produce: the fibre of s is ΩʃBSU(2), 3-connected, and the promotion datum at level 1's accumulated
data is contractible, so no second pass is seeded. P1 Rem termination-independent says a
promotion "may also be silent" and refers non-passive data to [P5 §4.2], [P5 Prop 6.1]. This is
not a gap of the repository. That SU(2) step uses the cited hypothesis `ClosedManifoldShape`
(group (d)). P4–P5 were dropped at the Stage 26 review. The other papers the texts cite (P0 and
P4–P9) are outside the repository; three rows quoting P4 Thm 8.1 are kept as uncounted references
(§1). P5 is not in the repository, so its Prop silent, which the author says states the same, has
not been checked here.

**Axioms.** No `sorry`, no postulates, no new axioms. In the `--cohesion` files the cohesive
axioms, the axioms on the line and the form-classifier hypotheses enter as module parameters.

**Foundations caveats** (README, "Foundations", gives the details):
- *Lean is classical.* Every Lean result uses only `propext`, `Quot.sound` and
  `Classical.choice`; choice appears in all 71 Lean rows because Mathlib is classical. The
  constructivity claims of the papers are certified in Cubical Agda (§2), not in Lean.
- *The cohesive layer is axiomatic.* It works in Shulman's real-cohesive HoTT with Myers' smooth
  reals, using Agda's `--cohesion` flag; the axioms (crisp induction principles, real cohesion,
  the line R with characteristic 0, Kock–Lawvere, R a ℚ-algebra, ♭𝔻 ≃ 1) are types taken as
  module parameters, so every result holds in any model of the axioms it takes. Their common
  intended model is Schreiber's SynthDiff∞Grpd; soundness of crisp type theory with univalent
  universes in ∞-toposes is itself conjectural (Shulman Rem 7.5, Myers Rem 1.5.4), so "holds in
  the model" is the intended reading, not a theorem here.
- *Cited hypotheses.* Myers' form classifiers (`FormData`, `FormResolution`), the shape of closed
  manifolds (`ClosedManifoldShape`) and de Rham's theorem (Myers Conj 3.3.8) are types in
  `Cohesion/Cited.agda`, never assumed globally. The headline `pass-U1` rests on the first
  (group (d)). P1 §2.2's model of the axioms, Sh_∞(Cart_ℑ), is cited (card 187), not built.
- *1-categorical skeleton.* The Lean works with ordinary monoidal categories, slices and π₀
  classes; the (∞,1)-layer (∞-operads, factorization homology, Lurie's theorem) is cited, not
  formalized. Several counted rows are restricted for this reason (r011, for instance).
- *No Lean–Agda bridge.* The two systems share no terms; the correspondence is made in the cards
  and the PaperMap (README, "The Agda–Lean seam").
- *Restricted forms.* 64 of the 101 counted rows are proved with an extra hypothesis or in a
  restricted form (often at U(1), n = 1, coefficientwise in ϰ, or finitely generated); each
  card says exactly how.

**Open items** are in §5. The hypotheses of the headline theorem, and what each would cost to
remove, are in `docs/HeadlineHypotheses.md` (#86).

## 1. Counts

| | P1 | P2 | P3 | Total |
|---|---|---|---|---|
| **Counted** (proved, as stated or in a stated restricted form; one row per paper statement) | 39 | 43 | 19 | **101** |
| of which proved as stated | 7 | 25 | 5 | 37 |
| of which with an extra hypothesis or restricted (e.g. at U(1), or 1-categorical) | 32 | 18 | 14 | 64 |
| **Second row** of a counted statement (class (a′), not counted again) | 1 | 3 | 1 | 5 |
| **Specified** (a definition, or a restatement of Mathlib or of a counted row) | 20 | 12 | 11 | 43 |
| **Out of reach** | 1 | 1 | 0 | 2 |
| **Pending** (definitions not yet stated; author's claims in remarks) | 1 | 3 | 1 | 5 |
| **Not a target** (interpretive, metatheoretic, or needing choice) | 1 | 1 | 1 | 3 |
| **Cited** (a cited result, recorded as a hypothesis, not counted) | 6 | 2 | 0 | 8 |

Of the 101 counted rows, 71 are proved in Lean and 30 in Cubical Agda (by where the row was first
proved). Three Lean rows also have Agda proofs (§2). `scripts/Axioms.lean` prints the axioms of
922 Lean results. There are 120 cards in `cards/` (Lean) and 96 in `agda/cards/` (Agda).
Three further rows, from P4 Thm 8.1, are not counted.

The two out-of-reach rows:
- P1 Lem lem:compactness-failure (i), (ii);
- P2's quantum BV pushforward.

P1 Lem lem:dcart and its Assumption were out of reach until the re-sync of 9 December; the
9 December text replaces them by cited facts (P1 §2.2, card 187), now among the cited rows.

The five pending rows are remarks:
- P1 Rem left-corner-real;
- P2 Rems antifield-scope, concat-is-product and reg-role-in-HPL;
- P3 Rem postnikov-staging.

## 2. The axiom ledger

Every counted row is grouped by what its formal results rest on. The grouping is extracted from
the build by `scripts/ledger.py`, not written by hand. Counts are of the 101 counted rows after
the audit of 98034d8 (item 5).

| Group | What a result in it may depend on | Counted rows |
|---|---|---|
| (a) | Lean, with at most propext, Quot.sound and Classical.choice | 71 |
| (b1) | Agda, plain cubical: a file without `--cohesion`, so no modality and no axiom | 8 |
| (b2) | Agda with `--cohesion`, with at most the cohesion layer: the ♭ modality, the crisp induction principles, and ʃ as nullification at a line R with real cohesion | 2 |
| (c) | (b2) plus an axiom about the line R: characteristic 0 or Kock–Lawvere, R a ℚ-algebra, ♭𝔻 ≃ 1 | 12 |
| (d) | (b2) or (c) plus a cited hypothesis: the shape of closed manifolds, de Rham / Myers Conj 3.3.8, Myers' form classifiers (the data `FormData` or any of its axioms) | 11 |

The groups sum to 104 because three rows have both Lean and Agda results and count under both
letters: P1 Thm 3.3 (i) and P3 Thm 4.9 under (a) and (b1), and P1 §3.3's π₀Becoming_ω(C_N) = 0
(r072) under (a) and (d).

- **Lean.** Every result uses only Lean's three standard axioms. Classical.choice appears in all
  71 Lean rows, because Mathlib is classical by design.
- **(d), eleven rows.** Five depend on an axiom about Myers' form classifiers that is essential: the
  statement fails without it, or the only known proof needs it.
  - the non-existence of a section h of q as a morphism (P1 §3.3.2, §3.1.2; exactness at ♭U(1));
  - the gauge-fixing lift's U(1) clause;
  - J(X);
  - Lem coefficient-truncated;
  - Rem flat-vs-charge (♭Λ¹ = ∗).

  For the four ♭Λ¹ = ∗ rows, Agda card 199 proves necessity theorems: for any form data with
  d₀ ∘ ε = 0, the conclusion of the step that uses the hypothesis implies ♭Λ¹ = ∗. It is not a
  refutation independent of `LongExact`: the form data Λᵏ = ℝ, d₀ = d = 0 that show the
  conclusion is not automatic violate `LongExact`. For J(X) and the U(1) clause it concerns the
  step that uses ♭Λ¹ = ∗ (another route is not ruled out), and for Rem flat-vs-charge the
  holonomy reading of the classes, not the bijection with ♭U(1).

  The other six (P1 eq. u1-shape, §2.3, §3.3; P3 Cor phi-vs-reg; P2 Main Theorem (iii) at U(1);
  and P1 §3.3's π₀Becoming_ω(C_N) = 0, r072, since the audit of 98034d8) use only the cited data
  `FormData` (Λᵏ and d), from which ♭BU(1)_conn and Ê are defined. The ledger counts `FormData`
  as a cited hypothesis since the audit of 82a1779; before, the first five were (b) or (c).
- **Constructivity.** Six rows claim constructivity in the paper's own words:
  - P1 Thm 3.3 (i);
  - P3 Thm 3.5, Thm 4.1 and Thm 4.9;
  - P3 Cor caps-as-types;
  - P3 Cor Constructive Sufficiency.

  All six are certified in Cubical Agda with no choice principle; the ledger column is
  *constructive (Agda)*, and it says per result whether the conclusion is an explicit term or
  mere existence (a propositional truncation). P1 Thm 3.3 (i) has both: the explicit synthesis
  map of card 197 is a term, while `additive-synthesis` and its relatives conclude ∥ … ∥₁. P3
  Thm 4.9 (card 196) takes the lift τ : ℤ → ℚ as an input, and P3 Thm 3.5 and Thm 4.1 are terms
  under the (c) module parameters, with no model built. Until this release, two of them were certified only in Lean, where
  choice is always present: the winding number w(θ) and P1 Thm 3.3 (i) for finitely generated
  π₀Becoming. Both are now proved in Agda, in cards 196 and 197.

The full table is in `docs/Ledger.md` and in `site/ledger.html` (blueprint).

## 3. The P3 page

`site/p3.html` (in the blueprint, generated from `docs/P3Statements.md`) is written for readers
outside the project. It lists all 41 numbered statements of P3 in the paper's order. Each has
one plain-language line, its PaperMap rows with ledger group and cards, and the paper's own
text. A lead section first presents the main results:
- End(x) ≅ ℕ;
- the point is not dualizable;
- the Rezk completeness of the causal syntax;
- Bidirectional Stability and Charge-as-Witness at U(1);
- the SU(2) level;
- the k = 0 case.

Statements by status:

| Status | Statements |
|---|---|
| counted (as stated or restricted) | 16 |
| specified (a definition, or a restatement of a counted row) | 7 |
| pending | 1 |
| remark, its claim covered by a card | 8 |
| not a target | 7 |
| cited, not a target | 2 |

A statement with several rows takes the status of its strongest row (counted, then second row,
out of reach, pending, specified, cited-dependent, not a target). The tally changed with the
audit of 82a1779: under the counting rule of #68 some P3 rows that restate a counted row or
define an object are specified; the page now ranks a statement by its strongest row and shows
the pending status (P3 Rem postnikov-staging); and P3 Cor 4.8 is counted restricted at U(1)
(r112), so no statement is cited-dependent. Every numbered statement has a row or a remark
status. The last two, Def 2.1 (identity type)
and Def 2.3 (the charge of a level), were given rows as specified definitions (cards 194, 195).

## 4. Findings sent back to the papers

These are proposals for the author. The papers were not edited. **The 9 December text addresses
findings 1, 2, 3, 5, 6 and 7** (re-sync of 9 December): P2 §6.6.1 drops the K̂ replacement, states
what K̂² = 0 is used for, cites Berglund's Thm 1.5 "coefficientwise in ϰ" with a finiteness
sentence; P1 §2.4.4 adds "The invariant is E = π₁G"; P1 Thm 3.3 (i) reads "finitely generated";
P3 Lem 3.1 deloops E with id_E ∈ Hom(E, E). Finding 4 is about a source, not the papers. The
findings are kept below as sent.

1. **P2 §6.6, the K̂² sentence (card 185).** "The perturbed $i_\delta$, $p_\delta$ and
   $\partial_B^\delta$ do not use $\hat K^{2}=0$, which only $K_\delta$ requires" is false for
   p_δ i_δ = 1. Lean gives a counterexample with p_δ i_δ = ½. Without K̂² = 0, the perturbed maps
   are still chain maps, ∂_B^δ still squares to zero and K_δ is still a homotopy. The identity
   p_δ i_δ = 1, and the side conditions, use K̂² = 0. Proposed: "Without K̂²=0 the perturbed i_δ
   and p_δ are still chain maps, ∂_B^δ still squares to zero and K_δ is still a homotopy; the
   identity p_δ i_δ=1 uses K̂²=0, which the replacement supplies." This does not affect §6.6's
   construction: under P2's Def SDR, K̂² = 0 already holds. **Superseded by the combined
   replacement of finding 3** (`docs/HPLCoalgebra.md` §8.1), which also drops the K̂ ↦ K̂∂K̂ clause.
2. **P1 §2.4.4, E versus π₀hofib.** The text writes E = π₀hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅
   Hom(π₁G, π₁G). The invariant is E = π₁G. The homotopy fiber's π₀ is Hom(π₁G, π₁G), which is
   identified with π₁G when π₁G is cyclic, by evaluation at a chosen generator, and not in
   general (π₁G = ℤ/2 × ℤ/2 gives 16 elements against 4).
   Proposed: drop "E =" and add "The invariant is E = π₁G, with which this group coincides when
   π₁(G) is cyclic." `docs/Audit.md` lists other places that put [η] in E: P1 sec:slice_stab
   (where S_N, which is not cyclic, is among "the groups of this series"), P3 Lem delooping-id,
   and the P3 §3 intro. A related point: the formalization's generator comes from the
   orientation of the line, not from the causal orientation, and no formal statement relates the
   two.
3. **P2, the L∞-morphism justification, and the K̂ ↦ K̂∂K̂ clause.** P2 says the perturbed
   i_δ, p_δ, K_δ "are the L∞-morphisms of [Cattaneo2026]". That needs a justification, and K_δ
   is not a morphism. P2's K̂, with weights r!s!/m! = ∫₀¹ tʳ(1−t)ˢ dt, equals D_K/N (N counts
   the factors in ker p). Hence K̂² = 0 and K̂∂K̂ = K̂, so "after replacing K̂ by K̂∂K̂ if
   necessary" is never needed; and i_δ, p_δ are coalgebra maps and ∂_B^δ a coderivation in every
   arity. **Since #64 this is proved in Lean** (card 198): Lemma 1 and its corollaries on Sym^m
   for P2's K̂ as written, every arity; Props A–C for an abstract coalgebra with a number
   operator, every arity, with its hypotheses proved componentwise for P2's data. Since #78
   (card 208), δ is built from the ℓ_k coefficientwise in ϰ (`deltaK`; `deltaL`, the coderivation
   of each ℓ_k for deconcatenation) and card 198's nilpotence and coderivation hypotheses are
   discharged on the ϰ-truncated object. Not formalized: the assembly into one coalgebra on
   Π_m Sym^m (a completed tensor product), and the ℓ_k on Sym with the unshuffle coproduct. The published
   theorem that covers the construction exactly is Berglund, *Homological perturbation theory
   for algebras over operads*, AGT 14 (2014), Thm 1.5, with his symmetrized tensor-trick
   homotopy (Def 5.1, Prop 5.2, Thm 5.4), checked against arXiv:0909.3485v2. The proposed
   wording is one combined replacement for P2 §6.6.1, in `docs/HPLCoalgebra.md` §8.1: drop the
   replacement clause and cite [LambeStasheff1987, Berglund2014]; replace the K̂² sentence by the
   D_K/N argument and the correct list of what K̂² = 0 is used for (p_δ i_δ = 1, K̂ i_δ = 0,
   p_δ K̂ = 0, the side conditions of K_δ); and replace the L∞ clause by "$i_\delta$ and
   $p_\delta$ are $L_\infty$-morphisms, $\partial_B^\delta$ is the transferred
   $L_\infty$-structure, and $K_\delta$ is the perturbed homotopy … [Berglund2014, Thm. 1.5]
   applies, coefficientwise in $\varkappa$". The bibitem's issue number, pages and DOI are from
   memory and should be checked; `\cite{Cattaneo2026}` stays for everything else it supports.
   Not checked against the text: Loday–Vallette Ch. 10, Huebschmann–Kadeishvili, and
   Cattaneo2026.
4. **The Grandis–Mauri misprint (card 192): a finding about a source, not about P2.** P2 Def HDA
   says the maps are "subject only to the cubical identities". Card 192 checked every identity
   against the printed relations (5) and (16) of Grandis–Mauri, *Cubical sets and their site*,
   TAC 11 (2003), which the author attached. P2 does not cite this paper. Its cubical completion
   cites Brown–Higgins (1981) and Brown–Higgins–Sivera §13.1. One case of (16), on p. 192, is
   misprinted: for γ^β_j δ^α_i with j = i − 1 and α ≠ β the printed value δ^α_i ε_i is wrong, and
   the correct value is δ^α_{i−1} ε_{i−1}. Lean refutes the printed form at n = 2 and proves the
   corrected one. Nothing in P2 changes: P2's precubical identity is (5), dualized, which is
   correct. The note is for whoever uses (16) as printed, perhaps the journal's errata. The dual
   form in Brown–Higgins–Sivera was compared from memory only.
5. **P1 Thm 3.3 (i), "free".** The text of 2 December still reads "free"; by the decision of
   3 December the hypothesis is "finitely generated", and card 183 (Lean) and card 197 (Agda)
   prove that case without choice. Proposed: replace "free" by "finitely generated" (PaperMap,
   "Paper findings").

6. **P3 Lem 3.1, B^{k+1}(π₀hofib) (card 202).** The general-k statement needs E, not π₀hofib:
   π₀hofib ≅ Hom(E, E), which differs from E for non-cyclic E in every degree k. Same point as
   finding 2, at every level. Proposed: write B^{k+1}E and identify the class with id_E ∈ Hom(E, E).
7. **P2, the coalgebra on Π_m Sym^m (card 198 Differences 5).** P2 does not say whether its
   coalgebra on Π_m Sym^m is completed or taken coefficientwise in ϰ. Literally, the number
   operator's inverse is not defined at ϰ = 1 (Pascal-matrix obstruction) and the ⊕_m instance does
   not give local nilpotence. Proposed: state "coefficientwise in ϰ" with the replacement of finding 3.

Not findings (sign and scope notes): the direct identification H²(S²; ℤ) ≅ π₂K₂ by χ is the
negative of card 81's route through ℤ (card 206); lem:two-Z says "canonical" without fixing a sign,
so this is a convention, not an error. P3 Thm 4.6's χ is proved a bijection (card 203); its
agreement with card 100's group isomorphism is not proved.

Sentences the formalization leaves unsupported or qualifies (last round before release; none is
a finding against the text):
- P2 eq. (delta-def), "setting $\varkappa=1$ recovers the unweighted form". Every formal statement
  is coefficientwise in ϰ, and nothing is formalized at ϰ = 1. On Π_m Sym^m, δ at ϰ = 1 is not
  locally nilpotent (card 198 Differences 5). P2's own Rem no-termination places the limit "in
  perturbative order at fixed $N$" (card 215 (b)).
- P2 Prop convergence (iii), "converges in the completion $\widehat{A^{\varkappa}}$". The
  completion is modelled by ℕ → V, and A ⊗ k[[ϰ]] ≅ ℕ → A for finite-dimensional A is not
  formalized (card 215 (b)).
- P2 §6.7, "Interaction needs $2$-cells. On $C_N$ there are none … $\delta(x)=0$ for every field
  $x$". This is consistent with the formalization: 2-cochains on C_N vanish (card 152), and only
  the ghost-sector vertices are non-zero there (card 133). So the interacting chain needs the
  HDA's 2-cells or [P5]'s base; on C_N the field chain is constant at every 𝔤.
- P1 Rem termination-independent, "[P5 §4]", and the author's report that P5's Prop silent states
  the same as card 214: unchecked, since P5 is not in the repository.

Not a finding: P1 Def 2.7 describes reg^inter externally, as a map of the slice picture; the
formalization states it internally, as a morphism over the product context (card 125). This is a
difference of presentation, recorded on card 125, not an error in P1.

## 5. What is not done

- The general (Baer) case of P1 Thm 3.3 (i) and P2 Main Thm (iii) on all of ♭U(1) need a choice
  principle. By the decisions of 3 December they are not targets.
- The L∞-morphism argument (§4, item 3) is in Lean for an abstract coalgebra with a number
  operator. P2's δ is built from the ℓ_k (card 208's `deltaL`: the arity-k coderivations on the
  tensor coalgebra, an odd coderivation of deconcatenation coefficientwise in ϰ). Not
  formalized: assembling P2's componentwise data into one coalgebra on Π_m Sym^m (it needs a
  completed tensor product), the restriction of `deltaL` to Sym with the unshuffle coproduct,
  and D² = 0 ⇔ the L∞ relations (card 208, Differences 2, 4, 5).
- The external (∞,1)-layer (∞-operads, factorization homology, Lurie's theorem), the operator
  form of P1's continuum limit (strong resolvent convergence, §4.3) and the identification of the
  limit with the Hodge spectrum (§4.8; the eigenvalue limit itself is proved, card 20), and P1 Lem
  compactness-failure (i), (ii) are left for Step 10 and later (`docs/Roadmap.md`).
- **The headline theorem's hypotheses** (`docs/HeadlineHypotheses.md`, #86). `pass-U1` uses, of
  Myers' form classifiers, only Λ¹ and d₀, and four components of the resolution (ε injective,
  d₀ ∘ ε = 0, ker d₀ ⊆ im ε, ♭Λ¹ = ∗), all in its hexagon parts (3) and (7). Narrowing the
  parameters to these takes about 1–2 days and leaves the row in (d). Constructing the
  classifiers needs a tiny 𝔻 (CohesivePlan §7) and is not possible under the project's rules. A
  (c)-group restricted pass without connections is possible (about 2–3 days), but it would lose
  the Synthesis lift and the regulator.
- **The ℓ_k as one family.** At abelian 𝔤, `u1_dynamics` takes ℓ_k = 0 as a hypothesis. It is
  supplied by cards 73, 79 and 205 for the components constructed, not for one constructed family
  of multilinear brackets on L(HDA, 𝔤) (card 215).
- **No formal Lean–Agda bridge.** `u1_dynamics` (Lean) and `pass-U1` (Agda) are matched through
  the PaperMap (r094 with r129) and P2 Rem DK-summary, not by a theorem (card 215 (c), README seam
  section).
- **Beyond the scope**, and not planned here: non-passive promotion data ([P5]), the interacting
  chain on a base with 2-cells for a specific non-abelian lattice datum, and the limit ϰ = 1.
- The eleven (d) rows stay (d) (§2). Open questions: no section without exactness at ♭U(1); the U(1)
  clause and J(X) by a route that avoids card 118's step (B), whose conclusion implies ♭Λ¹ = ∗
  given d₀ ∘ ε = 0 (card 199).
- Deferred from the audit of 82a1779: the link from [η]_O (defined from g, cards 85, 127, 131) to
  the tower's cell (cards 124, 159), done at U(1) in the round of 9 December (card 201); the instance of card 198's `CoalgNumber` on Sym with the
  unshuffle coproduct (its hypotheses are verified for deconcatenation only; attempted in the round of 9 December and stalled, card 198 Differences 5); and connecting
  card 197's `Hexagon` record to the shared hexagon of cards 116 and 168 (done in the round of 9 December, card 204).

## 6. Pull requests in this release note

| PR | Content |
|---|---|
| #59 | P2's L∞-morphism claim: paper proof (`HPLCoalgebra.md`) and Berglund's Thm 1.5 |
| #60 | P3 Defs 2.1, 2.3: Agda cards 194, 195 (specified) |
| #61 | The (d) rows: P2 Main Thm (iii) without form classifiers; four rows to (c) |
| #62 | Constructivity on the Agda side: w(θ) and P1 Thm 3.3 (i) without choice (cards 196, 197); ledger column |
| #63 | This release note, first draft |
| #64 | P2's K̂ = D_K/N, K̂² = 0, K̂∂K̂ = K̂, and Props A–C in Lean (card 198); combined replacement for P2 §6.6.1 |
| #65 | Given d₀ ∘ ε = 0, the conclusions of the four `Infinitesimal` rows imply ♭Λ¹ = ∗ (Agda card 199; restated in the audit of 82a1779) |
| #66 | Audit preparation: README order, this note, stale headers |
| #67 | Audit of 82a1779, item 1: ledger tooling (FormData in (d), a file for every name, (b) split into plain cubical and `--cohesion`, constructivity kinds) |
| #68 | Item 2: one counting rule (one row per paper statement); new totals (§1) |
| #69 | Item 3: r132, R = ℤ (card 200), cards 199, 198, 197, [η]_O, card 125 |
| #70 | Item 4: stale documentation |
| #71 | Round of 9 Dec, item 1: the tower's cell at U(1) and its class = [η]_O from g; Bidirectional Stability on the cell (card 201) |
| #72 | Item 2: Lem 3.1 and Thm 4.6 for every k ≥ 1, E abelian, via K(G,n); instance at SU(2) (cards 202, 203) |
| #73 | Item 3, stalled: the Pascal-matrix obstruction to `CoalgNumber` on Π_m Sym^m (card 198 Differences 5, `HPLCoalgebra.md` §6, §9) |
| #74 | Item 4: Defect, ReturnPath, ChargeConcat on ʃBU(1)_conn; card 197's `Hexagon` = the shared hexagon (card 204) |
| #75 | Item 5: χ₂ against π₂K₂ directly (card 206); ℓ_k = 0 for k ≥ 3 at abelian 𝔤 (card 205) |
| #76 | Round after the paper pass of 9 Dec, item 1: re-sync to the 9 December texts; card 187 a cited fact; Lem two-Z by the direct route (card 206) |
| #77 | Item 2: χ and Φ are group isomorphisms for every k ≥ 1, E abelian (card 207) |
| #78 | Item 3: P2 §6.6.1's coefficientwise finiteness (cone-locality of the HPL on Π_n Π_m Sym^m); δ from the ℓ_k as an odd coderivation of deconcatenation; card 198's nilpotence hypotheses discharged on the ϰ-truncated object (card 208) |
| #79 | Item 4: the end-to-end U(1) pass on C_N in the --cohesion layer, one statement `pass-U1` (test datum, discrete→cohesive bridge, flat Synthesis lift with the section built from P = 0, [η]_O = n, Φ(−n) cancelling on 2-cells, reg^intra(σ♭) = p seeding the next pass); the link from the Synthesis output to the gauge transformation is stated as missing (card 209) |
| #80 | Round after the paper pass of 9 Dec, item 1: P2 Def 6.9 in cohesive form (R-valued lifts along BR → BU(1), the winding map, π₀ of the lifts of f₀ ≅ ℤ); `pass-U1` restated as one composite through the Synthesis state [f₀] (cards 210, 209) |
| #81 | Item 2: P3 Rem flatness-holds — ♭g = ∗, every crisp curvature datum on C_N has class 0, every crisp state is flat with ε_O = 0; F(C_N) = 0 as a type is not provable here (π₀(g) is a retract) and needs a dimension axiom on the form classifiers (card 211) |
| #82 | Item 3: P3 Lem 3.1's cyclic clause for every cyclic E — evaluation at a generator Hom(E,E) ≅ E, id_E ↦ the generator, on the obstruction class at ℤ/2, ℤ/3, ℤ for every k ≥ 1, and at SO(3) (card 212); card 207's Φ against card 100's Φ_G: equal iff a twist u ∈ Aut(E) is the identity, u = ±1 at ℤ, not decided (card 213) |
| #83 | Item 4: the two-level tower run — level 1 is `pass-U1`; at the promotion to SU(2) the fibre of s is ΩʃBSU(2) (E = ℤ, k = 3), the promotion datum at level 1's accumulated data is contractible, so no extraction with E = ℤ exists and the second pass is not seeded; stopped there (card 214) |
| #84 | Last round before release, item 0: the two-level run (card 214) recorded as the scope boundary of P1–P3 — passive on the data P1–P3 produce, non-passive data referred to [P5] (card 214, Roadmap) |
| #85 | Last round before release, item 1: dynamics — at U(1) δ = 0, the HPL returns the free data and the chain is constant (`u1_dynamics`); the non-abelian chain order by order in ϰ (what is proved, and what P2 asserts beyond it: the completion, ϰ = 1); the Lean–Agda link to `pass-U1` as a PaperMap matching (card 215, README seam) |
| #86 | Last round before release, item 2: scoping report on the hypotheses of `pass-U1`, no implementation (docs/HeadlineHypotheses.md, linked from card 209 and the README) |
| #87 | Last round before release, item 3: this note brought up to date (§0, counts, scope boundary, open items); the README's first screen for an outside reader (what is proved, the ledger table, the scope); `scripts/Axioms.lean` lists card 215's results (922) |
| #88–#93 | Pre-release cleanup round (audit of 98034d8), items 1–6: README first screen and this note; stale and wrong text; `HeadlineHypotheses.md` corrections; the P3 page; the counting checks (r026, r085, r072, r087/r088); P1 with item 90 (Borsten et al.) |
| this PR | Final re-sync before release: the published P1–P3 installed; card 187 and its row re-quoted (SGA 4 and HTT in place of Stacks 00XT); the published DOIs throughout; this note finalized for v1.0; `CITATION.cff` and `.zenodo.json` |

Groups after #66: (a) 80, (b) 13, (c) 17, (d) 5. After #70, with FormData in (d), the split of
(b), and the counting rule: (a) 72, (b1) 8, (b2) 2, (c) 12, (d) 10.
After #75 and #78–#87 the groups are unchanged: (a) 72, (b1) 8, (b2) 2, (c) 12, (d) 10. The new
names sit in rows already in their group (card 215's in r094, (a)). After item 5 of the cleanup
round (audit of 98034d8): r088 becomes a second row of r087 and r072 gains the Agda proof
`Bc-contr`, so (a) 71, (b1) 8, (b2) 2, (c) 12, (d) 11 (101 counted rows). The final re-sync
before release changes no row: (a) 71, (b1) 8, (b2) 2, (c) 12, (d) 11.

## 7. Documents that describe an earlier state

Kept as historical records, not updated: `docs/CohesivePlan.md` (Stage 12 plan, 25 November),
`docs/SurveyEF.md`, `docs/SurveyStage20.md`, `docs/SurveyStage22.md`, `docs/SurveyStage24.md`,
`docs/SurveyStage26.md` (surveys, each frozen at its stage), `docs/release-notes-v1.0.md`,
`v1.1.md` and `v1.2.md` (drafts written for tags `v1.0`–`v1.2` that were never created: the
repository has no tags; superseded by this note, and each now says so at its top), and `docs/RemarkAudit.md` (Step 0 audit; current
statuses are in the PaperMap). `agda/README.md` opens with its Stage 8 description; its file
table is current. Signed cards keep their original text, with later notes added above the
sign-off line.
