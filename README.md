# SRFormal

[![DOI](https://zenodo.org/badge/github/1465974914.svg)](https://doi.org/10.5281/zenodo.25069352)

SRFormal machine-checks three papers of the *Spectral Realization* series (P1–P3). The papers
model a physical process as a sequence of *passes* through the differential cohomology hexagon of
a cohesive ∞-topos, organized by a causal factorization algebra and a directed bordism category.
What it proves, in brief:

- **One U(1) pass on the cycle graph C_N**, as a single Cubical Agda statement `pass-U1`
  (cards 209, 210), in Shulman's cohesive type theory with Myers' form classifiers as a cited
  hypothesis. Over C_N the shape-class group Bc = π₀(C_N → ʃBU(1)_conn) = H²(S¹; ℤ) and the de
  Rham corner P(C_N) are both trivial. So the Synthesis map is constant, and reg ∘ Synth = id
  holds in a one-point set, on π₀ classes. The charge n lives in the gauge transformations
  (π₀ of the lifts of the trivial state ≅ ℤ) and is read off the R-valued lift selected by the
  input Θ, which is how P2 Def 6.9 and P3 Thm 4.9 read it. Its class [η]_O on the intrinsic cell
  is n, and Φ(−n) cancels it on 2-cells.
- **The algebra around that pass**, in Lean 4 with Mathlib:
  - the filtered homological perturbation lemma on P2's Π_m Sym^m, at the cochain/SDR level;
  - the coalgebra and L∞-morphism statements, for an abstract coalgebra with a number operator
    (deconcatenation);
  - the pass chain order by order in a formal parameter ϰ;
  - at U(1), `u1_dynamics`: no interaction corrections. It assumes ℓ_k = 0 for k ≥ 2, which cards
    73, 79 and 205 supply for the components the repository constructs.
- **The directed bordism category** Bord^dir_1 is the free symmetric monoidal 1-category on one
  endomorphism, for functors into symmetric monoidal 1-categories (End(x) ≅ ℕ, no duals; counted
  restricted, r011).

The Lean dynamics and the Agda pass are matched statement by statement through the PaperMap (rows
r094 and r129), not by a formal bridge.

Each of 101 paper statements is counted, as stated or in an explicitly restricted form, together
with what it rests on:

| Group | What the results rest on | Counted statements |
|---|---|---|
| (a) | Lean 4 + Mathlib, with only `propext`, `Quot.sound`, `Classical.choice` | 71 |
| (b1) | Cubical Agda, `--safe`, no modality and no axiom | 8 |
| (b2) | Cubical Agda with `--cohesion`: the ♭ modality, crisp induction principles, and the shape ʃ as nullification at a line R with Shulman's axiom R♭ | 2 |
| (c) | (b2) plus an axiom on R: characteristic 0, Kock–Lawvere, R a ℚ-algebra, or ♭𝔻 ≃ 1 | 12 |
| (d) | (b2) or (c) plus a cited hypothesis: Myers' form classifiers, or de Rham / the shape of closed manifolds | 11 |

Three statements have both Lean and Agda results and count under two letters (two in (a) and
(b1), one in (a) and (d)), so the column sums to 104. There are no `sorry`s, no postulates and no new axioms. In the `--cohesion` files the
cohesive axioms, the axioms on the line and the form-classifier hypotheses enter as module
parameters (see Foundations). The headline pass (`pass-U1`, card
209) is in (d); [`docs/HeadlineHypotheses.md`](docs/HeadlineHypotheses.md) says what each of its
hypotheses is used for.

**Scope.** The scope is P1–P3, in their published versions on Zenodo
(P1 [10.5281/zenodo.25066823](https://doi.org/10.5281/zenodo.25066823),
P2 [10.5281/zenodo.25066950](https://doi.org/10.5281/zenodo.25066950),
P3 [10.5281/zenodo.25067027](https://doi.org/10.5281/zenodo.25067027); the LaTeX sources are in
[`papers/`](papers), and the whole series is listed under [The papers](#the-papers)). The other papers the texts cite (P0 and P4–P9) are
outside the repository; three rows quoting P4 Thm 8.1 are kept as uncounted references. The scope
ends at the two-level run of card 214. After the U(1) pass, the promotion to SU(2) is passive on
the data P1–P3 produce: the promotion datum is contractible and no second pass is seeded. That
step uses the cited hypothesis `ClosedManifoldShape` for SU(2) (group (d)). P1 refers the
non-passive case to P5, which is not formalized here. Also outside the scope:
- the external (∞,1)-categorical layer (∞-operads, factorization homology, Lurie's theorem);
- the quantum BV pushforward;
- the operator form of P1's continuum limit (a⁻²Δ₀ → −d²/dθ² in the strong resolvent sense,
  §4.3) and the identification of the limit with the Hodge spectrum (§4.8; the eigenvalue limit
  itself is proved, card 20), and P1 Lem compactness-failure (i), (ii);
- the limit ϰ = 1 of the perturbation series.

## How to read this repository

Every formalized statement has a statement card: 120 Lean cards in [`cards/`](cards) and
96 Cubical Agda cards in [`agda/cards/`](agda/cards). Each card quotes the paper, gives the Lean
or Agda statement, and lists every difference between them. Every card behind a counted row is
signed. Four specification cards (Agda cards 121–123 and 126, statements specified, not
counted) carry an open sign-off line.
- [`docs/PaperMap.md`](docs/PaperMap.md) maps each paper statement to its formal names and cards.
- [`docs/Ledger.md`](docs/Ledger.md) has the full axiom ledger.
- [`docs/ReleaseNote.md`](docs/ReleaseNote.md) is the consolidated summary for review, with the
  findings sent back to the papers.
- The blueprint site [`site/index.html`](site/index.html) links every row to its declarations.

The rest of this page gives what is proved, paper by paper, then the axiom ledger, then the
caveats on the foundations.

## What is proved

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

"Restricted" is spelled out row by row in the PaperMap's difference column and in each card.
The rows per paper and category are generated by `scripts/blueprint.py` and checked by
`scripts/check.sh`. The split into "as stated" and "restricted" is the Class column of each
PaperMap row, and `scripts/blueprint.py --check` fails if the PaperMap's summary disagrees with it.
The counting rule (one row per paper statement; definitions and restatements are specified; "as
stated" only when the formal statement is the paper's, not a 1-categorical or U(1) form) is stated
in the PaperMap under "How the rows are counted". Before the audit of 82a1779 the counts were
113 counted (43 as stated, 70 restricted) and 36 specified.

**P1 — Spectral Realization.**
- *The syntax of the generation step* (§2), in an abstract monoidal setting with a category V and
  an object D standing for the base topos and the formal disk: the generative functor Λ, the step
  input, runs and their indices, the classifiers, the tower maps, the tower of slices, and the
  lax evaluation.
- *The U(1) level on the pass graph C_N* (§4): the incidence matrix and Laplacians, the spectrum
  4 sin²(πk/N) and its continuum limit, the DEC action, the background field and its holonomy,
  winding and large gauge transformations, and π₁(U(1)) ≅ ℤ.
- *Spectral Realization on classes* (§3.3), with exactness taken as hypotheses: Analysis retracts
  Synthesis, the residual, the split idempotent and the gauge-fixed sector, the additivity defect,
  and the U(1) instance. Also Prop 2.6, the convergence of the intra-node chain, through its twin
  in P2.
- *The flat holonomy on its cohomology side*: at C_N, H¹(C_N; ℝ) ≅ ℝ, H¹(C_N; ℤ) ≅ ℤ,
  J(C_N) = H¹(ℝ)/H¹(ℤ) ≅ ℝ/ℤ ≅ U(1), H¹(C_N; ℝ) ≅ ℋ¹ and H²(C_N; ℤ) = 0; at S², in Cubical
  Agda, H¹(S²; G) = 0 for every abelian G, so J(S²) = 0.
- *The homotopy layer at U(1)*, in Cubical Agda (§4.1, Lem two-Z, Lem large-gauge-charge), with
  U(1) modelled by its homotopy type S¹:
  - ΩS¹ ≃ ℤ by encode–decode;
  - the suspension isomorphism H̃¹(S¹; ℤ) ≅ H̃²(S²; ℤ) with its naturality, sending charge n to n;
  - π₂(K(ℤ,2)) ≅ ℤ;
  - π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹; ℤ) ≅ ℤ with the winding reading;
  - S¹ ≃∙ K(ℤ,1), derived by Eilenberg–MacLane recognition.
- *The halting condition, eq. (halting), with the shape as a parameter*, in Cubical Agda: for a
  pointed k-connected X with π_{k+1} X ≅ E, τ_{≤k+1} X ≃∙ K(E, k+1). It rests on the
  Eilenberg–MacLane recognition theorem, proved for every n: a pointed (n−1)-connected
  n-truncated type with π_n ≅ G is K(G, n).

See the PaperMap tables
[P1 §2](docs/PaperMap.md#p1--the-generative-functor-runs-classifiers-and-the-tower),
[P1 §4](docs/PaperMap.md#p1-4--the-u1-level-on-the-pass-graph-c_n-stage-3),
[P1 §3.3](docs/PaperMap.md#p1-33-and-p3-lem-roundtrip--spectral-realization-on-classes-stage-6) and
[the Agda layer](docs/PaperMap.md#p1-and-p3--the-homotopy-layer-in-cubical-agda-stage-8).

**P2 — Causal Factorization Algebras.**
- *Hodge theory and large gauge on C_N* (§6.2–6.3), including the exact sequence
  0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1. In Cubical Agda, the realization of C_N is the circle, so
  π₁(C_N) ≅ ℤ, as Cor 6.14's flat moduli Hom(π₁(C_N), U(1)) uses.
- *The DEC-level BV complex on any finite directed graph* (§2, §6.1–6.6): strong deformation
  retracts, Green's operators, the antifield-doubled complex and its cohomology, the Hodge and
  forward SDRs, and the master action.
- *The Homological Perturbation Lemma*, proved here because Mathlib lacks it, and *the pass chain*
  (§2.3, §6.6–6.8): the interaction filtration, the n-th pass at filtration degree n, convergence,
  causality, the HPL dictionary, and the tensor-power lift.
- *The combinatorics of §3–§5*:
  - the causal domain and no spacelike separation;
  - the causal factorization algebra in its discrete model k[G] (unit, associativity, local
    constancy, commutativity exactly for abelian G);
  - precubical sets and the product 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r of r pass graphs, with its n-cubes described for
    every r, and cubical chains with ∂² = 0;
  - the brackets ℓ₁, ℓ₂ and Thm "The brackets" (i)–(iii);
  - the plaquette holonomy to second order, with its flatness, curvature and abelian corollaries;
    and, in a Banach algebra, with an O(t³) remainder along the scaling A ↦ tA.

A table maps the parts of the Main Theorem to the cards that prove them. See the PaperMap tables
[§6.2–6.3](docs/PaperMap.md#p2-6263--hodge-theory-and-large-gauge-on-c_n-stage-3),
[§2 and §6.1–6.6](docs/PaperMap.md#p2-2-and-6166--the-sdr-and-the-dec-level-bv-complex-stage-4),
[§2.3 and §6.6–6.8](docs/PaperMap.md#p2-23-and-6668-p1-prop-25--the-hpl-and-the-pass-chain-stage-5),
[§3–§5](docs/PaperMap.md#p2-35--the-causal-factorization-algebra-hdas-and-brackets-stage-7) and
[the Main Theorem](docs/PaperMap.md#p2-main-theorem-thmmain-where-its-parts-are-formalized).

**P3 — Causal Topological Quantum Field Theory.**
- *The directed bordism category Bord^dir_1* (§5). It is symmetric monoidal, End(x) ≅ (ℕ, +, 0),
  the causal step f is not invertible, x has no duals, and there are no closed causal curves.
- It is not closed under orientation reversal (Cor 5.5(iv)). The Lean states the combinatorial
  content: a dagger exists, but every dagger fixes f, so none reverses the causal step.
- It is the free symmetric monoidal category on one object with one endomorphism. Evaluation at
  (x, f) is an equivalence of categories. Its hom-sets are wreath products:
  End(x^{⊗n}) ≅ ℕ ≀ Sₙ, each endomorphism being a tuple of powers of f followed by a permutation.
- *Also from P3*: the Synthesis–Analysis roundtrip on classes, and the computational content of
  Thm 4.9 at U(1) (a computable winding number).
- *The identity-type theorems of §2–§4*, in Cubical Agda, with the shape corner modelled by
  K(ℤ,2), or K(E, k+1) in general:
  - Lem 3.1: E ≅ π_{k+1}(K(E, k+1)) for abelian E, by iterated delooping, and E ≅ π₁(B E) at
    k = 0 for any group; for every k ≥ 1 with P1's E (the lowest homotopy group of the fibre),
    τ_{≤k+1}ʃBG ≃ K(E, k+1), π₀ hofib ≅ Hom(E, E), and the class is id_E (card 202);
  - Prop 2.6: Id_{Id(A,A)}(refl, refl) is a group ≅ ℤ, refl has class 0, and −n cancels n;
  - Thm 3.5 at U(1): the class equation [σ] = Σ(charge) = [η]_O, and the return 2-path σ⁻¹ whose
    composite with the obstruction is refl;
  - Thm 4.1 at U(1): Φ : ℤ ≅ π₂(K(ℤ,2)), with each Φ(n) a 2-loop;
  - Thm 4.6: its Eilenberg–MacLane part for any abelian E, and its H-space form. Free and based
    classes agree for a connected H-space G, so the charge [S^k, G] is π_k(G); π_k(G) is abelian,
    so E := π_k(G) needs no hypothesis; the Postnikov map G → K(π_k G, k) is constructed; and
    for every k the charge is a group under pointwise multiplication, with Φ_G a group
    isomorphism; [η]_O read through the Postnikov map is the charge, for every k (card 203).

See the PaperMap tables [P3 §5](docs/PaperMap.md#p3--causal-topological-quantum-field-theory-5),
[the roundtrip](docs/PaperMap.md#p1-33-and-p3-lem-roundtrip--spectral-realization-on-classes-stage-6),
[Thm 4.9](docs/PaperMap.md#p3-thm-49-at-u1-stage-3) and
[the Agda layer](docs/PaperMap.md#p1-and-p3--the-homotopy-layer-in-cubical-agda-stage-8).

**Since the cohesive layer (Stages 13–19 and the steps of 3–8 December), among others:**
- P1: ʃU(1) ≃ S¹ and ʃBU(1) ≃ K(ℤ,2) from the axioms (cards 106, 108); J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ)
  at n = 1 for every crisp X, as groups (cards 118, 130); the coefficient object is 1-truncated
  and π₂(reg^intra) = 0 (card 128); Thm 3.3 (i) for finitely generated π₀Becoming, in Lean and
  without choice in Agda (cards 183, 197).
- P2: the pass filtration at all orders, the Maurer–Cartan limit, the BV Laplacian with Berezin
  integration (cards 178, 184, 180); the Koszul-signed SDR on Ŝ(A[1]) and the filtered HPL on it
  (card 190); P2's K̂ is D_K/N with K̂² = 0 and K̂∂K̂ = K̂, and i_δ, p_δ are coalgebra maps and
  ∂_B^δ a coderivation in every arity, for an abstract coalgebra with a number operator whose
  hypotheses are proved componentwise for P2's data (card 198).
- P3: every numbered statement has a row or a remark status; the blueprint's P3 page
  (`site/p3.html`) lists them in order.
- One U(1) pass on C_N, end to end, as one Agda statement `pass-U1` (cards 209, 210); the
  curvature corner over C_N (card 211); the two-level run to SU(2), passive on P1–P3's data,
  which is the scope boundary (card 214).
- Dynamics: at U(1) δ = 0, the HPL returns the free data and the chain is constant
  (`u1_dynamics`, card 215); P2 §6.6.1's coefficientwise finiteness (card 208).

**The axiom guarantee.** Every Lean result builds with **no `sorry`** and no new axioms. Each one
depends only on the standard axioms **`propext`, `Classical.choice` and `Quot.sound`**.
`scripts/Axioms.lean` checks this for all **922** results it lists (`lake env lean scripts/Axioms.lean`).

**All checks at once:** `scripts/check.sh` runs the Lean build and axiom check, the Agda build (`agda/build.sh`), and the blueprint check. **Blueprint site:** [`site/index.html`](site/index.html) is generated by `scripts/blueprint.py` from `docs/PaperMap.md` and the cards: one row per P1–P3 statement with its class, category (counted, specified, out of reach), cards (status, sign-off) and formal names linked to their declarations. `--check` fails if a name is not declared in the file the PaperMap gives, a card is missing, a row has no class, or the site is stale.
Every Agda result (the cards in [`agda/cards/`](agda/cards), code in [`agda/`](agda)) is checked with
**`--cubical --safe --guardedness`**, which rejects postulates, unsafe pragmas and holes
(`agda/build.sh`). The files under `agda/SRFormal/Cohesion/` add `--cohesion` and take the axioms of
Foundations as module parameters.

## Axiom ledger

What each counted statement depends on, extracted from the build by `scripts/ledger.py` (Lean
`#print axioms`; Agda's own type of each result, module parameters included) and checked by
`scripts/check.sh`. Groups: (a) Lean with the standard axioms; (b1) plain cubical Agda, with no
modality and no axiom; (b2) Agda with `--cohesion` and at most the cohesion layer; (c) (b2) plus
an axiom about the line; (d) (b2) or (c) plus a cited hypothesis. "Foundations" below says
what each axiom is; [`docs/Ledger.md`](docs/Ledger.md) has the boundary between the groups and
the full table. A row formalized in both systems counts in both groups.

The headline theorem `pass-U1` (card 209, row r129) is in group (d).
[`docs/HeadlineHypotheses.md`](docs/HeadlineHypotheses.md) takes its hypotheses one by one:
what each is used for, whether at U(1) on C_N it could be removed, weakened to (c) or
constructed, and at what cost.

For readers outside the project, the blueprint's P3 page (`site/p3.html`, generated from
[`docs/P3Statements.md`](docs/P3Statements.md)) lists every statement of P3 with its status, its
ledger group and one line in plain language, the directed-cobordism results first.

<!-- LEDGER:BEGIN (generated by scripts/ledger.py) -->
| Group | What a result in it may depend on | Counted rows |
|---|---|---|
| (a) | Lean, with at most propext, Quot.sound and Classical.choice | 71 |
| (b1) | Agda, plain cubical: a file without `--cohesion`, so no modality and no axiom (Cubical Agda with `--safe` alone) | 8 |
| (b2) | Agda with `--cohesion`, with at most the cohesion layer: ♭, the crisp induction principles, and ʃ as nullification at a crisp ring R with real cohesion R♭ | 2 |
| (c) | Agda, (b2) plus an axiom about the line R: characteristic 0 or Kock–Lawvere (`LineAxioms`), R a ℚ-algebra, ♭𝔻 ≃ 1 | 12 |
| (d) | Agda, (b2) or (c) plus a cited hypothesis of `Cohesion/Cited.agda`: the shape of closed manifolds, de Rham / Myers Conj 3.3.8, Myers' form classifiers (the record `FormData` or any of its axioms) | 11 |

A row with Lean and Agda names counts under both letters. Lean: 71 counted rows (propext 71, Quot.sound 71, Classical.choice 71, none 0). Agda: 33 counted rows, 8 of them without `--cohesion`; 18 have Agda names in more than one group and are counted under the highest. Constructivity: 6 rows claim it in the paper, and 6 of them are certified by Agda results with no choice principle, 5 of these with an explicit term for every result (column *constructive (Agda)*, which also lists the inputs a row leaves open). Full table: [`docs/Ledger.md`](docs/Ledger.md), and `site/ledger.html` in the blueprint.
<!-- LEDGER:END -->

**Where constructivity is certified.** Cubical Agda without postulates is constructive, so
the Agda rows carry the series' constructive claims. P3's BHK claim (Rem bhk-interpretation:
the witness σ is exhibited, "the proof of Theorem 3.5 is constructive") is certified at U(1)
by the Agda rows of Thm 3.5, Thm 4.1 and Cor "Constructive Sufficiency" (cards 85, 86, 127),
groups (c), (c) and (b1). The winding number w(θ) = (θ_N − θ_0)/2π that the BHK remark relies on (P3
Thm 4.9 at U(1)) and P1 Thm 3.3(i) for finitely generated π₀Becoming_ω(X) were certified only in
Lean, where Mathlib's classical axioms appear in `#print axioms` whatever the proof does (cards
30, 183). Both are now proved in Agda with no choice principle (cards 196, 197). The ledger's
column *constructive (Agda)* marks every row whose paper statement claims constructivity.

## Foundations

**Caveats in brief.**
1. **Lean is classical.** Mathlib uses `Classical.choice`; all 71 counted Lean rows show it. The
   constructive claims of the papers are certified on the Agda side (Axiom ledger above).
2. **The cohesive layer is axiomatic.** Its axioms (Shulman's real cohesion, Myers' smooth
   reals, characteristic 0, ♭𝔻 ≃ 1, R a ℚ-algebra) are module parameters, never postulates, and
   hold in the ∞-Cahiers topos; but soundness of crisp type theory with univalent universes in
   ∞-toposes is conjectural (Shulman Rem 7.5, Myers Rem 1.5.4).
3. **Cited hypotheses.** Eleven counted rows (group (d)) rest on `Cohesion/Cited.agda`. Five use
   an axiom about Myers' form classifiers: exactness at ♭U(1) (one row) and ♭Λ¹ = ∗ (four rows).
   Each of these is essential: the statement fails without it, or the only proof found needs it.
   For ♭Λ¹ = ∗ the necessity is a theorem given d₀ ∘ ε = 0 (Agda card 199). The other six
   (P1 eq. u1-shape, §2.3, §3.3; P3 Cor phi-vs-reg; P2 Main Theorem (iii); and, since the audit
   of 98034d8, P1 §3.3's π₀Becoming_ω(C_N) = 0, row r072, through `Bc-contr`) use only the cited
   data `FormData` (the objects Λᵏ and d), from which ♭BU(1)_conn and Ê are defined. The first
   five were in (b) (now (b2)) or (c) before the audit of 82a1779 counted `FormData` as a cited
   hypothesis. The shape of
   closed manifolds and de Rham's theorem are also cited; no counted row rests on them (the SU(2)
   and SO(3) levels, cards 175 and 176, need the first and are not counted).
4. **No formal bridge between Lean and Agda.** The two systems share no terms; the
   correspondence is mathematical, made in the cards (section "The Agda–Lean seam").
5. **Restricted forms.** 64 of the 101 counted rows are proved with an extra hypothesis or in a
   restricted form (often at U(1), or n = 1); the cards say exactly how.

The Lean part uses Lean 4 and Mathlib with the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The Agda homotopy layer (cards 80–103) uses Cubical Agda with
`--cubical --safe --guardedness`; univalence is a theorem there, and nothing is assumed.

The synthetic cohesive layer (Stage 13, cards 104–108, [`agda/SRFormal/Cohesion/`](agda/SRFormal/Cohesion))
adds axioms. It follows Shulman's real-cohesive HoTT ([Sh] = arXiv:1509.07584v3) with Myers'
smooth reals ([My] = arXiv:2106.15390v2).

**How the axioms enter.** Each axiom is a *type* defined in `Cohesion/Axioms.agda`. A module that
uses it takes an inhabitant as a module parameter (crisp, `@♭`, where the axiom mentions ♭), or,
for the ring axioms, reads it as a field of the record `LineAxioms`. Nothing is postulated. Every
module is checked with `--safe` (and `--cohesion`). So every result holds in any model of the
axioms it takes as parameters. Agda 2.8 rejects record fields whose type mentions ♭, so those
axioms are parameters, not fields (card 104).

| Axiom | Source | How it enters | Used by |
|---|---|---|---|
| Crisp ♭-induction | [Sh] Lemma 5.1 | type `♭Crisp`; crisp module parameter | cards 110, 112–116 ([Sh] Thm 6.18, ♭♭A ≃ ♭A) |
| Crisp Id-induction | [Sh] Thm 5.6 | type `J♭Crisp`; crisp module parameter | cards 105–108, 110–117 |
| Crisp truncation-induction | [Sh] Thm 5.8 | type `∥∥Crisp`; crisp module parameter | cards 105, 108, 110–117 |
| Crisp S¹-induction | [Sh] Thm 5.7 and the remark after it | type `S¹Crisp`; crisp module parameter | cards 105, 106, 108, 111, 112, 116, 117 |
| The line R | P1 eq. (formal-disk); [My] Assumption 1 | a commutative ring `Rring`; crisp module parameter | cards 104–108 |
| R has characteristic 0 | [My] Assumption 1; used as in [Sh] Cor 9.4 | field `char0` of `LineAxioms`; cards 106–108 take its type as a crisp module parameter | cards 106–108 |
| Kock–Lawvere for 𝔻 = {d : R \| d² = 0} | Kock, *SDG*, Part I §1; P1 eq. (formal-disk) | field `KL` of `LineAxioms` | part of the layer; not used by cards 105–108 |
| Real cohesion (R♭): a crisp type is discrete iff it is R-null | [Sh] §8 Axiom R♭; [My] Axiom ℝ♭ | types `R♭→`, `R♭←`; crisp module parameters | `R♭→`: cards 106, 108, 110–117; `R♭←`: cards 108, 110–117 |
| The only crisp infinitesimal is 0: ♭𝔻 ≃ 1 | P1 §2.2 ("a map from an ordinary Cartesian space into D factors uniquely through its point"); model: global points of 𝔻 in the Cahiers topos are {0} | type `♭𝔻≃1`; crisp module parameter | Stage 16 |
| R is a ℚ-algebra | standard in SDG; model: C^∞(ℝ) ⊇ ℚ | type `ℚAlgebra`; crisp module parameter | Stage 16 (card 119) |
| Unity of Opposites | [My] Axiom 2 | not an axiom: it follows from R♭ once ʃ is R-nullification (card 104; `UoO` in `Hexagon.agda`) | derived, used by card 110 |

The shape ʃ is *defined* as nullification at R (the library's `Null`), not assumed. Stage 13 (b)
re-bases the U(1) cards of Stages 8–11 on ʃU(1) and ʃBU(1). Those cards modelled U(1) by S¹ and
the shape corner by K(ℤ,2); the re-based statements are about the shapes themselves, which are
proved from these axioms to be S¹ ≃ K(ℤ,1) and K(ℤ,2).

**The common model.** Every axiom holds in the ∞-Cahiers (∞-Dubuc) topos of formal smooth
∞-groupoids, SynthDiff∞Grpd (Schreiber, *Differential cohomology in a cohesive ∞-topos*,
Def. 4.5.7 and Rem. 4.5.6, as cited in [My] p. 28). [`docs/CohesivePlan.md`](docs/CohesivePlan.md) §2
gives the source and the model for each axiom.

**The open point.** Soundness of crisp type theory with univalent universes in ∞-toposes is
conjectural (Shulman Rem 7.5, Myers Rem 1.5.4). So "holds in SynthDiff∞Grpd" is the intended
reading, not yet a theorem about the semantics.

**Cited hypotheses.** Results that hold in the model but that the synthetic theory does not
prove are types in `Cohesion/Cited.agda`, never assumed globally. The first is de Rham's theorem
for closed manifolds. Only the closed-manifold clause of P1 §3.1.2 rests on it (card 164); its
U(1) clause has not used it since Stage 25 (card 143), and P1 §3.2.1 is interpretive since Step 0
(not a target). It is a hypothesis because its synthetic form is Myers' open Conjecture 3.3.8:
"Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ) vanishes for all k."
The second is Myers' Assumption 1, the form classifiers Λᵏ with the resolution
0 → ♭U(1) → U(1) → Λ¹ → Λ² → ⋯ (card 109). It is a hypothesis because Myers defers its
construction to future work (Rem 3.1.2); docs/CohesivePlan.md §7 assesses deriving it. The data
Λᵏ, d (`FormData`) define BU(1)_conn and Ê; the axioms on them (`FormResolution`) enter cards
111, 112 and, through them, cards 116–120, 128, 130, 143, 151, 163 and 164. The ledger lists every
row that uses either (group (d)).
The Agda layer uses no choice, and Baer's theorem is not a parameter. P2 Main Theorem (iii) is
proved on finitely generated groups by explicit division in ℚ (card 172, `FGExtension.agda`), and
P1 Thm 3.3(i) for finitely generated π₀Becoming(X) by explicit division in J(X) (card 183). The
fully general cases (Baer) are not targets.
The shape of a closed manifold is its homotopy type (`ClosedManifoldShape`, card 167; Schreiber
§4.4, Shulman §8–9), with the spheres and, since Step 10a, SO(3) ≅ ℝP³ as instances (Bröcker–tom
Dieck I (6.18); the type `RP 3` of Buchholtz–Rijke). Cards 175 and 176 (the SU(2) and SO(3)
levels) depend on it and are not counted.

## The Agda–Lean seam

The two systems share no terms: no Lean object is imported into Agda or conversely, and
nothing is transported between them. The correspondence below is mathematical, made in the
cards, not a formal bridge.

- **The DEC complex on C_N (Lean) and ʃU(1) (Agda).** Lean works on the pass graph C_N with
  cochains C⁰ → C¹ (cards 16–35): connections are edge values, H¹(C_N; ℝ) ≅ ℝ ≅ ℋ¹, the large
  gauge group gives H¹(C_N; ℤ) ≅ ℤ, and U(1) is `AddCircle`. Agda works with the homotopy types
  these model: the realization of C_N is the circle with π₁ ≅ ℤ (card 91), U(1) is the
  coequalizer R/ℤ of a crisp line (card 107), ʃU(1) ≃ S¹ (card 106) and ʃBU(1) ≃ K(ℤ, 2)
  (card 108). Lean's integer winding of a lifted gauge transformation and Agda's class in
  π₀(S¹ → K(ℤ, 1)) are the same invariant read on the two models.
- **Cubical cochains and connections (Lean) and BU(1)_conn (Agda).** Lean's cubical sets,
  cochains and cup products of P2's HDAs (cards 69–71, 152, 171, 192) compute cohomology
  combinatorially; Agda's classifiers compute it as maps into Eilenberg–MacLane types
  (cards 82, 99) and its differential refinement as maps into BU(1)_conn (card 111). The
  identification of the two cohomologies (cubical cochains of an HDA versus maps from its
  realization into K(A, n)) is not formalized.
- **BV / L∞ (Lean) and the hexagon (Agda).** The BV complex, the SDRs, the perturbation lemma
  and the L∞ brackets (Lean cards 32–53, 132, 133, 136–141, 154, 170, 178–180, 184, 185, 190, 191, 193,
  198, 205, 208, 215) are Lean only; Agda has no linear-algebra layer.
  What both systems state is the class level the BV output lands in: Lean's `Hexagon` of abelian
  groups with exactness as hypotheses (cards 54–62) and Agda's modal fracture hexagon with its
  class groups (cards 110, 113, 115, 116). Card 168 ports the choice-free part of the Lean
  algebra to the Agda hexagon record, so it applies to card 116's U(1) instance.
- **Dynamics at U(1) (Lean) and pass-U1 (Agda).** Lean's `u1_dynamics` (card 215, PaperMap row
  r094, P2 Cor "The abelian sector") says that at U(1), where every ℓ_k with k ≥ 2 vanishes, δ = 0:
  the coefficientwise HPL returns the free SDR unchanged (i_δ = i, p_δ = p, K_δ = K, ∂_B^δ = ∂_B),
  and the pass chain and its limit are i(a). Agda's `pass-U1` (card 209, row r129, P3 Cor
  phi-vs-reg) is the class-level pass at U(1) on C_N: the Synthesis lift [f₀], the charge read off
  a lift of f₀, the cell, Φ(−n), and reg^intra returning the shape datum. Agda has no δ: its
  Synthesis lift carries no correction term. The two are matched through the PaperMap by P2 Rem
  DK-summary (at U(1) "the perturbation vanishes identically and the strong deformation retract …
  is unperturbed") and P2 Cor synthesis-iint (the Synthesis lift is i_δ). The Lean statement is
  why the Agda pass is the whole pass at U(1). This is a matching of statements, not a formal
  bridge: Agda's [f₀] is a class of maps into the form-classifier hexagon, Lean's i(a) is a vector
  in the BV complex on cochains of C_N, and identifying them needs the cochain–realization
  identification of the second bullet.
- **J(X).** Lean: J(C_N) ≅ ℝ/ℤ ≅ U(1) by the total holonomy (cards 61, 102). Agda: J(X) as the
  image of the left corner (card 114), and J(X) ≅ H¹(X; ♭R)/H¹(X; ℤ) at n = 1 for crisp X
  (cards 117, 118).

Pairs of cards stating the same paper statement in both systems (each a restricted form; the
cards say which):

| Paper statement | Lean card | Agda card | Difference |
|---|---|---|---|
| P1 Lem large-gauge-charge | 24 (X = C_N, lifted gauge transformations mod small ones ≅ ℤ) | 82 (X = S¹, π₀(S¹ → K(ℤ,1)) ≅ ℤ) | combinatorial versus homotopy form |
| P2 Cor 6.14 | 28 (ℋ¹ ⊗ 𝔲(1) mod large gauge ≅ U(1)) | 91 (π₁(C_N) ≅ ℤ) | different parts of the corollary |
| P1 §3.3, J(X) = H¹(X; ℝ)/H¹(X; ℤ) | 102 (X = C_N) | 118 (crisp X, n = 1) | one test object versus all crisp ones |
| P1 Thm "Analysis retracts Synthesis", Thm "The residual", Thm "Split idempotent" | 55, 56, 57 | 168 | Agda: choice-free part, Synthesis maps as data |
| P1 §2.1–2.4 (input, runs, classifier, tower maps, slices) | 10, 11, 12, 13, 14 | 158 | Lean: level by level; Agda: stated internally |
| P3 Rem 6.3, 1-categorical form | 2 (f has no inverse; End(x) not a group) | 142 (the one-object category of ℕ is univalent) | Lean gives the input, Agda the univalence |
| P1 Thm 3.3 (i), π₀Becoming finitely generated | 183 (explicit Synthesis map by division in J) | 197 (the same, choice-free; mere existence for the additive Synthesis maps) | Lean classical; Agda on its own `Hexagon` record, connected to card 168's by card 204 (`U1-gaugeFixed-exists` at U(1)) |
| P3 Thm 4.9 at U(1) | 30 (the winding of a lifted gauge transformation) | 196 (the winding as τ N − τ 0 for a given lift τ) | Agda takes the lift as an input |
| P2 Cor "The abelian sector" (δ = 0 at U(1)) with P3 Cor phi-vs-reg at U(1) | 215 (`u1_dynamics`: the HPL returns the free data, the chain is constant) | 209 (`pass-U1`: the class-level pass on C_N, with no correction term) | different paper statements, matched by P2 Rem DK-summary and Cor synthesis-iint; Lean has the dynamics, Agda the classes |

## What is not formalized

Some statements need theory that neither Mathlib nor the cubical library has, for example:
- cohesive ∞-toposes themselves (the shape modality is formalized only synthetically, from the
  axioms listed under Foundations, in Stage 13);
- U(1) as a Lie group, and smooth gauge groups;
- Lurie's theorem on factorization algebras and E₁-algebras;
- cubical Dold–Kan and the nerve theorem;
- the full Baker–Campbell–Hausdorff series (its truncations and the plaquette formula in a
  Banach algebra are proved, cards 75, 94);
- the ∞-topos readings of P3's identity-type theorems (the Beck–Chevalley 2-cell of the tower,
  the compactified causal diamond).

Eilenberg–MacLane spaces, the HoTT encode–decode proof and the second-order identity types are
not in Mathlib, but the cubical library has them. Stage 8 proves the corresponding statements in
Cubical Agda, with the smooth objects modelled by their homotopy types. The library lacks the
Eilenberg–MacLane recognition theorem, so Stage 10 proves it.

These are listed in [`docs/Roadmap.md`](docs/Roadmap.md) under "Out of reach", and per stage.
Where a statement is proved only with an extra hypothesis or in a restricted form, its card says
so under "Differences from the paper". The PaperMap counts these per paper.

**The higher category theory is formalized only internally.** Cubical Agda states the cohesive
layer inside type theory: ♭ and ʃ (Stages 13–16), the hexagon as homotopy pullback squares
(card 110), the class sequences derived from the fracture squares (cards 113–116), slices as
type families (card 121), the tower's intrinsic cell (cards 124, 159), with [η]_O at U(1) equal
to the value on the state of its class (card 201), and spectra levelwise as Ω-spectra
(cards 160–163). Not formalized:
- ∞-toposes as external objects (𝓔_dSt, its slices as ∞-categories, 𝒱, global sections as a
  functor to ∞Grpd; card 125 records reg^inter as a morphism over the product context);
- differential cohesion beyond the cited form classifiers;
- spectrification and stable ∞-categories (fibre = cofibre);
- Λ as a map of ∞-operads;
- mates and Beck–Chevalley cells in an (∞,2)-category (card 201 identifies [η]_O with the
  tower cell's class, not with a mate);
- Postnikov towers beyond the first stage of a pointed type (card 98; P3 Lem 3.1 and Thm 4.6
  use only that stage, for every k ≥ 1, cards 202, 203, 207);
- E₁-algebras and factorization algebras in the ∞-sense (the discrete model is Step 9).

The Lean works with the 1-categorical skeleton: ordinary monoidal categories and `Over`-slices.
It also works with classes (π₀), and takes the exact sequences of the fracture squares as
hypotheses. The ∞-level inputs rest on the published theory that the papers cite.

## The papers

The Spectral Realization series, by Barclay L. Shaw, as published on Zenodo. Only P1–P3 are
formalized here.

| | Title | DOI |
|---|---|---|
| P0 | Reality as Computation: A Conceptual White Paper on the Spectral Realization Program | [10.5281/zenodo.25066598](https://doi.org/10.5281/zenodo.25066598) |
| **P1** | **Spectral Realization: A Constructive Traversal of the Differential Cohomology Hexagon** | [10.5281/zenodo.25066823](https://doi.org/10.5281/zenodo.25066823) |
| **P2** | **Causal Factorization Algebras and the BV Pushforward: Deriving the L∞ Quasi-Isomorphism from Cohesive Topology** | [10.5281/zenodo.25066950](https://doi.org/10.5281/zenodo.25066950) |
| **P3** | **Directed Causality, Bidirectional Stability, and the Type Theory of Causal Topological Quantum Field Theories (CTQFTs)** | [10.5281/zenodo.25067027](https://doi.org/10.5281/zenodo.25067027) |
| P4 | Spectral Realization, Equivariant Principal ∞-Bundles, and the Dagger on 2-Cells | [10.5281/zenodo.25067103](https://doi.org/10.5281/zenodo.25067103) |
| P5 | Genesis of Quantum Field Theory: Spectral Realization of the Standard Model | [10.5281/zenodo.25067180](https://doi.org/10.5281/zenodo.25067180) |
| P6 | Cosmological Stabilization of Quantum Gravity: Spectral Realization of the Yang–Mills–Einstein System | [10.5281/zenodo.25067279](https://doi.org/10.5281/zenodo.25067279) |
| P7 | Life, Mind, and Conscious Experience: A Quantum Definition through Spectral Realization | [10.5281/zenodo.25067390](https://doi.org/10.5281/zenodo.25067390) |
| P8 | Culture and Sapience: Spectral Realization of Our Reality | [10.5281/zenodo.25067492](https://doi.org/10.5281/zenodo.25067492) |
| P9 | Spectral Realization: Mathematical Principles of Natural Philosophy | [10.5281/zenodo.25067612](https://doi.org/10.5281/zenodo.25067612) |

The titles of P0–P6 and P9 are as P1–P3 cite them; P7 and P8 are not cited by P1–P3. **How to cite.** The software, all versions: [10.5281/zenodo.25069352](https://doi.org/10.5281/zenodo.25069352)
(concept DOI). This release, v1.0: [10.5281/zenodo.25069353](https://doi.org/10.5281/zenodo.25069353).
[`CITATION.cff`](CITATION.cff) gives both.

## License

- **Code** (Lean, Agda, scripts): Apache License 2.0, see [LICENSE](LICENSE). Copyright (c) 2026 Barclay L. Shaw.
- **Documentation** (`docs/` and the blueprint): Creative Commons Attribution 4.0 International (CC BY 4.0), see [LICENSE-docs](LICENSE-docs).
- **Papers** (`papers/`): under the licences stated on their Zenodo records (DOIs above).

## Building

- Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml` / `lake-manifest.json`).
- `lake exe cache get` downloads prebuilt Mathlib. Then run `lake build`.
- Axiom check: `lake env lean scripts/Axioms.lean`.

## Stages

Stages 1–19, the phase (d) survey and the survey of phases E and F with its fidelity audit ([`docs/Audit.md`](docs/Audit.md), [`docs/SurveyEF.md`](docs/SurveyEF.md)) are complete; P1–P3 is closed. Stages 20–26, the steps of 3 December and the audit rounds after them are done (items below). Each stage is one pull request (Stage 13 has two: (a) and (b)).

1. **Stage 1 (with 1b):** Bord^dir_1, freeness, syntax, closed curves, dagger, the generative functor (P3 §5, P1 §2). Cards 00–12.
2. **Stage 2:** the tower and the lax evaluation (P1 §2.2–2.4, P4 Thm 8.1). Cards 13–15.
3. **Stage 3:** U(1) on the pass graph C_N (P1 §4, P2 §6.2–6.3, P3 Thm 4.9 at U(1)). Cards 16–31.
4. **Stage 4:** the free BV complex and its SDRs (P2 §6.1–6.6). Cards 32–43.
5. **Stage 5:** the HPL and the pass chain (P2 §2.3, §6.6–6.8, P1 Prop 2.6). Cards 44–53.
6. **Stage 6:** Spectral Realization on classes (P1 §3.3, P3 Lem roundtrip). Cards 54–62.
7. **Stage 7:** the causal factorization algebra and the HDA (P2 §3–§5). Cards 63–79.
8. **Stage 8:** the homotopy layer in Cubical Agda (P1 §4.1, Lem two-Z, Lem large-gauge-charge;
   P3 Lem 3.1, Prop 2.6, Thm 3.5, Thm 4.1, Thm 4.6). Cards 80–88, in `agda/`.
9. **Stage 9:** closing pass — Lem 3.1 at k = 0, the r-fold product of pass graphs, π₁(C_N) ≅ ℤ,
   the charge group at k = 1, E := π_k(G), and the BCH remainder in a Banach algebra. Cards 89–94.
10. **Stage 10:** Eilenberg–MacLane recognition in Cubical Agda, with the halting form, the
    Postnikov map and the U(1) corollaries; the charge group for every k. Cards 95–100.
11. **Stage 11:** End(x^{⊗n}) ≅ ℕ ≀ Sₙ (Lean), J(C_N) ≅ U(1) on its cohomology side (Lean), and
    H¹(S²; G) = 0, J(S²) = 0 (Agda). Cards 101–103.
12. **Stage 12:** the plan for a synthetic cohesive layer ([`docs/CohesivePlan.md`](docs/CohesivePlan.md)).
13. **Stage 13:** the synthetic cohesive layer (see Foundations): ♭ and the axioms; [Sh] Thm 9.2,
    the coequalizer R/ℤ is the quotient group U(1); ʃU(1) ≃ S¹; ʃBU(1) ≃∙ K(ℤ,2) for the same
    U(1); de Rham's theorem as a cited hypothesis. Cards 104–108, in `agda/`. Part (b) re-bases
    cards 80–82, 85, 86, 91, 99 and 103 on ʃU(1) and ʃBU(1). Card 80 now goes through the cover
    R → U(1) itself and is proved as stated, from the axioms.
14. **Stage 14:** Myers' modal fracture hexagon (Thm 2.4.2) for crisp higher groups. Also Myers'
    form classifiers as a cited hypothesis; BU(1)_conn → BU(1) a ʃ-equivalence; at U(1), no
    section of q; the class sequences and J(X) on pointed sets. Cards 109–114, in `agda/`.
15. **Stage 15:** the delooped hexagon. The hexagon continues one delooping at a time ([My]
    Thm 2.4.2, last sentence), and the class sequences are exact sequences of groups. At U(1), the
    tower Y k = fib(K(U(1),k) → K(Λ¹,k)) deloops BU(1)_conn, and card 113's class sequences are
    exact sequences of abelian groups with Be = Being(X). This gives an Agda instance of Stage 6's
    `Hexagon` for every test type X, a cross-system correspondence with Lean cards 54–60. Also
    the first step toward J(X) = H¹(X; ℝ)/H¹(X; ℤ), with the remaining steps listed. Cards
    115–117, in `agda/`.
16. **Stage 16:** J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) at n = 1 for every X; Stage 6's remaining hypotheses
    at U(1): J divisible (with R a ℚ-algebra) and A_eq; two new axioms, ♭𝔻 ≃ 1 and "R is a
    ℚ-algebra". Then phase (d), the tower stated internally: slices as contexts, Λ and the inputs
    out of 𝔻, promotion and base-change cells, the intrinsic cell and E at U(1), halting on ʃ,
    the inter-node regulator (flagged as a possible paper change), P3 Cor 4.8 and Constructive
    Sufficiency. Cards 118–126, in `agda/`. The review added a fidelity audit (content,
    specification, restatement): cards 121, 122, 123, 125 and 126 are specifications only, and
    their paper statements are listed as "specified", not counted. It also proved E ≅ ℤ at U(1)
    (card 124) and linked cards 116 and 118 through one BU(1)_conn.
17. **Stage 17:** the remaining-work list. New content cards 127–133:
    - the computed return path;
    - the 1-truncated coefficient object at n = 1;
    - Φ against the regulator;
    - J(X) as groups with Be(X)'s structure;
    - the witness resolution, P3 Cor 4.8 and Constructive Sufficiency at U(1);
    - the exact valuation of each pass;
    - the cubic vertex ℓ₃ on C_N from the lattice gauge generator.
18. **Stage 18:** the blueprint site (phase F) with name checks for Lean and Agda, added to the
    checks. The 1-categorical Lurie form for the discrete CFA was judged a restatement of cards
    65–68 and skipped. The PaperMap now lists every P1–P3 statement with no formal form, with its
    missing theory.

    Audit correction: card 42's master equation is vacuous in the even model.
19. **Stage 19:** the last P1–P3 stage. New content cards 134–136:
    - P1 Prop "Stability is a property of the seeding mechanism" at U(1): the intrinsic cell's
      class is constant across passes, and the relational part varies (card 134);
    - P1 Lem "Failure modes of the compactness condition" (iii): ʃRᵐ ≃ 1, no class, no charge
      (card 135);
    - P2's gauge generator from the full Bernoulli series, agreeing with card 133 through ℓ₃
      (card 136). The L∞ relations need Grassmann-odd ghosts (deferred).

20. **Stage 20:** survey of Grassmann-odd ghosts and of upstreaming (no code).
21. **Stage 21:** Grassmann-odd ghosts. New content cards 137–141:
    - super functions with odd ghosts and antifields, and the BV antibracket;
    - P2 Prop "Q_BV is Hamiltonian" in the odd model, with {S,S} = 0 ⇔ Q_BV² = 0, replacing card
      42's restatement;
    - the closure of the lattice gauge algebra for gl_n with based ghosts, and the derivative of exp
      at all orders;
    - the master equation and the L∞ relations of the lattice master action, order by order in ϰ,
      and the homotopy Jacobi identity on P2's inputs.

    Paper finding (card 141), resolved in the text of 2 December: P2 §6.6.1 now uses ghosts based
    at v₀ (Ω⁰_{v₀} ⊗ 𝔤, c(v₀) = 0) and notes that for non-abelian 𝔤 the bracket does not preserve
    Ω⁰_red.
22. **Stage 22:** survey of P3 §6 in Rzk (no code). Rzk stays deferred.
23. **Stage 23:** P3 Rem 6.3 in Cubical Agda (card 142). The causal syntax is complete: B(ℕ,+,0)
    is univalent, B(ℤ/2) is not. Paper finding on card 127 (P3 Rem 6.1).
24. **Stage 24:** survey of Deferred items (1)+(4) and (8) (no code).
25. **Stage 25:** P1 §3.1.2's U(1) clause without the de Rham hypothesis (Agda card 143). P1 §5
    on a local patch (Lean, `SRFormal/Atiyah/`): the local Atiyah algebroid and its CE differential
    with odd ghosts, d̂ = d + s, the ghost as Maurer–Cartan form, and the Russian formula with the
    BRST laws s b = dϖ, s ϖ = 0 computed from d̂ (cards 144–146, counted). Thm 5.1's patching
    computation f_i − f_j = i_v d ln g_ij (card 147, cited-dependent on Atiyah 1957, not counted).
26. **Stage 26:** survey (no library code): the exact remaining list, the HCT inventory and the
    build order (`docs/SurveyStage26.md`). Cited theorems reclassified; P3 Prop 5.3(iii)'s
    Cobordism-Hypothesis sentence proved (card 148).
27. **Step 0:** the 61 remarks of P1–P3 audited (`docs/RemarkAudit.md`); 8 definitions and 13
    remark claims recorded as pending rows; interpretive and metatheoretic sentences marked as
    not targets.
28. **Step 1:** cleanup without a new layer: cards 149–154 and updates to cards 139, 143 (P1–P3
    remark claims, two definitions, the ghost-number grading, the U(1) corner as K(♭ℝ,2)).
29. **Step 2:** the tower internally (L-T): cards 155–159 (P1 Def mech-obs-gen; the intrinsic
    cell is invertible exactly when the covering is an equivalence; Prop mu-eta with a
    non-invertible relational cell; the tower of §2 with slices as families; P3 Def forward-arrow).
30. **Step 3:** spectra (L-S): cards 160–164 (Ω-spectra and Hℤ; ♭ and ʃ on spectra; P1 Def
    being-becoming; ΠÊ ≃ Σ²Hℤ as spectra at U(1); the closed-manifold clause conditional on de Rham).
31. **Step 4:** general G (L-G): cards 165–168 (universal covers through the shape; the intrinsic
    cell is invertible exactly when π₁(ʃG) = 0, for every crisp G; the cited shape of closed
    manifolds; Stage 6's class-level theorems in Agda).
32. **Step 5:** Lie algebroids (L-L): card 169 (Atiyah's local description proved on the chart
    model; P1 Thm 5.1 counted in restricted form).
33. **Step 6 (partly):** card 170 (P2 Def SDR on Mathlib's homological complexes); the rest of the
    Lean algebra is recorded as remaining in the Roadmap.
34. **Step 7:** card 171 (cubical sets with connections; P2's cubical completion HDA^Γ as a left
    adjoint; P2 Thm Cubical Dold–Kan stated, cited).
35. **Step 8:** card 172 (P2 Main Theorem (iii) at U(1): stated in Step 8; the null-homotopy on
    finitely generated groups proved by explicit division in ℚ since the decisions of 3 December;
    the general case, which needs Baer's theorem, is not a target) and card 174 (the null criterion
    it uses).
36. **Step 9 (partly):** card 173 (P2 Defs preFA and lcFA on the causal interval site; the discrete
    model is a locally constant prefactorization algebra).
37. **Step 10a (a):** cards 175 (SU(2) as unit quaternions; silent; τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4) and P3
    Thm 4.6 at SU(2), cited-dependent), 176 (SO(3) = SU(2)/±1; ℝP³ not simply connected; SO(3) not
    silent, cited-dependent) and 177 (H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) with id the obstruction, for
    every crisp G with connected shape; no hypothesis).
38. **Step 10a (b):** cards 178 (P2's δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) from multilinear brackets of
    every arity; Thm pass-filtration and "built from ℓ₂ alone" for it), 179 (the symmetrization
    step of the lift to Ŝ(A[1]): conjugation by retractions and averaging over a finite group) and
    180 (the BV Laplacian on the odd model: Δ² = 0, the BV relation, Berezin integration, ∫ΔF = 0;
    supporting).
39. **Step 10a (c):** cards 181 (P2 Def FA on the causal interval site in k-modules: the Čech
    complex and the local-to-global axiom; it holds for every finite causal cover) and 182 (every
    locally constant prefactorization algebra is a factorization algebra, so the discrete model
    is: Prop CFA-ltg in degree 0; P2 Rem concat-is-product returned to pending until Step 10 by
    the decisions of 3 December).
40. **Decisions of 3 December (the 2 December paper pass):** card 183 (P1 Thm 3.3(i) for finitely
    generated π₀Becoming(X): additive Synthesis maps by explicit division in J(X); the
    non-additive Synthesis map made explicit, an additive lift on the generators corrected in
    curvature by a Hodge section of d) and card 172 reproved without choice
    (`FGExtension.agda`: the finitely generated case of Baer's theorem by explicit division in ℚ).
    `QInjective` removed.
41. **Step 1 of 3 December (quote sync to the text of 2 December):** cards 184 (P2 Prop 6.31(v):
    the limit of the pass chain solves Maurer–Cartan exactly when a solves the transferred
    equation, both directions), 185 (the perturbed retract without K̂² = 0: a counterexample to
    P2's K̂² sentence for p_δ i_δ = id), 186 (P3 Φ(n) = f₁ⁿ; Thm 4.6 at k = 0; k ≥ 1 forces the
    group abelian) and 187 (P1 Lem dcart, cited). Cards 41, 57, 125 extended; card 127's finding
    resolved.
42. **Step 2 of 3 December (E beyond U(1); π₁(SO(3)) ≅ ℤ/2):** cards 188 (for a comparison
    with ʃBG̃ 2-connected and ʃBG 1-connected, E = π₁(fiber of Πq) ≅ π₂ΠBG, and at a discrete
    K(A,2), π₀hofib ≅ H²(ΠBG; A) ≅ Hom(π₂ΠBG, A) with the class ↦ id; U(1) instance) and 189
    (π₁(ℝP³) ≅ ℤ/2; with the cited shape, π₁(ʃSO(3)) ≅ ℤ/2 and E ≅ ℤ/2 at SO(3)).
43. **Step 6 of 3 December (Ŝ(A[1]) and coderivations):** cards 190 (the Koszul-signed S_m
    action on A^{⊗m}, the SDR on A^{⊗m}, Sym^m and Π_m Sym^m, and the filtered HPL on Ŝ(A[1]))
    and 191 (∂_m a coderivation and K_m a coalgebra homotopy of the tensor coalgebra;
    K∂K = K − K²∂; P2's symmetrized K̂ is not a one-sided coalgebra homotopy on Sym²).
44. **Step 7 of 3 December (cubical identities against a printed source):** card 192 (every
    relation of Grandis–Mauri (5), (16) for the concrete faces, degeneracies and connections; P2's
    precubical identity as (5) dualized; presheaves on `BoxP` as `Precubical`s; one printed case
    of (16) is a misprint in the source, refuted and corrected).
45. **Item 3 after Step 7 of 3 December (Step 6's open question):** card 193 (the coproduct on
    Sym: deconcatenation maps Sym^{p+q} into Sym^p ⊗ Sym^q; P2's K̂ fails the symmetrized
    coalgebra-homotopy condition on Sym³, 1/3 against 1/2). By exact computation, not formalized,
    i_δ and p_δ are nonetheless coalgebra maps in the examples tried
    (`scripts/experiments/hpl_coalgebra.py`).
46. **Item 1 after the review of #55–#58 (P2's L∞-morphism claim):** a paper proof (formalized
    in item 50 below) in [`docs/HPLCoalgebra.md`](docs/HPLCoalgebra.md): under P2's Def SDR, K̂ = D_K/N
    (N counts the factors in ker p), so i_δ and p_δ are coalgebra maps and ∂_B^δ a coderivation
    in every arity; the source that covers P2's construction exactly is Berglund (AGT 2014)
    Thm 1.5 with his symmetrized tensor-trick homotopy, which is P2's K̂.
47. **Item 4 after the review of #55–#58 (P3 Defs 2.1, 2.3):** Agda cards 194 (the identity type
    as {a} ×^h_A {b} and as the fiber of the path object A^I → A × A) and 195 (the charge of a
    level, π₀ of the sections of Ad P; [X, G] for trivial Ad P; ℤ at U(1) on S¹). Both specified,
    not counted.
48. **Item 3 after the review of #55–#58 (the ledger's (d) rows):** P2 Main Theorem (iii) at
    U(1) and P3 Cor phi-vs-reg do not need Myers' form classifiers (reg^intra restated in
    `agda/SRFormal/Cohesion/RegIntraU1.agda`); with the intrinsic cell and Rem
    classifying-objects-status (whose cited instances are listed under the cited rows) they move
    to group (c). Five rows stay (d), with the hypothesis essential (`docs/Audit.md`).
49. **Item 2 after the review of #55–#58 (constructivity on the Agda side):** Agda cards 196 (the
    winding w(θ) by unique choice from a mere lift, P3 Thm 4.9 at U(1)) and 197 (P1 Thm 3.3 (i)
    for finitely generated π₀Becoming: additive and explicit Synthesis maps, no choice; torsion
    example ℤ/2). The two claims that were certified only in Lean are now certified in Agda. The
    ledger has a column *constructive (Agda)* for the six rows whose statement claims
    constructivity.
50. **Item 2 after the review of #59–#63 (P2's K̂ and the L∞-morphism claim in Lean):** card 198
    (`HPL/NumberOp.lean`, `HPL/CoalgTransfer.lean`). P2's K̂ as written is D_K/N on Sym^m, with
    K̂² = 0 and K̂∂K̂ = K̂, in every arity (so the replacement K̂ ↦ K̂∂K̂ is never needed); i_δ and
    p_δ are coalgebra maps and ∂_B^δ a coderivation, every arity, for an abstract coalgebra with
    a number operator whose hypotheses are proved componentwise for P2's data. Not formalized
    at the time: the assembly into one coalgebra on Π_m Sym^m, and δ from the ℓ_k. Since card 208
    (`HPL/Coefficientwise.lean`), δ is built from a family ℓ_k coefficientwise in ϰ (`deltaK`,
    and `deltaL` as the coderivation of the ℓ_k for deconcatenation), with card 198's
    nilpotence and coderivation hypotheses discharged on the ϰ-truncated object. The assembly
    into one coalgebra on Π_m Sym^m (a completed tensor product) and Sym with the unshuffle
    coproduct remain open (card 208, Differences 2 and 4).
51. **Item 3 after the review of #59–#63 (♭Λ¹ = ∗ is necessary):** Agda card 199. For the
    four (d) rows that use `Infinitesimal`, given d₀ ∘ ε = 0, the conclusion of the step that uses
    it implies ♭Λ¹ = ∗. These are necessity theorems, not a refutation independent of
    `LongExact`: the form data Λᵏ = ℝ, d₀ = d = 0, which show the conclusion is not automatic,
    violate `LongExact` (restated in the audit of 82a1779). The rows stay (d).

The files of each stage:

### Stage 1: the directed bordism category Bord^dir_1 (P3 §5)

| File | Content |
|---|---|
| `SRFormal/Bord/Basic.lean`, `Monoidal.lean` | Definition 5.1 (skeletal), symmetric monoidal structure |
| `SRFormal/Bord/Theorems.lean` | Theorems 1, 2, 3, 5 |
| `SRFormal/Free/*.lean` | Theorem 4 (freeness): existence, uniqueness, and the equivalence `StrongSymFun C ≌ EndoPair C` |
| `SRFormal/Bord/Wreath.lean` | Stage 11: End(x^{⊗n}) ≅ ℕ ≀ Sₙ, the decomposition through freeness (card 101) |

### Stage 1b, part A: syntax, closed curves, dagger

| File | Content |
|---|---|
| `SRFormal/Bord/Syntax.lean` | The syntax category 𝒟 and the monoidal equivalence 𝒟 ≃ End(x) (P3 Prop 5.3(i)) |
| `SRFormal/Bord/ClosedCurves.lean` | No closed causal curves (P3 Cor 5.5(ii)) |
| `SRFormal/Bord/Dagger.lean` | The dagger exists, and every dagger fixes f (the combinatorial content of P3 Cor 5.5(iv)) |

### Stage 1b, part B: the generative functor and its input

| File | Content |
|---|---|
| `SRFormal/Free/TensorPow.lean` | Tensor powers `X^{⊗n}` and their comparison maps in any monoidal category |
| `SRFormal/Generative/Lambda.lean` | B1: Λ : 𝒟 ⥤ V, strong monoidal, unique given Λ(1) ≅ D |
| `SRFormal/Generative/Step.lean` | B2: step specifications and their Yoneda reading |
| `SRFormal/Generative/Runs.lean` | B3: runs, indices (composition ↦ concatenation), lengths (composition ↦ ⊗ in 𝒟) |
| `SRFormal/Generative/Classifier.lean` | B4: classifier of a word, laxator is an iso, active classifier, compatible steps, validity |

### Stage 2: the tower and the lax evaluation

| File | Content |
|---|---|
| `SRFormal/Tower/TowerMaps.lean` | C1: tower maps `active l ⟶ active k`, the strict functor `ℕᵒᵖ ⥤ V`, and the tower map as product projection |
| `SRFormal/Tower/Slices.lean` | C2: slices `Over (active k)`, composition ⊣ pullback, composition isos and their coherence (composition side), iterated slice |
| `SRFormal/Tower/LaxEvaluation.lean` | C3: external product, associativity/unit isos, the monoidal total category (pentagon, triangle), not essentially surjective in `Type` |

### Stage 3: U(1) on the pass graph C_N (P1 §4, P2 §6.2–6.3)

| File | Content |
|---|---|
| `SRFormal/U1/PassGraph.lean` | Incidence matrix d, Δ₀ = dᵀd = 2I − Adj, Δ₁ = d dᵀ |
| `SRFormal/U1/Hodge.lean` | ker d, ker dᵀ, b₀ = b₁ = 1, Hodge decomposition, harmonic projection |
| `SRFormal/U1/Spectrum.lean` | Fourier modes ψ_k, eigenvalues 4 sin²(πk/N), orthonormality, full spectrum, continuum limit |
| `SRFormal/U1/Action.lean` | DEC action, vanishing cross term, S[A⁽ⁿ⁾] = 2π²n²/N |
| `SRFormal/U1/Gauge.lean` | Background field, holonomy, lifted gauge group and winding, P2 Props 6.10–6.12, Thm 6.13, Cor 6.14, pairing (i) |
| `SRFormal/U1/Constructive.lean` | Computable winding with `#eval` examples (P3 Thm 4.9 at U(1)) |
| `SRFormal/U1/Circle.lean` | π₁(U(1)) ≅ ℤ by the winding number (Mathlib), in encode–decode form |
| `SRFormal/U1/FlatHolonomy.lean` | Stage 11: H¹(C_N; ℝ) ≅ ℝ, H¹(C_N; ℤ) ≅ ℤ, J(C_N) ≅ ℝ/ℤ ≅ U(1), H¹(ℝ) ≅ ℋ¹, H² = 0 (card 102) |

### Stage 4: the free BV complex and its SDRs (P2 §6.1–6.6)

| File | Content |
|---|---|
| `SRFormal/SDR/Basic.lean` | The SDR structure (SDR1–SDR3) and gradings |
| `SRFormal/SDR/Green.lean` | Green's operators for any T : X → Y and their commutation with T |
| `SRFormal/SDR/TwoTerm.lean` | Two-term retracts: the un-doubled and doubled SDRs, gradings, cohomology, Q^GF, the Hamiltonian, linearity |
| `SRFormal/SDR/Graph.lean` | Finite directed graphs: d, d*, Δ, ℋ, Ω⁰_red, G₀, G₁, curvature, the Hodge retract, C_N |
| `SRFormal/SDR/Forward.lean` | The forward propagator on C_N: SDRs, causality, the background field |

### Stage 5: the HPL and the pass chain (P2 §2.3, §6.6–6.8, P1 Prop 2.6)

| File | Content |
|---|---|
| `SRFormal/HPL/Lemma.lean` | The HPL with (id + δK)⁻¹; the nilpotent series form |
| `SRFormal/HPL/Filtration.lean` | V⟦κ⟧ as sequences, F^m, κ, the filtered HPL and its series |
| `SRFormal/HPL/PassChain.lean` | T_a, O_n, increments, convergence (i)–(v), the pass action, the linear chain |
| `SRFormal/HPL/Ell2.lean` | The leading coefficient of each pass from ℓ₂ alone |
| `SRFormal/HPL/AllOrders.lean` | δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) for brackets of every arity; the pass filtration for it (Step 10a) |
| `SRFormal/HPL/Automaton.lean` | The automaton Bord^dir_1 ⥤ Type with Z(f) = T_a |
| `SRFormal/HPL/Causality.lean` | Pass n finishes edge n; the forward propagator |
| `SRFormal/HPL/Dictionary.lean` | ι_int, π_int, the pushforward, the iteration content of SR = HPL |
| `SRFormal/HPL/Tensor.lean` | K ↦ K∂K; tensor products and tensor powers of signed SDRs |
| `SRFormal/HPL/SymLift.lean` | The symmetrization step: conjugating an SDR by retractions; averaging over a finite group (Step 10a) |
| `SRFormal/HPL/MaurerCartan.lean` | The limit of the pass chain and the Maurer–Cartan equation, both directions (Step 1 of 3 December) |
| `SRFormal/HPL/NoKK.lean` | The perturbed retract without K² = 0: p_δ i_δ = 1 + p𝒜K²𝒜i and a counterexample (Step 1 of 3 December) |
| `SRFormal/HPL/HEData.lean` | The perturbation lemma without (SDR1), side conditions or K² = 0: chain maps, (∂_B^δ)² = 0, (SDR2) (wording check after Step 7 of 3 December) |
| `SRFormal/HPL/TensorPow.lean` | The m-fold tensor power: ∂_m, K_m, the SDR on A^{⊗m} by telescoping (Step 6 of 3 December) |
| `SRFormal/HPL/Koszul.lean` | Koszul signs and the sign-twisted S_m action on A^{⊗m}; equivariance of ∂_m and f^{⊗m} (Step 6 of 3 December) |
| `SRFormal/HPL/SymHat.lean` | The SDR on Sym^m and on Ŝ(A[1]) = Π_m Sym^m; the filtered HPL on it (Step 6 of 3 December) |
| `SRFormal/HPL/CoalgHomotopy.lean` | Coderivations and coalgebra homotopies on the tensor coalgebra; K∂K; P2's K̂ on Sym² (Step 6 of 3 December) |
| `SRFormal/HPL/SymCoproduct.lean` | Block permutations and deconcatenation; the coproduct on Sym; P2's K̂ fails the symmetrized coalgebra-homotopy condition on Sym³ (item 3 after Step 7 of 3 December) |
| `SRFormal/HPL/NumberOp.lean` | The number operator N on A^{⊗m}; P2's K̂ = D_K/N on Sym^m, K̂² = 0, K̂∂K̂ = K̂, every arity (card 198) |
| `SRFormal/HPL/CoalgTransfer.lean` | Props A–C: i_δ, p_δ coalgebra maps and ∂_B^δ a coderivation for a coalgebra with a number operator; its hypotheses componentwise for P2's data (card 198) |

### Stage 6: Spectral Realization on classes (P1 §3.3, P3 Lem roundtrip)

| File | Content |
|---|---|
| `SRFormal/Classes/Basic.lean` | The class-level hexagon, Synthesis maps, Thms unit, counit, coreflection, the total space, Def_h, the section torsor |
| `SRFormal/Classes/U1.lean` | The U(1) instance at X = C_N |
| `SRFormal/Classes/Roundtrip.lean` | The roundtrip on classes |
| `SRFormal/Classes/Explicit.lean` | P1 Thm 3.3(i), finitely generated case: the splitting on cyclic generators by division in J, additive Synthesis maps, the explicit curvature-corrected Synthesis map, the torsion example (card 183) |

### Stage 7: the causal factorization algebra and the HDA (P2 §3–§5)

| File | Content |
|---|---|
| `SRFormal/CFA/Domain.lean` | The causal domain, no spacelike separation, causal covers, finite causal covers |
| `SRFormal/CFA/Algebra.lean` | F(I) = k[G], ι, ν; unit, associativity, local constancy, commutativity, the E₁ content |
| `SRFormal/CFA/Factorization.lean` | P2 Def FA: the Čech complex on the causal interval site, the local-to-global axiom, finite covers (Step 10a) |
| `SRFormal/CFA/LocalToGlobal.lean` | Locally constant prefactorization algebras are factorization algebras; the discrete model (Step 10a) |
| `SRFormal/HDA/Precubical.lean` | Precubical sets, pass graphs, C_N, the tensor product, cubical chains, ∂² = 0 |
| `SRFormal/HDA/Brackets.lean` | Cochains in degrees 0–2, the Serre-diagonal cup, ℓ₁, ℓ₂, Thm "The brackets" (i)–(iii) |
| `SRFormal/HDA/BCH.lean` | Truncated exp/log, the plaquette formula, flatness, curvature, interaction vertices, abelian sector |
| `SRFormal/HDA/CubicalIdentities.lean` | Grandis–Mauri's cocubical relations (5), (16) for the concrete maps; P2's precubical identity; presheaves on `BoxP` as `Precubical` (Step 7 of 3 December) |

### Files added after Stage 7 (Lean)

| File | Content (card) |
|---|---|
| `SRFormal/Bord/CobordismHypothesis.lean` | P3 Prop 5.3(iii): the Cobordism Hypothesis does not determine Z_CTQFT (148) |
| `SRFormal/Classes/Adjunction.lean` | P1 Rem "The scope of the adjunction": no counit 𝕊_h𝔸 ⇒ id when ker 𝔸 ≠ 0 (153) |
| `SRFormal/CFA/Prefactorization.lean` | P2 Defs "Prefactorization Algebra" and "Locally Constant Factorization Algebra" (173) |
| `SRFormal/SDR/ComplexB.lean` | P2 Def "The IR Complex B" (154) |
| `SRFormal/SDR/Homological.lean` | P2 Def "Strong Deformation Retract" on Mathlib's homological complexes (170) |
| `SRFormal/HPL/Valuation.lean` | Causal time is the valuation: the exact order of each increment (132) |
| `SRFormal/HPL/Coefficientwise.lean` | P2 §6.6.1: the HPL coefficientwise in ϰ; δ from the ℓ_k (`deltaK`, `deltaL`); card 198's hypotheses discharged (208) |
| `SRFormal/HPL/Dynamics.lean` | Dynamics at U(1): δ = 0, the HPL returns the free data, the chain is constant (215) |
| `SRFormal/HDA/Product.lean` | The n-cubes of 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r, for every r (90) |
| `SRFormal/HDA/BCHBanach.lean` | Plaquette holonomy with an O(t³) remainder in a Banach algebra (94) |
| `SRFormal/HDA/GaugeVertex.lean` | The interaction vertices on C_N through ℓ₃, from the lattice gauge generator (133) |
| `SRFormal/HDA/BernoulliVertex.lean` | The lattice gauge generator at all orders: Bernoulli coefficients (136) |
| `SRFormal/HDA/AbelianVertices.lean` | The abelian sector at all orders: ℓ_k = 0 for every k ≥ 2 (205) |
| `SRFormal/HDA/DexpDerivation.lean` | The dexp derivative lemma for the lattice gauge algebra (140) |
| `SRFormal/HDA/HomotopyJacobi.lean` | The homotopy Jacobi identity on P2's inputs (141) |
| `SRFormal/HDA/Remarks.lean` | P2 §4 remarks on the HDA: ∂_□ of a square, and C²(HDA) (152) |
| `SRFormal/HDA/Connections.lean` | Cubical sets with connections, the cubical completion HDA^Γ, cubical Dold–Kan stated (171) |
| `SRFormal/Super/Grassmann.lean`, `Super/Functions.lean` | Super functions: Grassmann-odd coordinates and superderivations (137) |
| `SRFormal/Super/Antibracket.lean` | The BV antibracket and Q_S² = ½ Q_{(S,S)} (138) |
| `SRFormal/Super/BVLaplacian.lean` | The BV Laplacian and Berezin integration on the odd model (180) |
| `SRFormal/BV/AbelianMaster.lean`, `BV/GhostNumber.lean` | P2 Prop "Q_BV is Hamiltonian" with odd ghosts; the ghost number (139) |
| `SRFormal/BV/LatticeMaster.lean`, `BV/LatticeClosure.lean` | The lattice gauge algebra closes with odd ghosts (140) |
| `SRFormal/BV/MasterLinear.lean`, `BV/LatticeLinfty.lean` | The master action of lattice gauge theory and the L∞ relations on C_N (141) |
| `SRFormal/Atiyah/Local.lean`, `Atiyah/BRST.lean` | P1 Cors BRST, ghost, Russian formula on a local patch (144–146) |
| `SRFormal/Atiyah/Patching.lean` | P1 Thm 5.1, its proof's computation f_i − f_j = i_v d ln g_ij (147) |
| `SRFormal/Atiyah/Invariant.lean` | P1 Thm 5.1 on the chart model: Atiyah's description proved (169) |

The Agda files are listed with their cards in [`agda/README.md`](agda/README.md).
