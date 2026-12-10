# Paper map: P1–P3 to Lean and Cubical Agda

This file maps each paper statement that the repository covers to its formalization, in Lean 4
with Mathlib or in Cubical Agda. It contains no new mathematics: every row is taken from a
statement card in [`cards/`](../cards) (Lean) or [`agda/cards/`](../agda/cards) (Agda), and every
card a row cites is signed, except cards 121, 122, 123 and 126: the Stage 16 audit classed these
as specifications (classes (b) and (c)) and left them unticked on purpose, and the rows that cite
them are specified rows, or (r112, r113) cite card 126 for the structural form only. The card is the authoritative account of what the formal statement says. The
"difference" column is a one-line summary of the card's "Differences from the paper" section.

Paper numbering follows the series as the cards cite it. P1, P2 and P3 are in this repository
under [`papers/`](../papers): P1 [`SpectralRealization-corrected.tex`](../papers/SpectralRealization-corrected.tex),
P2 [`CausalFactorizationAlgebras.tex`](../papers/CausalFactorizationAlgebras.tex), P3
[`CausalTopologicalQuantumFieldTheory.tex`](../papers/CausalTopologicalQuantumFieldTheory.tex).
P1, P2 and P3 locations and quotes refer to the published versions on Zenodo (P1 doi:10.5281/zenodo.25066823, P2 doi:10.5281/zenodo.25066950, P3 doi:10.5281/zenodo.25067027), installed under `papers/` in the final re-sync before release. They are the texts of 9 December 2026 (Digest §28) with item 90 (P1, the end of Rem "Relation to the classical Atiyah sequence", citing Borsten et al. 2026), new abstracts, P1 §2.2's embedding argument cited to SGA 4 and HTT in place of the Stacks Project, and the published DOIs in the bibliographies; no numbered location moves, P4 locations to that of 21 November 2026. Quotes marked "2 Dec" are from the previous text and are kept where the 9 December text is unchanged.

All Lean names are in the namespace `SRFormal`. Every listed Lean result builds with no `sorry`
and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(`lake env lean scripts/Axioms.lean`). Every Agda result (the cards in [`agda/cards/`](../agda/cards)) is checked with
`--cubical --safe --guardedness`, which forbids postulates and unsafe pragmas (`agda/build.sh`).
The files under `agda/SRFormal/Cohesion/` also use `--cohesion` and take the axioms of the
synthetic cohesive layer as module parameters (README, Foundations).

## Summary

| Paper | Statements formalized (rows below) | proved as stated | with an extra hypothesis or in a restricted form | out of reach | specified, not counted |
|---|---|---|---|---|---|
| P1 — Spectral Realization | 39 (22 Lean, 17 Agda) | 7 | 32 | 1 | 20 |
| P2 — Causal Factorization Algebras | 43 (41 Lean, 2 Agda) | 25 | 18 | 1 | 12 |
| P3 — Causal Topological Quantum Field Theory | 19 (8 Lean, 11 Agda) | 5 | 14 | 0 | 11 |

`scripts/blueprint.py --check` recomputes this table from the Class column of the rows below and fails if they disagree. Since Step 0 there are also **pending** rows (5 after the decisions of 3 December: definitions not yet stated and author's claims in remarks; section "Pending") and 3 rows that are **not targets** (interpretive, metatheoretic, or needing choice). The total is 101 statements formalized across P1–P3 (after item 5 of the audit of 98034d8): 71 in Lean, where 922 results are checked in
`scripts/Axioms.lean`, and 30 in Cubical Agda, checked with `--cubical --safe --guardedness` by
`agda/build.sh` (Agda cards 80–89, 91–93, 95–100, 103–131, 134, 135, 142, 143, 149–151, 155–168, 172, 174–177, 186, 188, 189, 194–197, 199–204, 206, 207, 209–214; cards 104–126, 128–130, 134, 135, 143, 150, 151, 161–164, 166, 167, 172, 175–177, 188, 189, 199, 200 add `--cohesion` except the generic
cards 121, 123 and 126 and the generic files of cards 188 (`ExtractEGeneral.agda`) and 189 (`RP3Pi1.agda`); card 109 is a cited hypothesis; card 187 is a cited fact since the re-sync of 9 December. Of cards 201–214, 201–204, 206, 209–212 and 214 have files with `--cohesion`; 207 and 213, and the files `EMMapsAll`, `ExtractEAll`, `ChargeGeneral`, `HexagonBridge`, `TwoZDirect`, `CyclicClause` and `Cohesion/PromotionPassive` of the others, are plain cubical). Five further rows are second rows of a counted statement (class (a′), counted once). Three further rows are from P4 Thm 8.1 and are not counted above. Forty-three statements are **specified, not formalized**: their cards define the paper's object, or restate a counted result or Mathlib, but prove nothing new. The column **Class** of every table gives each row's class: (a) content, as stated or restricted; (a′) a second row of a counted statement; (b) specification; (c) restatement. Only (a) rows are counted. See "Specified, not formalized" below, and [`docs/Audit.md`](Audit.md) for the per-card audit.

**How the rows are counted** (the rule since item 2 of the audit of 82a1779).
- **One row per paper statement.** A paper statement is counted once, under the paper named first
  in its location. Three rows are cross-listed:
  - P2 Prop "Convergence" = P1 Prop 2.6 is counted under P2;
  - P2 §6.2 (pr_ℋ¹) with P1 §4.4 is counted under P2;
  - P2 Cor "valuation" with P3 Cor 5.6 is counted under P2.

  Where a statement has two rows, the second is class (a′) and is not counted again:
  - P2 Prop "Q_BV is Hamiltonian": the even-vector model (card 42, r049) is the second row of the
    Grassmann-odd model (cards 137–139, r050);
  - P2 §6.6 (sec:sdr-lift): the unsymmetrized lift (r061) is the second row of the HPL on Ŝ(A[1])
    (r062);
  - P3 Thm 4.6 for G a connected H-space (r116) is the second row of its EM part (r115);
  - P2 Prop "Plaquette holonomy": the Banach-algebra model with an O(t³) remainder (card 94, r088)
    is the second row of the truncated exp/log model (card 75, r087), since the audit of 98034d8;
  - P1 Lem large-gauge-charge: the Agda homotopy form at X = S¹ (card 82, r102) is the second row
    of the Lean row at X = C_N (card 24, r030). Its other location, eq. u1-shape, is counted in
    r117. Before the audit of 82a1779 this lemma was counted twice.
- **What a paper statement is, and when a statement has several rows** (made explicit after the
  audit of 98034d8):
  - A paper statement is a numbered environment (theorem, proposition, lemma, corollary,
    definition, remark), or a numbered part (i), (ii), … of one. In running text it is a sentence,
    or a displayed equation together with the sentence that contains it.
  - A statement that asserts several separate conclusions (clauses joined by "and", or a second
    sentence inside the environment) may be split into one row per clause; each clause row is
    counted. Examples: P3 Prop 5.3(i) (End(x) ≅ ℕ; and 𝒟 ≃ End(x)), P2 Thm "HPL" (the perturbed
    SDR; and its series with Rem "Smallness"), the two sentences of P1 §3.3 after Thm
    coreflection (J(C_N) ≅ U(1), r071; and π₀Becoming_ω(C_N) = 0, r072).
  - A further row for the same clause (another model, another proof, another system) is a second
    row, class (a′), counted once.
  - A row whose location covers clauses it does not prove, with no other row for them, is
    restricted ("only part of the statement").
  - Applied in the audit of 98034d8: P1 eq. (continuum-limit-spectrum), r026, is restricted (its
    sentence's identification with the Hodge spectrum is not formalized); P2 Thm "The brackets"
    (ii), r085, is restricted (the degree ≤ 2 truncation of r084); P2 Prop "Plaquette holonomy"'s
    Banach model, r088, is a second row of r087; r072 is counted for the Agda proof `Bc-contr`,
    its Lean part alone being (c) like P2 Prop "Vanishing of the Curvature Sector" (r043).
- **Definitions and restatements are specified, not counted.** A row whose formal content is a
  definition (class (b)), a restatement of Mathlib or of another counted row, or a rewrite of an
  assumed hypothesis (class (c)) is not counted. Since the audit of 82a1779 this covers P1 §2.1
  (definition of 𝒟, r013), P1 §4.1 in Lean (a Mathlib restatement; the counted form is the Agda
  encode–decode row r100), P2's dictionary corollaries (r060, definitions), P1 Rem "The choice of
  section" at U(1) (r070, a model with the groups put in by hand), P3 Lem roundtrip (r073, a
  two-step rewrite of the hypothesis A_eq; A_eq itself is proved at U(1) in Agda card 120),
  P3 Cor "Resolution of the Witness Claim" at U(1) (r111, a restatement of cards 85 and 127) and
  P2 §sec:sdr-lift, the Bernoulli generator (r093: no new Lean, a subset of r091's results).
- **Proved as stated** means the formal statement is the paper's statement, up to encoding:
  Mathlib's representation of an object, 0-indexing, an equivalent presentation (e.g. skeletal), a
  different proof, or a more general statement. A 1-categorical form of an (∞,1)-statement, or a
  U(1) form of a statement about general G, is **not** "as stated": such rows are restricted
  (e.g. P3 Prop 5.3(iii) and Prop 5.4 / Cor 5.6, r008 and r011, which hold in symmetric monoidal
  1-categories while P3 states them for (∞Grpd, ×) and Lurie's (∞,n)-bordisms).
- **With an extra hypothesis or in a restricted form** means one of the following:
  - an added hypothesis (e.g. k nontrivial, J divisible, K(0) = 0, 2 ≠ 0);
  - a special case or model (e.g. only at X = C_N, the discrete model k[G], abstract groups with
    exactness as hypotheses);
  - a truncation (cochain degrees ≤ 2; edge values with vanishing triple products in place of the
    BCH series);
  - only part of the statement;
  - in Agda, a homotopy-type model of a smooth object (S¹ for U(1), K(ℤ,2) for the shape corner);
    ten of the twelve Agda rows of Stages 8–11 are in this column (the exceptions are
    π₁(C_N) ≅ ℤ, card 91, and P1 §4.1, card 80, re-based in Stage 13 (b));
  - in the synthetic cohesive layer, a restricted form of the statement proved from the stated
    axioms (eq. u1-shape, cards 106, 108);
  - P3 Cor 5.5(iv): stated geometrically (orientation reversal of bordisms); the Lean states its combinatorial content, that every dagger fixes f.
  Each such row's card says which, under "Differences from the paper".
- **Out of reach** counts the named paper statements with no formalized form at all, restricted or
  otherwise. Each is recorded in [`Roadmap.md`](Roadmap.md), in the Main Theorem table, or under
  "What is not formalized" below:
  - **P1:**
    - Lem "Failure modes of the compactness condition", parts (i) and (ii) (part (iii) is counted,
      card 135);
  - **P2** (Thm "Lurie" and Thm "Cubical Dold–Kan" are cited theorems since Stage 26, not targets):
    - the quantum BV pushforward.
  - **P3:**
    - none (the directed HoTT comparison of §6 is metatheoretic, not a target, since Step 0; "the
      Cobordism Hypothesis does not determine Z_CTQFT" is proved, card 148).
- Foundational theories that run through a paper without being a single statement (the shape
  modality, Eilenberg–MacLane spaces) are not counted separately.
- **Changes with the final re-sync before release (the published texts).** The papers under
  `papers/` are the published versions (Zenodo). Against the texts of 9 December with item 90:
  new abstracts in P1, P2 and P3 (no row quotes an abstract); P1 §2.2's sentence on the fully
  faithful embedding E_dSt ↪ E^der now cites SGA 4 Exp. III Prop. 2.3 (right Kan extension along
  a cocontinuous functor of sites preserves sheaves), HTT §6.2.2 (the same for ∞-sheaves) and
  HTT Prop. 4.3.2.17 (Kan extension along a fully faithful functor restricts to the identity) in
  place of Stacks Tag 00XT; the bibliographies carry the published DOIs of P0–P9. One row is
  re-quoted: the cited row of P1 §2.2 (card 187). It stays cited; no row moves and no count
  changes. The item-90 sentence (Borsten et al.) is unchanged in the published P1, and row r099
  already quotes it.
- **Changes with item 5 of the cleanup round (audit of 98034d8).** The splitting rule above is
  stated explicitly and applied to four rows: r026 (P1 eq. continuum-limit-spectrum) and r085
  (P2 Thm "The brackets" (ii)) as stated → restricted; r088 (P2 Prop "Plaquette holonomy", Banach
  model) restricted → second row of r087; r072 (P1 §3.3, π₀Becoming_ω(C_N) = 0) stays counted,
  now for the Agda `Bc-contr` (card 209), and moves from (a) to (a+d). Counted 102 → 101; as
  stated 39 → 37; restricted 63 → 64; second rows 4 → 5. Ledger groups by letter: (a) 72 → 71,
  (d) 10 → 11; (b1) 8, (b2) 2, (c) 12 unchanged.
- **Dynamics (last round before release, item 1).** Card 215, `HPL/Dynamics.lean`, names folded into the P2 Cor "The abelian sector" row (r094): at U(1), δ = 0, the HPL returns the free data and the chain is constant (`u1_dynamics`); the non-abelian chain order by order in ϰ is a linking card over cards 50, 132, 133, 178, 184, 208, with what P2 asserts beyond them (the completion, modelled by ℕ → V; ϰ = 1, not formalized); the link to the Agda pass-U1 is a matching of rows r094 and r129. P2 §6.7 "Interaction needs 2-cells … On C_N … δ(x)=0 for every field x" is recorded in card 215 (b): on C_N the field chain is constant at every 𝔤 (`C2_worldline_trivial`), and only the ghost-sector vertices are non-zero there (`vertex3_ne_zero`).
- **Scope boundary (last round before release, item 0).** The two-level run of card 214 is the
  boundary of the repository's scope (P1–P3): the promotion U(1) → SU(2) is passive on the data
  P1–P3 produce, as P1 says it may be ("A promotion may also be silent … [P5 §4]"); non-passive
  data are referred by P1 to [P5]. Recorded in card 214 and the Roadmap; no row changes.
- **Changes with item 4 of the round after the paper pass of 9 December** (card 214). The
  generic passive-promotion lemmas are added to r141 (P1 Def minimal-resolving, plain cubical);
  the two-level run U(1) → SU(2) to the SU(2) row (cited-dependent, not counted). No new row; the
  groups are unchanged.
- **Changes with item 3 of the round after the paper pass of 9 December** (cards 212, 213). P3
  Lem 3.1's cyclic clause at every cyclic E (ℤ/2, ℤ/3, ℤ) is added to r106; its SO(3) instance
  to the SO(3) row; the comparison of card 207's Φ with card 100's Φ_G to r115. No new row; the
  groups are unchanged.
- **Changes with item 2 of the round after the paper pass of 9 December** (card 211). P3 Rem
  flatness-holds has no row of its own (a remark); its curvature statements are added to r129,
  next to card 209's flatness of gauge-fixed states. No new row; r129 stays (d).
- **Changes with item 1 of the round after the paper pass of 9 December** (card 210). The
  cohesive form of P2 Def 6.9 (lifts along BR → BU(1), the winding map) is added to the row of
  P3 Cor phi-vs-reg (r129), where `pass-U1` uses it; `pass-U1` is restated as one composite. The
  rows of P2 Def 6.9 (Lean, (a)) and P3 Thm 4.9 get text notes pointing to card 210, without
  names, so their groups do not change. No new row; r129 stays (d).
- **Changes with item 4 after the paper pass of 9 December** (card 209). The end-to-end U(1)
  pass theorem `pass-U1` (Agda, --cohesion) is added to the row of P3 Cor phi-vs-reg (r129), whose
  sentence "Together they discharge the two obligations of a pass" it formalizes at U(1) on C_N;
  no new row, so no row id moves, and r129 stays (d) (Myers' form classifiers). The link from
  the Synthesis output O to the gauge transformation whose charge is read is not formal; card 209
  says what it needs.
- **Changes with item 3 after the paper pass of 9 December** (card 208). P2 §6.6.1's new
  sentence ("Each coefficient is a finite computation: … only finitely many terms of the
  perturbation series contribute to each $\mathrm{Sym}^{m}$") is part of the L∞ clause of the
  row "P2 §6.6, the HPL on Ŝ(A[1])" (r062), whose quote now includes it; it is not a new row, so
  no row id moves. Card 208 proves it as stated on Π_m Sym^m (cone-locality of the HPL), builds
  δ from the ℓ_k on the tensor coalgebra as an odd coderivation of the ϰ-graded deconcatenation
  coproduct, and discharges card 198's nilpotence hypotheses on the ϰ-truncated object. The row
  stays restricted (the coalgebra half). What is still missing for Π_m Sym^m is listed in card
  208, Differences 4.
- **Changes with item 2 after the paper pass of 9 December** (card 207). P3 Thm 4.6's "it is an
  isomorphism of groups": the charge identification χ : πₖG → E through the Postnikov map (card
  203, a bijection) is a group homomorphism for every k ≥ 1, so πₖG ≅ E and Φ : πₖG ≅ E ≅
  π_{k+1}K(E,k+1) are group isos (row r115; SU(2) instance in r165). No row moves.
- **Changes with the re-sync of 9 December** (the paper pass of 9 December, Digest §28; item 1
  of the round of 9 December). The papers under `papers/` are the 9 December texts.
  - P1 §2.2 takes the base E_dSt = Sh_∞(Cart_ℑ) and cites its cohesion (DCCT Prop 4.4.8, §4.5,
    Def 3.4.17, Prop 3.4.18); the Lemma "The site dCart" and the Assumption are gone, and the
    derived site appears only in the extension E^der = Sh_∞(dCart) (Stacks 00XT; Alfonsi–Young
    Prop 3.24), with no cohesion claimed. Card 187 is a cited fact: its row moves from "Out of
    reach" to the cited rows, with P1 §3.1.3 (dCrit in E^der) and P2 §1 as further locations.
    Out of reach 3 → 2 (P1 2 → 1). The formal disk is an object of Cart_ℑ; the rows on Λ and the
    input (P1 §2.1) are unchanged.
  - Rows re-quoted where the text changed: P1 Thm "Analysis retracts Synthesis" ("finitely
    generated, as at every level of the series"); P1 §2.4.4 ("The invariant is $E=\pi_1G$");
    P2 §6.6 (no replacement of K̂; what K̂² = 0 is used for; Berglund's Thm 1.5 "coefficientwise
    in ϰ"); P3 Lem 3.1 (deloops E; the class in π₀hofib ≅ Hom(E,E) is id_E); P3 Thm 4.1 (Φ into
    Ω²K(ℤ,2)). The paper findings on these sentences (P1 §2.4.4 and Thm 3.3 (i), P2 §6.6, P3 Lem
    3.1) are addressed by the new text and marked so in their rows.
  - P1 Lem two-Z (r101) is formalized by the paper's direct chain π₂K(ℤ,2) ≅ [S², K(ℤ,2)]_* ≅
    H̃²(S²) (card 206, `two-Z-direct`, also on ʃBU(1)); card 81's route through ℤ is auxiliary,
    with the sign recorded.
- **Changes with item 4 of the audit of 82a1779** (documents; the rule applied to four more
  rows). As stated 43 → 39, restricted 59 → 63; counted, specified and out of reach unchanged.
  - Restricted now: r014 (P1 models Λ as a map of ∞-operads; the Lean is 1-categorical), r105
    (only π₁(C_N) ≅ ℤ, not Hom(π₁(C_N), U(1)) ≅ U(1)), r117 (Ê is the fibre tower of the cited
    data, not compared with Myers' Def 3.2.1), r124 (π₁(G) read as π₁(ʃG)).
  - r167 lists card 186 (`class-determines-term`), which its statement already quoted.
  - Kept as stated, against the audit: r100 (P1 §4.1 is about U(1), and U(1) = R/ℤ is the
    synthetic ℝ/ℤ, an encoding; matching Myers' unit circle is a separate question, card 106).
- **Changes with item 2 of the audit of 82a1779** (the counting rule, stated above under "How
  the rows are counted"). Counted 113 → 102; as stated 43 → 43; restricted 70 → 59; specified
  36 → 43; four second rows (class (a′)).
  - Second rows, counted once: r049 (of r050), r061 (of r062), r102 (of r030), r116 (of r115).
  - Specified: r013 (b, definition), r023 (c, Mathlib restatement), r060 (b, definitions), r070
    (b, model), r073 (c, rewrite of A_eq), r093 (c, no new Lean), r111 (c, restatement).
  - As stated → restricted: r008 and r011 (1-categorical forms), and the other rows whose Class
    now says so; every counted row's Class says "as stated" or "restricted", and
    `scripts/blueprint.py --check` recomputes the Summary from it.
  - Out of reach unchanged (3).
  - Ledger groups of the 102 counted rows by letter: (a) 72, (b1) 8, (b2) 2, (c) 12, (d) 10.
- **Changes with item 1 of the audit of 82a1779** (ledger tooling). No row moves between
  columns.
  - `scripts/ledger.py` counts `FormClassifiers.FormData` (the data Λᵏ, d) as a cited
    hypothesis, like `FormResolution`. Rows r117, r118, r121, r129 and r132 move from (b)/(c)
    to (d); ledger groups of the counted rows by letter: (a) 80, (b1) 10, (b2) 2, (c) 13, (d) 10.
  - Group (b) is split: (b1) plain Cubical Agda (a file without `--cohesion`), (b2) Cubical Agda
    with the cohesion modalities and no axiom about R.
  - The constructive column says, per name, whether the conclusion is an explicit term or mere
    existence (a propositional truncation or ∃).
  - Every name group in a row carries "— `file`"; `scripts/blueprint.py --check` fails on a
    group without one. Card 199's results are listed as *supporting* on r120, r122, r126 and
    r131 and do not set the row's group.
  - The column "Axioms used" of the Agda tables is generated from the ledger.
- **Changes with Stage 8.**
  - P1 Lem two-Z, P3 Thm "Bidirectional Stability" and P3 Thm "Charge-as-Witness" now have
    formalized (restricted) forms (cards 81, 85, 86), so they left the out-of-reach list.
  - Eq. u1-shape and P3 Cor 4.8 were added to it.
  - P3 Thm 4.6 has two Agda rows: its Eilenberg–MacLane part (card 87) and its H-space form
    (card 88).
  - P3 Thm "Type Evaluation" (Thm 4.9) was removed from the list.
- **Changes with Stage 9.**
  - P2 Def HDA (𝒢₁ ⊗ ⋯ ⊗ 𝒢_r) moved from restricted to as stated (card 90, every r).
  - Two rows were added: P2 Cor 6.14 / P1 §4.6, π₁(C_N) ≅ ℤ (Agda card 91, as stated), and the
    O(A³) claim of P2 Prop bch in a Banach algebra (Lean card 94, restricted).
  - Hypotheses were removed without changing a row's column:
    - P3 Lem 3.1 at k = 0 for non-abelian E (card 89);
    - P3 Thm 4.6, where E := π_k(G) removes π_k(G) ≅ E (card 93), and Φ_G is a group
      isomorphism at k = 1 (card 92). Its U(1) computational content
    was already a Lean row (card 30), so listing it as out of reach counted it twice.
- **Changes with Stage 10.**
  - One row was added: P1 eq. (halting), with the shape as a parameter (Agda card 97,
    restricted). It rests on Eilenberg–MacLane recognition (cards 95, 96), which is a theorem of
    homotopy theory, not a paper statement, so it is not counted separately.
  - Hypotheses were removed without changing a row's column:
    - P3 Lem 3.1: the halting hypothesis "corner = K(E, k+1)" becomes "the corner is k-connected
      with π_{k+1} ≅ E" (card 97);
    - P3 Thm 4.6, G a connected H-space: the Postnikov map G → K(π_k G, k) is constructed
      (card 98), and Φ_G is a group isomorphism for every k (card 100).
  - P1 Lem large-gauge-charge (homotopy form): U(1) ≃ K(ℤ,1) is now derived by recognition, and
    the coHomK and EM models of K(ℤ,2) are shown to agree (card 99).
- **Changes with Stage 11.**
  - Three P1 statements left the out-of-reach list for restricted rows: J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)
    at X = C_N (Lean card 102), π₀Becoming(C_N) = H²(S¹; ℤ) = 0 on its cohomology side
    (card 102), and the X = S² case (Agda card 103). Each computes the cohomology side. The
    identifications J(X) = im(π₀𝓔_ω(X, left corner) → π₀Being_ω(X)) and π₀Becoming_ω = H²
    remain out of reach, and the cards say so.
  - The wreath-product description End(x^{⊗n}) ≅ ℕ ≀ Sₙ is the hom-set content of P3 Prop 5.4
    (prop:bord-free, its proof). It is now proved (Lean card 101) and added to that row, which
    stays "as stated", so it left the out-of-reach list without adding a row.
- **Changes with Stage 13.**
  - P1 eq. u1-shape left the out-of-reach list for a restricted Agda row (cards 106, 108), proved
    from the axioms of the synthetic cohesive layer: ʃU(1) ≃ S¹ and ʃBU(1) ≃∙ K(ℤ,2) for one
    U(1). It stays restricted: unstable, not Π Ê_ω ≃ Σ²Hℤ as spectra; BU(1), not BU(1)_conn.
  - Two P1 sentences are listed as depending on the cited hypothesis de Rham (§3.1.2, §3.2.1).
    They are not counted, because only the hypothesis is formalized, not the sentences.
  - Stage 13 (b) re-based cards 80–82, 85, 86, 91, 99 and 103 on ʃU(1) and ʃBU(1), proved from
    the axioms to be K(ℤ,1) and K(ℤ,2). Each re-based row lists the axioms it uses. Only P1 §4.1
    (card 80) had the S¹ model as its only restriction: it is now proved through the cover
    R → U(1) itself and moved to **as stated, from the axioms**. The others keep restrictions
    beyond the model (Gau(P), general X, D^cpt, the cohomology side, BU(1) ≠ Π Ê_ω), so they stay
    in the restricted column; card 91's row was already as stated.
- **Changes with Stage 14.**
  - Four P1 rows were added, all restricted to [My]'s unstable hexagon: the hexagon's exactness
    and eq. (fibq) (card 110); the absence of a section of q (card 112); the exactness of the class
    sequences (card 113); and J(X) as the image of the left corner (card 114).
  - Two of these left the out-of-reach list: the exactness of the class sequences and the
    non-existence of a section h (§3.3.2). P1's out-of-reach list is now Thm 5.1 alone.
  - Eq. u1-shape now also covers BU(1)_conn (card 111), so its BU(1) ≠ BU(1)_conn restriction is
    removed. It stays restricted (unstable).
  - Myers' form classifiers (Assumption 1) are a second cited hypothesis (card 109). Cards 111 and
    112 depend on it.
  - Flagged as not given by the synthetic hexagon: "J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)" (card 114, item 3).
- **Changes with Stage 15.** No rows were added or moved between columns, so the counts are
  unchanged: P1 39 (16 as stated, 23 restricted, 1 out of reach); total 106. Three rows changed
  within their column.
  - P1 §2.3 (card 110): the hexagon now continues one delooping at a time (card 115, [My] Thm 2.4.2,
    last sentence), and the long sequences are those of class groups. The restriction "sequences
    at the inner positions only" is removed. The row stays restricted (unstable).
  - P1 §3.3, the class sequences (card 113): proved as exact sequences of groups (card 115), and
    of abelian groups at G = BU(1)_conn with Be = Being(X) (card 116). An Agda instance of Stage 6's
    `Hexagon` exists at U(1) for every X. This is a cross-system correspondence with Lean cards
    54–60, not a discharge. The restriction "pointed sets" is removed; "unstable" remains.
  - P1 §3.3.1, J(X) (card 114): the first step toward J(X) = H¹(X; ℝ)/H¹(X; ℤ) at n = 1 (card 117).
    The rest stays flagged, with the three missing steps named. Card 114's claim that de Rham is
    needed is corrected: it is needed only for smooth representatives.
  - Flagged (card 116): the brief's "B²U(1)_conn using Λ²" is [My]'s B²_∇U(1), which is not a
    delooping of BU(1)_conn ([My] p. 33). The delooping used is fib(B²d), which needs only Λ¹.
- **Changes with Stage 16.** After the Stage 16 review's fidelity audit: P1 40, P3 19; total 107
  (18 Agda); five statements specified, not counted. Before the audit, four rows had been added
  (P1 41, P3 21; total 110; 21 Agda), with P3 Cor 4.8 and Cor "Constructive Sufficiency" counted
  as restricted.
  - **Fidelity audit (cards 121–126).** Every formal statement is classed as (a) content,
    (b) specification or (c) restatement, next to its paper sentence (each card's audit section).
    Only (a) counts as formalized. The following moved out of the formalized count to the new
    "specified" column:
    - P1 Def reg-inter (card 125);
    - P3 Cor 4.8 and Cor "Constructive Sufficiency" (card 126);
    - P1 §2.3.1's base-change sentence and Def minimal-resolving (card 123), split from the U(1)
      row, which stays.
    Cards 121 and 122 are specifications too; the Lean rows they accompany are unchanged here.
    P3 Cor 4.8 and Constructive Sufficiency are not returned to the out-of-reach list: they are
    specified.
  - **E ≅ ℤ at U(1)** (card 124): pointed self-maps of K(ℤ,2) are classified by ℤ (`EMMaps.agda`), so
    E ≃ ℤ with id_{π₁G} ↦ 1. The U(1) row (P1 §2.3.1 intrinsic cell, §2.4.4) is content.
  - **One BU(1)_conn** (cards 116, 118): a crisp pointed equivalence BU(1)_conn ≃ Ω³Y₄ carries
    the left half of the hexagon; card 118's J(X) is the image of card 116's homomorphism j_* in
    Be(X) (`HexagonLink.agda`).
  - P1 §3.3.1/§3.3.5, J(X) (card 114's row): J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) at n = 1 is proved for every
    X (card 118). J(X) is divisible, under the new ring axiom "R is a ℚ-algebra" (card 119).
  - Stage 6's remaining hypotheses: divisibility of J (Lean card 55) and A_eq (Lean card 62) are
    proved at U(1) in Agda (cards 119, 120). These are cross-system correspondences, not
    discharges.
  - Phase (d): internal forms of the tower statements. Cards 121, 122 and 123 add internal
    counterparts to the existing Lean rows P1 §2.1 (Λ, the input), §2.2 (slices), §2.4.3 (iterated
    slice), eq. (laxator) and Rem 2.1.1 (obstructions force promotions); those rows keep their
    columns. One counted row: the intrinsic cell and E at U(1) (card 124). Specified only: the
    base-change cells and promotion datum (card 123), Def reg-inter (card 125), and the two P3
    corollaries (card 126).
  - **Flagged as a possible paper change** (resolved since, no paper change; card 125): P1 Def
    reg-inter, "It is an assignment between levels rather than a morphism in a single topos".
    Formally it is a morphism over the product context into pointed types (card 125).
  - Two axioms were added as crisp module parameters (card 104): ♭𝔻 ≃ 1 (used by card 122) and
    "R is a ℚ-algebra" (card 119).

- **Changes with the fidelity audit of cards 0–117 (survey after Stage 16).** Every card is
  classed (docs/Audit.md), and every row has a Class column. 22 rows are (b) or (c) and leave the
  count. They stay in their tables, marked:
  - **P1 (9):** §2.1 the input; §2.1 the active classifier; §2.1 runs and indices; eq. (laxator)
    and Def 2.4; Rem 2.1.1 and §2.4.3; §2.4.3 the tower map; §2.2 the tower of slices; §2.4.3 the
    iterated slice; Def "The Realization maps".
  - **P2 (8):** Def SDR; Prop "Vanishing of the Curvature Sector on a Graph"; Cor "Causal time is
    the valuation"; the CFA definitions (local observables, structure maps); Prop "Local
    Constancy"; Prop "The causal slice is an E₁-algebra"; Def HDA (precubical identities); Cor
    "The interaction vertices".
  - **P3 (5):** Def 5.1; Prop 5.3 applied to runs; Prop 5.3(iii); Cor 5.5(ii); Cor 5.6
    eq. (automaton).

  Counts: P1 31, P2 40, P3 14, total 85 (67 Lean, 18 Agda); 27 specified. Earlier stages did not
  record each row's column. The split of the moved rows between "as stated" and "restricted"
  follows each row's difference text: as stated for P1 6, P2 3, P3 5; restricted for P1 3, P2 5.

- **Changes with Stage 17.**
  - Counts: P1 32, P2 42, P3 19; total 93 (69 Lean, 24 Agda); 23 specified.
  - New content rows, each class (a):
    - P3 Cor "The computed return path" (card 127);
    - P1 Lem coefficient-truncated at n = 1 (card 128);
    - P3 Cor "Φ and the regulator close the pass on different data" (card 129);
    - P3 Cor "Resolution of the Witness Claim" at U(1) (card 131);
    - P3 Cor 4.8 and Cor "Constructive Sufficiency" at U(1) (cards 131, 127). These left
      "specified"; their every-level forms stay specified, card 126.
  - Rows moved from (c) to (a):
    - P2 Cor "Causal time is the valuation" (card 132);
    - P2 Cor "The interaction vertices", through ℓ₃ (card 133).
  - J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) now holds as groups for Be(X)'s structure (card 130). That is card
    114's row, which stays counted once.
  - **Audit correction:** card 42's `master_equation` is (c), vacuous in the even model (card 42,
    audit note). The row stays (a) through `hamiltonian_SBV`.
  - **Flagged:** "B_ω ≅ k[G^δ]" (the stated target of the 1-categorical Lurie lemma) does not
    occur in P2. Docs/Audit.md has the Stage 17 status of all 25 items.

- **Changes with Stage 18.**
  - New table "Out of reach (no formalized form)": one row per P1–P3 statement with no formal
    statement, naming the missing theory. P1's list now has six entries: Thm 5.1, its three
    corollaries, Lem compactness-failure, and Prop stability-mechanism. These were found by the
    environment audit and counted nowhere before.
  - P1 Prop mu-eta has a specified row.
  - The every-level rows of P3 Cor 4.8 and Constructive Sufficiency were folded into their counted
    U(1) rows, so each statement is listed once.
  - Two name slips were corrected (`windingConn`'s file; the six Deloop compatibilities).
  - Counts:
    - P1: 32 counted, 13 specified, 6 out of reach;
    - P2: 42 counted, 6 specified, 7 out of reach;
    - P3: 19 counted, 5 specified, 2 out of reach.

    Totals: 93 counted, 24 specified, 15 out of reach, over 132 rows; plus 3 cited-hypothesis
    rows.
  - The blueprint (`site/index.html`, `scripts/blueprint.py --check`) is generated from this file
    and checks every formal name.

- **Changes with Stage 19** (the last P1–P3 stage).
  - Counts:
    - P1: 34 counted, 13 specified, 5 out of reach;
    - P2: 42 counted, 6 specified, 7 out of reach;
    - P3: 19 counted, 5 specified, 2 out of reach.

    Totals: 95 counted (69 Lean, 26 Agda), 24 specified, 14 out of reach.
  - P1 Prop stability-mechanism left the out-of-reach table for a counted U(1) row (card 134).
  - P1 Lem compactness-failure is split into part (iii), counted (card 135), and parts (i)–(ii),
    which stay out of reach with their named theory.
  - P2's ghost–field vertices ℓ_k are formalized at all orders from the Bernoulli series (card 136).
    The interaction-vertices row stays counted once. The out-of-reach entry is now the
    L∞-relations alone (Grassmann ghosts).

- **Changes with the wording check (item 0 after Step 7 of 3 December).**
  - P1 Lem dcart (card 187) moves from the cited rows to "out of reach": it is the author's lemma,
    verifying the conditions of Schreiber Prop 4.4.8 for dCart (and an Assumption for
    non-0-truncated D), not a restatement of a cited theorem.
  - Card 185 gains `HPL/HEData.lean` (the perturbed data without (SDR1), the side conditions or
    K² = 0: chain maps, (∂_B^δ)² = 0, (SDR2), in general) and the failure of (SDR3) in its
    counterexample (`Kδ_iδ_ne_zero`, `pδ_Kδ_ne_zero`, `Kδ_sq_ne_zero`).
  - Stale bullet "P2 Main Theorem (iii)" removed from the out-of-reach list (counted, card 172).
  - Counts: 113 counted (80 Lean, 33 Agda), 34 specified, 3 out of reach (P1 2, P2 1), 5 pending,
    3 not targets, 7 cited rows. 847 results in `scripts/Axioms.lean`.

- **Changes with the axiom ledger (item 1 after Step 7 of 3 December).** No row moves.
  - `scripts/ledger.py` extracts each row's dependencies from the build (Lean `#print axioms`
    through the generated `scripts/Ledger.lean`; Agda's own full types, module parameters
    included) and writes [`Ledger.md`](Ledger.md), `site/ledger.html`, the README summary and a
    **Ledger:** line in every card; `scripts/check.sh` fails if they are stale.
  - Counted rows by group: (a) 80, (b) 11, (c) 13, (d) 9. The nine (d) rows: seven depend on
    Myers' form classifiers (cards 112, 114, 128, 129, 143, 151, 172), as this map already says
    they may ("proved from the hypothesis"); two (the intrinsic-cell row, cards 124, 156, 165, 166, 177, 188, 189; and Rem classifying-objects-status, card 166) are (d) only through
    their SU(2)/SO(3) names (`S³-silent`, `manifold-cell≃π₁`, `SO3-E≅ℤ/2`), their other names
    being (b) or (c). Every (c) row is (c) through characteristic 0 alone; Kock–Lawvere,
    ℚ-algebra and ♭𝔻 ≃ 1 enter only the supporting cards 119 and 122, which no row cites.
  - Six counted rows (cards 35, 56–60) gained the file of their Lean names, so that the blueprint
    and the ledger resolve them.

- **Changes with the P3 page (item 2 after Step 7 of 3 December).** No row moves.
  - `site/p3.html`, generated by `scripts/blueprint.py` from the P3 source, this map, the ledger
    and [`P3Statements.md`](P3Statements.md) (rows per statement and one plain line each):
    all 41 numbered statements of P3 (this entry first said 42, a miscount), the directed-cobordism results first.
  - The row "P3 Prop 2.5 (prop:defect)" is renumbered Prop 2.6, its number in the text of
    2 December (one counter per section, remarks included; the forward-arrow definition is 2.5).
  - Two P3 definitions have no row: Def 2.1 (identity type, its semantics) and Def 2.3 (the
    charge of a level, π₀ of the gauge group; its U(1) value is P1 Lem large-gauge-charge, cards
    24, 82). They are listed on the page as "no PaperMap row", not classified.

- **Changes with item 3 after the review of #55–#58** (the nine ledger-(d) rows; analysis in
  [`Audit.md`](Audit.md)). No category changes.
  - Moved from (d) to (c): P2 Main Theorem (iii) at U(1) and P3 Cor phi-vs-reg. Their names are
    now in `Cohesion/RegIntraU1.agda`, which does not take Myers' form classifiers; they never
    used them.
  - Also moved: the intrinsic cell and P1 Rem classifying-objects-status. The cited
    closed-manifold instances `manifold-cell≃π₁`, `S³-silent` and `SO3-E≅ℤ/2` are listed only
    under the cited rows.
  - Staying (d), with the hypothesis essential to the statement or to the only proof found:
    - no section (exactness at ♭U(1));
    - the gauge-fixing lift's U(1) clause, J(X), Lem coefficient-truncated and Rem
      flat-vs-charge (♭Λ¹ = ∗).
  - Ledger groups of the 113 counted rows: (a) 80, (b) 11, (c) 17, (d) 5.

- **Changes with item 4 after the review of #55–#58** (P3 Defs 2.1 and 2.3).
  - Specified: P3 Def identity-type (card 194, `IdentityType.agda`: the path object A^I → A × A,
    {a} ×^h_A {b} ≃ (a ≡ b), the fiber of the endpoint map ≃ (a ≡ b), identity types of a set are
    propositions) and P3 Def spec (card 195, `ChargeOfLevel.agda`: π₀ of the sections of Ad P;
    [X, G] when Ad P is trivial; ≅ ℤ at U(1) on S¹ via card 82). Both are (b) definitions.
  - The P3 page lists them with their rows instead of "no PaperMap row".
  - Counts: 113 counted (80 Lean, 33 Agda), 36 specified, 3 out of reach, 5 pending, 3 not
    targets, 7 cited rows. 868 results in `scripts/Axioms.lean`.

- **Changes with item 1 after the review of #55–#58** (P2's L∞-morphism claim). No row moves.
  - [`HPLCoalgebra.md`](HPLCoalgebra.md): a paper proof, not formalized, for P2's K̂ as
    written. Under Def SDR (SDR3 included), K̂ = D_K/N on Sym(H) ⊗ Sym^{N≥1}(ker p), with D_K the
    derivation extension of K. From this, K̂² = 0 and K̂∂K̂ = K̂ (so the replacement is never
    necessary); i_δ is the coalgebra map of the tree recursion; p_δ is a coalgebra map
    (induction on arity, using p_δK̂ = 0); ∂_B^δ = p̂(∂̂ + δ)i_δ is a coderivation.
  - The published source: Berglund, AGT 14 (2014), Thm 1.5 with the symmetrized tensor-trick
    homotopy (Def. 5.1; weights k!(n−1−k)!/n!, Prop. 5.2; a pseudo-derivation, Thm 5.4),
    checked against arXiv:0909.3485v2. The identification (g, f, h) = (i, p, −K),
    C = Lie^¡, t = δ, and coefficientwise in ϰ for the product, is written out in the note.
    Huebschmann (arXiv:0708.3977) does not cover P2's construction; Loday–Vallette Ch. 10 and
    Huebschmann–Kadeishvili were not checked.
  - The lemmas are checked numerically (`scripts/experiments/hpl_coalgebra.py`) through arity 4.
  - Proposed wording for P2 in the note, §8. P2's sentence also lists K_δ among
    "the L∞-morphisms"; it is the perturbed homotopy.
  - Counts unchanged: 113 counted (80 Lean, 33 Agda), 34 specified, 3 out of reach, 5 pending,
    3 not targets, 7 cited rows. 868 results in `scripts/Axioms.lean`.

- **Changes with item 2 after the review of #55–#58** (constructivity on the Agda side). No row
  changes category.
  - P1 Thm "Analysis retracts Synthesis": Agda names added from `HexagonSynthesis.agda`,
    `FGExtension.agda` and `Z2Cyclic.agda` (card 197). The finitely generated case of (i) is proved
    without choice: additive Synthesis maps for h additive, and the explicit map for every h.
    `FGExtension.agda`'s `Extends` now takes mere division (`MDiv`); card 172 passes
    `Div→MDiv ℚ-div`.
  - P3 Thm 4.9 at U(1): Agda names added from `WindingConstructive.agda` (card 196). The winding
    is extracted by unique choice from the mere existence of a lift, with no choice principle.
  - Both rows were Lean rows and stay counted under Lean in the summary table; they now also have
    Agda results, so the ledger counts them under (a) and (b).
  - The ledger has a column *constructive (Agda)* for the six rows whose paper statement claims
    constructivity (`scripts/ledger.py`, `CONSTRUCTIVE_CLAIMS`): P1 Thm 3.3 (i); P3 Thm 3.5, Thm 4.1,
    Thm 4.9, Cor caps-as-types and Cor Constructive Sufficiency. All six are certified.
  - Ledger, counted rows by group: (a) 78, (a+b) 2, (b) 11, (c) 17, (d) 5; by letter (a) 80,
    (b) 13, (c) 17, (d) 5. Counts otherwise unchanged: 113 counted, 36 specified, 3 out of reach,
    5 pending, 3 not targets, 7 cited rows.

- **Changes with item 3 after Step 7 of 3 December** (the coproduct on Sym; the symmetrized
  condition). No row moves.
  - Card 193, added to the row "P2 §6.6, the HPL on Ŝ(A[1])": deconcatenation intertwines the
    block actions τ ⊕ 1, 1 ⊕ τ with ρ(τ) ⊗ 1, 1 ⊗ ρ(τ) (Koszul signs included), so it maps
    Sym^{p+q} into Sym^p ⊗ Sym^q: the coproduct on Sym (the unshuffle coproduct up to the scalar
    C(p+q, p) under P2's identification by π_m, ι_m).
  - The question card 191 left open is settled negatively: P2's K̂ does not satisfy
    ΔK̂ = ½(K̂ ⊗ 1 + 1 ⊗ K̂ + îp̂ε ⊗ K̂ + K̂ ⊗ îp̂)Δ on all of Ŝ(A[1]). It holds on Sym² (card 191)
    and fails on Sym³ at the (1,2)-component, in card 191's ℚ example (1/3 against 1/2).
  - Not formalized, computed (exact rationals, `scripts/experiments/hpl_coalgebra.py`, not run by
    the check): for P2's K̂ on genuine dg Lie algebras with generic retracts, i_δ and p_δ are
    coalgebra maps and ∂_B^δ is a coderivation through arity 4. So P2's L∞-morphism claim looks
    true, but it does not follow from a coalgebra-homotopy property of K̂ (one-sided, card 191;
    symmetrized, card 193). P2 gives no other argument, and Cattaneo–Mnev's statements concern
    their own maps.
  - Counts unchanged: 113 counted (80 Lean, 33 Agda), 34 specified, 3 out of reach, 5 pending,
    3 not targets, 7 cited rows. 868 results in `scripts/Axioms.lean`.

- **Changes with Step 7 of 3 December** (the cubical identities against a printed source).
  - Card 192: all relations of Grandis–Mauri (TAC 11 (2003)) (5) and (16) hold for the concrete
    faces, degeneracies and connections of card 171; P2's precubical identity is (5)'s first line
    dualized (`precubical_identity`), and every presheaf on `BoxP` is a `Precubical`
    (`toPrecubical`). Added to the Def HDA row, which stays (b).
  - **Finding about the printed source, not about P2:** Grandis–Mauri (16) prints
    γ^β_j δ^α_i = δ^α_i ε_i for j = i − 1, α ≠ β; the maps give δ^α_{i−1} ε_{i−1}
    (`gm16_printed_false` at n = 2). The corrected form agrees with Brown–Higgins–Sivera's dual
    relation (quoted from memory; the book was not attached). Card 171 is unaffected (its site is
    their Thm 5.2 (a), not the presentation (c)).
  - Counts unchanged: 113 counted (80 Lean, 33 Agda), 34 specified, 2 out of reach, 5 pending,
    3 not targets, 8 cited rows. 841 results in `scripts/Axioms.lean`.

- **Changes with Step 6 of 3 December** (Koszul-signed S_m action, Ŝ(A[1]), coderivations).
  - New counted row "P2 §6.6, the HPL on Ŝ(A[1])" (cards 190, 191), restricted. It leaves the
    out-of-reach table, by this map's definition (a restricted formal form now exists): the
    Koszul-signed S_m action on A^{⊗m} is a group homomorphism commuting with ∂_m, i^{⊗m} and
    p^{⊗m}; the SDR on A^{⊗m} (telescoping), on Sym^m = range π_m (K̂∂̂K̂), and on Π_m Sym^m;
    the filtered HPL on it, for any linear δ raising the κ-filtration with (∂̂ + δ)² = 0.
  - Coderivations: on the tensor coalgebra (deconcatenation) ∂_m is a coderivation and K_m a
    coalgebra homotopy. The K̂ ↦ K̂∂K̂ question (card 191): K∂K = K − K²∂ in general, so the
    replacement is the identity when K² = 0, and K∂K is again a coalgebra homotopy exactly when
    (K²ε ⊗ ∂ + ip∂ ⊗ K²)Δ = 0. P2's symmetrized K̂ on Sym² is not a one-sided coalgebra homotopy
    (a 2-dimensional ℚ example with K² = 0), so P2's "L∞-morphisms" rests on the citation of
    Cattaneo–Mnev. An observation, not a false sentence; the symmetrized condition is open.
  - Not formalized: the arity-k coderivations of the ℓ_k, the unshuffle coproduct on Sym,
    D² = 0 ⇔ the L∞ relations.
  - Counts: 113 counted (80 Lean, 33 Agda), 34 specified, 2 out of reach, 5 pending, 3 not
    targets, 8 cited rows. P2: 48 counted (25 as stated, 23 restricted), 1 out of reach.
    819 results in `scripts/Axioms.lean`.

- **Changes with Step 2 of 3 December** (E beyond U(1); π₁(SO(3)) ≅ ℤ/2).
  - The counted row P1 §2.3.1 / §2.4.4 (intrinsic cell) gains, beyond U(1) (card 188): for a
    comparison q with ʃBG̃ 2-connected and ʃBG 1-connected, the fiber of Πq is connected and its
    π₁ (the new E) is π₂ΠBG; at a discrete test object K(A,2), π₀hofib ≅ H²(ΠBG; A) ≅
    Hom(π₂ΠBG, A), the obstruction class ↦ id. Instantiated at U(1) with no hypothesis. The
    row stays restricted: only the case k = 1 with ΠD' 2-connected of "The class of a general
    comparison", and the test object is discrete by hypothesis.
  - π₁(ℝP³) ≅ ℤ/2 in plain HoTT, and with the cited shape π₁(ʃSO(3)) ≅ ℤ/2 and E ≅ ℤ/2 at SO(3)
    (card 189, in the SO(3) cited-dependent row).
  - Not reached: the π₀hofib form at SO(3) (discreteness of K(ℤ/2,2) is not proved).
  - No paper finding beyond Step 1's (the "intrinsic class" display names π₀hofib E).
  - Counts unchanged: 112 counted (79 Lean, 33 Agda), 34 specified, 3 out of reach, 5 pending,
    3 not targets, 8 cited rows. 789 results in `scripts/Axioms.lean`.
- **Changes with Step 1 of 3 December** (quote sync to the text of 2 December).
  - Quotes synced: P1 Def reg-inter and §2.4.4 (E is the lowest homotopy group of the fiber of
    Πq, π₀hofib ≅ Hom(E, E) with the class id_E); P1 Thm 3.3(i) and 3.5(2); C_N with N ≥ 2;
    P2 based ghosts, the antifield formula, the causality sentence, the Bernoulli sentence, the
    K̂² sentence, Prop 6.31(v); P3 Lem 3.1, Thm 3.5 Steps 2 and 2′, Cor 3.6, Thm 4.6 with its
    k = 0 case, Cor 4.8, Thm 4.9, Cor 5.6 and Rem 6.1.
  - New results, all in existing rows: P2 Prop 6.31(v), Maurer–Cartan clause, both directions
    of "exactly when" (card 184); the perturbed retract without K̂² = 0 (card 185); the transpose
    of the forward propagator (card 41); P1 Thm 3.5(2) as a bijection of sets for any h (card
    57); P3 Φ(n) = f₁ⁿ, Thm 4.6 at k = 0 for any group, and "k ≥ 1 forces the group abelian"
    (card 186); card 125's `Extraction` now carries E with π₀ ≅ Hom(E, E) and the class ↦ id_E.
  - P1 Lemma "The site dCart" (new on 2 December) is a cited row (card 187, Layer 2): derived
    manifolds and the nerve theorem are not in the libraries; it enters only as the model of the
    cohesion axioms.
  - **Paper findings** (for the author):
    - P2 §6.6: "The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
      $\hat K^{2}=0$" is false for p_δ i_δ = id: p_δ i_δ = 1 + p𝒜K̂²𝒜i, and card 185 has a
      6-dimensional counterexample over ℚ with p_δ i_δ = ½. The chain-map properties,
      (∂_B^δ)² = 0 and (SDR2) hold without it.
    - P1 §2.4.4, "The intrinsic class": the display "E = π₀hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅
      Hom(π₁G, π₁G)" names π₀hofib E. Two paragraphs later E is the lowest homotopy group of the
      fiber, π₁G for the universal cover. The two differ when π₁G is not cyclic (π₁G = ℤ² gives
      Hom ≅ ℤ⁴).
    - P3 Lem 3.1 deloops π₀(hofib(Γη_X)) and identifies it with π_{k+1}(ΠÊ_ω). With P1's new E
      the delooped group is E, and π₀hofib ≅ Hom(E, E) is E only for cyclic E.
    - P1 Thm 3.3(i) still reads "free" in the text of 2 December; the decision of 3 December
      changes it to "finitely generated" (card 183 proves that case).
  - Resolved: P3 Rem 6.1 adopts card 127's rewording; P2's antifield formula is now the paper's
    own (card 41).
  - Counts: 112 counted (79 Lean, 33 Agda), 34 specified, 3 out of reach, 5 pending, 3 not
    targets, 8 cited rows. 789 results in `scripts/Axioms.lean`.

- **Changes with the decisions of 3 December** (the 2 December paper pass).
  - The paper text is now the version of 2 December 2026 (`papers/`); quotes are synced to it in
    the next step.
  - P1 Thm 3.3(i), finitely generated case (card 183): additive Synthesis maps by explicit
    division in J(X), a quotient of a real vector space, on the cyclic generators of
    π₀Becoming(X); no Baer. The non-additive Synthesis map is explicit: an additive lift on the
    generators, corrected in curvature by a Hodge section K of d through the hexagon's diagonal
    a : D → Be. It goes through; it needs a and K as data. The row stays counted (restricted).
  - P2 Main Theorem (iii) (card 172): `QInjective` is removed; the Agda layer uses no choice. The
    null-homotopy is proved for the restriction to every finitely generated group by explicit
    division in ℚ (`FGExtension.agda`), with the torus ℤ² as the case with content. The row
    moves from "extra hypothesis" to "restricted form" (same column). The case of all of ♭U(1)
    (Baer) is a new row under "Not targets".
  - P2's Bernoulli-generator sentence (§sec:sdr-lift, new on 2 December) has a counted row
    (cards 133, 136, 140, 141; no new Lean). BCH and all-orders ℓ_k stay not targets.
  - P2 Rem concat-is-product returns to "Pending" until Step 10 (card 182's Lean stays; Prop
    CFA-ltg keeps card 182).
  - Counts: 112 counted (79 Lean, 33 Agda), 34 specified, 3 out of reach, 5 pending, 3 not
    targets, 7 cited rows.

- **Changes with Step 10a (c)** (the remainder of Step 9).
  - P2 Def FA is specified on the causal interval site in k-modules (card 181): the Čech
    simplicial module of a prefactorization algebra on a cover, its alternating face map complex,
    and the local-to-global axiom as Mathlib's `QuasiIso` of the augmentation. The axiom holds for
    every cover containing V (an extra degeneracy), so for every finite causal cover: the step
    card 64 left unformalized. The pending row moves to "specified".
  - Every locally constant prefactorization algebra is a factorization algebra in this sense, for
    every causal cover (card 182). The Weiss condition gives one member that contracts each cycle;
    no nerve theorem is used. So the discrete model F(I) = k[G] is a factorization algebra. P2 Rem
    concat-is-product moves from pending to counted (restricted: degree 0, the discrete model). The
    Prop CFA-ltg row (card 64) now covers every causal cover in degree 0.
  - Not reached: P2's F(I) = C_•(ΩΓ(♭Ê|_I); k) and Lurie's theorem (the (∞,1)-layer, Step 10).
  - Counts: 112 counted (79 Lean, 33 Agda), 34 specified, 3 out of reach, 4 pending, 2 not
    targets, 7 cited rows.

- **Changes with Step 10a (b)** (the remainder of Step 6).
  - P2's δ(x) = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) is constructed from multilinear ℓ_k of every arity,
    and card 48's estimates are proved for it. Thm pass-filtration and its second sentence hold for
    this δ (card 178). The rows of cards 47 and 48 gain card 178.
  - The symmetrization step of P2 §sec:sdr-lift is proved in general: conjugating an SDR by
    retractions whose idempotents commute with ∂, i, p gives an SDR after K ↦ K∂K, and a finite group
    with |G| invertible supplies them (card 179). The sdr-lift row gains card 179 and stays
    restricted; the HPL on Ŝ(A[1]) stays out of reach (Koszul-signed S_m action, Π_m, coderivations).
  - The BV Laplacian on card 137's odd model: Δ² = 0, the BV relation with card 138's antibracket,
    Berezin integration, odd Stokes and ∫ΔF = 0 (card 180, supporting). The quantum BV pushforward
    stays out of reach (gauge-fixing pushforward and its HPL, cited).
  - Not targets of Step 6 after all: the full BCH series (P2 uses BCH only in Prop prop:bch, through
    O(A³), card 94) and all-orders ℓ_k on the HDA beyond the lattice master action (cards 136, 140,
    141). Neither is a separate P2 statement.
  - Counts unchanged: 111 counted, 33 specified, 3 out of reach, 6 pending, 2 not targets, 7 cited
    rows.

- **Changes with Step 10a (a)** (the remainder of Step 4).
  - SU(2) as the unit quaternions over the line, and SO(3) = SU(2)/±1, as explicit crisp groups
    (cards 175, 176). The group laws are ring identities; no hypothesis.
  - With the cited shape hypothesis (card 167, now also with the instance SO(3) ≅ ℝP³): SU(2) is
    silent and SO(3) is not; at SU(2) the halting form τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4) and P3 Thm 4.6's Φ
    (k = 3, E = ℤ). Two new cited-dependent rows; not counted.
  - The counted row P1 §2.3.1 / §2.4.4 gains H²(ΠBG; π₂ΠBG) ≅ Hom(π₂ΠBG, π₂ΠBG), with the
    obstruction class going to id, for every crisp G with connected shape (card 177, no
    hypothesis). It stays restricted: E = π₀ hofib(Γη) ≅ H² is U(1) only.
  - Not reached: E = π₀ hofib(Γη) ≅ H² beyond U(1) (needs pullback-stability of ʃ-connected maps
    or ʃBG̃ contractible); π₁(SO(3)) ≅ ℤ/2; Prop stability-mechanism beyond U(1). P3 Thm 3.5 and 4.1
    are stated by the paper at U(1) only; their second-level form is Thm 4.6, done at SU(2).
  - Counts: 111 counted (78 Lean, 33 Agda), 33 specified, 3 out of reach, 6 pending, 2 not
    targets, 7 cited rows.

- **Changes with the review of Steps 1–9** (decisions 1 and 2).
  - Decision 1: the injectivity of ℚ among crisp discrete abelian groups (`QInjective`, Baer's
    theorem) is a module parameter, recorded with the axioms (README, Foundations). It is the one
    use of choice. No choice-free version exists: a φ : ♭ℝ → ℚ with φ(1) = 1 is necessarily
    non-constructive. (Superseded by the decisions of 3 December: the parameter is removed and
    the finitely generated case is proved without choice.)
  - P2 Main Theorem (iii) at U(1) is proved from it (card 172; the null criterion, card 174). The
    row leaves "out of reach" and is counted, in the column "with an extra hypothesis".
  - Decision 2: card 171's concrete site was compared with Grandis–Mauri, *Cubical sets and their
    site*, TAC 11 (2003), Thm 5.2: it is their description (a) of the intermediate site 𝕁, and our
    generators are their formulas (12), (4), (15). The presentation (c) by the cocubical relations
    is their theorem; it is not formalized.
  - Counts: 111 counted (78 Lean, 33 Agda), 33 specified, 3 out of reach, 6 pending, 2 not
    targets, 5 cited rows.

- **Changes with Step 9** (E₁/lcFA models).
  - Specified: P2 Def preFA and Def lcFA (card 173), on the causal interval site and valued in
    k-modules. The discrete model is a locally constant prefactorization algebra.
  - Not reached:
    - Def FA (it needs the Čech complex of chain complexes);
    - Rem concat-is-product (it depends on Def FA);
    - Lurie's theorem, stated at the homotopy-category level.

    These are reassigned to Step 10.
  - Counts: 110 counted (78 Lean, 32 Agda), 33 specified, 4 out of reach, 6 pending, 2 not
    targets, 5 cited rows.

- **Changes with Step 8** (rational).
  - P2 Main Theorem (iii) is stated at U(1) (card 172). The part true of every map of that shape
    is proved: zero on all homotopy groups.
  - The null-homotopy is not proved. It needs the splitting of the extension of ♭U(1) by ℚ
    (Baer's theorem, choice). The row stays out of reach, now with a formal statement. Choice as
    a module parameter is a decision for the author.
  - Counts unchanged.

- **Changes with Step 7** (cubical sets with connections, L-C).
  - P2 Def HDA's cubical completion HDA^Γ is stated (card 171). It is the left adjoint of the
    forgetful functor from cubical sets with connections to precubical sets (Mathlib's left Kan
    extension), on the concrete box category with connections. The row stays specified.
  - P2 Thm "Cubical Dold–Kan" is stated (cited theorem, Brown–Higgins 2003).
  - Not reached:
    - identifying cards 69–71's `Precubical` with a presheaf;
    - the normalized complex;
    - the proof of Dold–Kan (optional, 6–8 weeks);
    - Grandis–Mauri's presentation of the site by the cubical identities. The identities could
      not be checked against a source in this session (ncatlab.org is not reachable), so they
      were not transcribed. (Since the review of Steps 1–9 the concrete site is checked against
      Grandis–Mauri Thm 5.2; see the changes with the review.)

    Counts unchanged.

- **Changes with Step 6** (Lean algebra).
  - P2 Def SDR is stated on Mathlib's `HomologicalComplex` with a Mathlib `Homotopy` (card 170,
    moved from Step 1). An SDR is a homotopy equivalence. The row stays specified.
  - Not reached (Step 6's other items, 8–10 weeks in the survey):
    - all-orders ℓ_k on the HDA;
    - BCH in Banach algebras;
    - Ŝ(A[1]) with coderivations;
    - the BV Laplacian and Berezin integration;
    - pass-filtration terms k ≥ 3;
    - transfer of P2's SDR instances to the Mathlib form.

    They are recorded in the Roadmap with Step 10's remaining items. Counts unchanged.

- **Changes with Step 5** (Lie algebroids, L-L).
  - P1 Thm 5.1 is counted, in restricted form (card 169). It leaves the cited-dependent rows.
    - On the chart model, Atiyah's local description of infinitesimal bundle automorphisms is
      proved: the U(1)-invariant vector fields are exactly the v + f ∂_θ.
    - The families of them that respect the gluing are exactly L_{g_ij}.
    - Atiyah 1957 is no longer a cited input.
  - Not reached:
    - the Lie differentiation of the automorphism groupoid through 𝔻 (synthetic);
    - the corollaries BRST, ghost and Russian beyond one patch;
    - Rem left-corner-real (higher Deligne objects).

    These are recorded in the Roadmap with Step 10's remaining items.
  - Counts: 110 counted (78 Lean, 32 Agda), 31 specified, 4 out of reach, 8 pending, 2 not
    targets, 5 cited rows.

- **Changes with Step 4** (general G, L-G).
  - Counted:
    - P1 Rem classifying-objects-status, as stated (card 166);
    - P1 Rem shape-corner-identification, restricted to BG in place of BG_conn (card 166).
  - The counted row P1 §2.3.1 (intrinsic cell) now has "precisely when π₁(G)=0" for every crisp G
    with π₁ read as π₁(ʃG) (cards 165, 166). It stays restricted at E ≅ Hom(π₁G, π₁G), which is
    U(1) only.
  - Cited (Layer 2, decision 2): "the shape of a closed manifold is its homotopy type"
    (`ClosedManifoldShape`, card 167). With it, a G whose manifold is the 3-sphere enters
    silently. The card records that the hypothesis implies results open in plain HoTT (S³
    deloops).
  - The Stage 6 port (moved from Steps 1 and 3): the choice-free theorems (unit, residual, split
    idempotent) in Agda over the Agda hexagon record (card 168). P1 Rem no-curvature-detection
    becomes specified (c).
  - Not reached: SU(2) as a crisp quaternion group; P3 Thm 3.5, 4.1, 4.6 and Cor 4.8 at a second
    level; E ≅ Hom(π₁G, π₁G) beyond U(1); Prop stability-mechanism beyond U(1). Recorded in the
    Roadmap.
  - Counts: 109 counted (77 Lean, 32 Agda), 31 specified, 4 out of reach, 8 pending, 2 not
    targets, 6 cited rows.

- **Changes with Step 3** (spectra, L-S).
  - P1 eq. (u1-shape) is proved as stated: ΠÊ_ω ≃ Σ²Hℤ as spectra (card 163). It moves from the
    restricted to the as-stated column.
  - Specified: P1 Def being-becoming (card 162), with "these are abelian groups" proved
    generically (card 160).
  - New layer: Ω-spectra, Hℤ, shifts (card 160); ♭ and ʃ on spectra (card 161).
  - The P1 §2.3 hexagon row now holds at every level of Ê_U(1) (card 163). It stays restricted:
    there is no spectrification, so fiber = cofiber is not proved.
  - P1 §3.1.2's closed-manifold clause (moved from Step 1) is proved conditional on `DeRham` and
    on [My] §3.3's identification (`GaugeFixingLink`, cited; card 164). It stays a cited row.
  - Reassigned: Rem left-corner-real to Step 5 (it needs higher Deligne objects; Ê's deloopings
    reach degree 2 only); Rem no-curvature-detection and the Stage 6 port to Step 4 (the
    class-level hexagon, instantiated once for general G).
  - Counts: 107 counted (77 Lean, 30 Agda), 30 specified, 4 out of reach, 11 pending, 2 not
    targets, 5 cited rows.

- **Changes with Step 2** (the tower internally, L-T).
  - Specified: P1 Def mech-obs-gen (card 155) and P3 Def forward-arrow (card 159) leave "Pending".
  - P1 Prop mu-eta (card 157) is restated internally, with a non-invertible relational cell as
    non-vacuity. It stays specified: its proof in P1 is by definition.
  - The counted row P1 §2.3.1 (intrinsic cell) gains "It is an equivalence precisely when c_ω is"
    for every map of classifiers (card 156). It stays restricted until general G (Step 4).
  - The Lean rows of cards 10–14 (§2.1, §2.2, §2.4.3, eq. (laxator), Rem 2.1.1) get internal forms
    (card 158). There, slices are families, pullback coherence holds on the nose, and the
    obstruction of Rem 2.1.1 is computed. Their classes are unchanged.
  - Counts: 107 counted (77 Lean, 30 Agda), 29 specified, 4 out of reach, 12 pending, 2 not
    targets, 5 cited rows.

- **Changes with Step 1** (cleanup without a new layer).
  - Counted: P1 Rem flat-vs-charge (card 151), P1 Rem no-strict-adjunction (card 153), P2 Rems on
    ∂_□ and C²(HDA) (card 152), P3 Rem compactification-halting (card 150).
  - Specified: P3 Def inhabited (card 149), P2 Def complex-B (card 154).
  - Updated: card 139 (ghost-number grading), card 143 (q surjective; corner ≃∙ K(♭ℝ,2)).
  - Counts: 107 counted (77 Lean, 30 Agda), 27 specified, 4 out of reach, 14 pending, 2 not
    targets, 5 cited rows.

- **Changes with Step 0** (remark audit, `RemarkAudit.md`).
  - The 61 remarks of P1–P3 are classified: 43 carry an author's claim (30 covered by existing
    rows, 13 pending), 18 are only definition, cited, interpretive or metatheoretic.
  - New section "Pending": 8 definitions without a row (P1 Def mech-obs-gen, Def being-becoming;
    P2 Defs preFA, FA, lcFA, complex-B; P3 Defs inhabited, forward-arrow; Def FA was found in
    addition to the survey's 8) and the 13 pending remark claims, each with its step.
  - New section "Not targets": P1 §3.2.1 (interpretive; it left the cited-hypothesis rows) and
    P3 §6 (metatheoretic; it left the out-of-reach list).
  - P1 Principle "Boundary Realization" is recorded as a framework axiom (specified).
  - Counts: P1 14 specified; P3 0 out of reach; totals 103 counted, 25 specified, 4 out of
    reach, 21 pending, 2 not targets, 5 cited rows.

- **Changes with Stage 26** (reclassification, Stage 26 review).
  - Theorems of others restated in the papers are cited theorems, not targets: P2 Thm "Lurie" and
    Thm "Cubical Dold–Kan" leave the out-of-reach list for a new section "Cited theorems restated
    in P1–P3" (not counted).
  - P3 Prop 5.3(iii), second sentence ("Consequently the Cobordism Hypothesis does not determine
    the CTQFT functor …") is proved as stated (card 148), with the CH cited; it leaves the
    out-of-reach list. P3: 21 counted (9 Lean, 12 Agda), 1 out of reach.
  - Totals: 103 counted (75 Lean, 28 Agda), 24 specified, 5 out of reach (P1 1, P2 3, P3 1); cited
    rows: P1 4 (hypotheses), P2 2 (cited theorems).

- **Changes with Stage 25** (Deferred items (4) and (8); Stage 24 survey).
  - (4a): the U(1) clause of P1 §3.1.2 is split off the de Rham row and counted, restricted, in
    Cubical Agda (card 143). It is proved without the de Rham hypothesis. The closed-manifold clause
    stays a cited-hypothesis row.
  - (8a): P1 Cors "Emergence of the BRST Operator", "Emergence of the Ghost Field" and "The Russian
    Formula" leave the out-of-reach list for counted, restricted Lean rows (cards 144–146): the CE
    differential of the local Atiyah algebroid's isotropy acting on the connection data, with odd
    ghosts. The BRST laws s b = dϖ, s ϖ = 0 are computed from d̂, not assumed.
  - (8b): P1 Thm 5.1 leaves the out-of-reach list for a cited-dependent row, not counted (card 147):
    the patching computation f_i − f_j = i_v d ln g_ij is proved, and L_{g_ij} is exactly the set of
    compatible families; the identification of 𝔏𝔦𝔢(Aut 𝒪) with local pairs (v, f_i) is cited
    (Atiyah 1957, recorded in `Cited.agda`).
  - Counts: P1 38 counted (23 Lean, 15 Agda), 13 specified, 1 out of reach (Lem compactness
    (i)–(ii)). Totals: 102 counted (74 Lean, 28 Agda), 24 specified, 8 out of reach; 4
    cited-hypothesis rows.

- **Changes with Stage 23.** P3 Rem 6.3 (completeness of the causal syntax) is counted, in its
  1-categorical form, in Cubical Agda (card 142). P3: 20 counted (8 Lean, 12 Agda). Totals: 98
  counted (71 Lean, 27 Agda), 24 specified, 12 out of reach. **Paper finding**
  (card 127): P3 Rem 6.1, "The inverse 2-cell is not given for free, which would require dHoTT or a
  change of axioms". Resolved in the text of 2 December, which adopts card 127's rewording.

- **Changes with Stage 21** (Grassmann-odd ghosts, Deferred item 11).
  - Counts:
    - P1: 34 counted, 13 specified, 5 out of reach;
    - P2: 44 counted, 6 specified, 5 out of reach;
    - P3: 19 counted, 5 specified, 2 out of reach.

    Totals: 97 counted (71 Lean, 26 Agda), 24 specified, 12 out of reach.
  - P2's "master equation ⇔ Q_BV² = 0" left the out-of-reach table for a counted row (cards
    137–139); card 42's `master_equation` stays (c).
  - P2's "L∞-relations of the structure extending ℓ₁" left the out-of-reach table for a counted row
    (cards 140, 141).
  - **Paper finding, awaiting the author** (card 141): P2 §sec:sdr-lift's field sector
    Ω⁰_red ⊗ 𝔤 is not closed under the ghost bracket for non-abelian 𝔤; the formalization uses based
    ghosts (Stage 21 decision).

## P3 — Causal Topological Quantum Field Theory (§5)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P3 Def 5.1 | Bord^dir_1: objects are finite sets of points x^{⊗n}; a morphism is a bijection of the points with a path length for each; composition composes bijections and adds lengths; ⊗ is disjoint union; the symmetry is the block swap. | `BordDir`, `BordDir.Hom`, `BordDir.instMonoidalCategory`, `BordDir.instSymmetricCategory` — `Bord/Basic.lean`, `Bord/Monoidal.lean`; `BordDir.x`, `BordDir.f`, `BordDir.xPow`, `BordDir.xPow_eq` — `Bord/Theorems.lean` | [0](../cards/00-definition-BordDir.md) | Skeletal presentation: one object ⟨n⟩ for each n (equivalent to finite sets of points). | (b) |
| P3 Prop 5.3(i), first clause | End(x) ≅ (ℕ, +, 0) as monoids, with fᵏ ↦ k. | `BordDir.endEquiv`, `BordDir.endEquiv_f_pow`, `BordDir.end_x_eq_f_pow` — `Bord/Theorems.lean` | [1](../cards/01-End-x-is-N.md) | (ℕ, +, 0) appears as Mathlib's `Multiplicative ℕ`. | (a) as stated |
| P3 Prop 5.3(i), second half | The syntax category 𝒟 is monoidally equivalent to End(x) viewed as a discrete monoidal category, with x^{⊗n} ↦ fⁿ and ⊗ ↦ composition. | `Syntax`, `EndDisc`, `syntaxEquiv`, `syntaxEquiv_functor_obj`, `syntaxEquiv_functor_monoidal`, `syntaxEquiv_inverse_monoidal`, `syntaxEquiv_isMonoidal`, `EndDisc.tensorObj_asHom` — `Bord/Syntax.lean` | [6](../cards/06-syntax-category.md) | 𝒟 is the discrete category itself (not its nerve); its objects are the numbers n. | (a) as stated |
| P3 Prop 5.3 (⊗ of 𝒟 is composition), applied to runs | The length of a composite run is the ⊗ of the lengths in 𝒟, i.e. the composite path in Bord^dir_1. | `runLength`, `runLength_comp`, `runLength_comp_bord` — `Generative/Runs.lean` | [11](../cards/11-runs-indices.md) | Lengths are equalities of objects of the discrete category 𝒟. | (c) |
| P3 Prop 5.3(ii); Cor 5.5(i) | f has no inverse, and End(x) is not a group. | `BordDir.f_not_isIso`, `BordDir.isUnit_end_x_iff`, `BordDir.end_x_not_group` — `Bord/Theorems.lean` | [2](../cards/02-f-not-invertible.md) | "Not a group" means no group structure with the same underlying monoid. | (a) as stated |
| P3 Prop 5.3(iii) | Hom(x^{⊗m}, x^{⊗n}) is empty when m ≠ n. | `BordDir.isEmpty_hom_xPow`, `BordDir.isEmpty_hom_of_ne` — `Bord/Theorems.lean` | [3](../cards/03-no-duals.md) | Proved by counting points, not by the causal-geometry argument. | (c) |
| P3 Cor 5.5(iii) | Hom(𝟙, y ⊗ x) is empty for every y, so there is no coevaluation and x has no left or right dual. | `BordDir.isEmpty_hom_unit_tensor_x`, `BordDir.isEmpty_hom_unit_x_tensor`, `BordDir.isEmpty_exactPairing_left`, `BordDir.isEmpty_exactPairing_right`, `BordDir.isEmpty_hasLeftDual_x`, `BordDir.isEmpty_hasRightDual_x` — `Bord/Theorems.lean` | [3](../cards/03-no-duals.md) | "Dual" is Mathlib's `ExactPairing`; both left and right duals are excluded. | (a) as stated |
| P3 Prop 5.3(iii), second sentence | "Consequently the Cobordism Hypothesis does not determine the CTQFT functor $Z_{\mathrm{CTQFT}}\colon\mathrm{Bord}_1^{\mathrm{dir}}\to\mathcal{C}$, which is accordingly not a fully extended theory." Both halves of the CH's conclusion fail for Bord^dir_1: x is not dualizable, and some strong symmetric monoidal Z sends x to a non-dualizable object (Bool in (Type, ×)). | `Dualizable`, `CHClassifies`, `subsingleton_of_exactPairing`, `not_dualizable_of_nontrivial`, `BordDir.x_not_dualizable`, `BordDir.exists_Z_not_dualizable`, `BordDir.ch_does_not_determine`, `BordDir.ch_does_not_determine'` — `Bord/CobordismHypothesis.lean` | [148](../cards/148-cobordism-hypothesis.md) | **Restricted** (1-categorical; was "as stated" before the audit of 82a1779): `BordDir` is a 1-category and `CHClassifies` is a 1-categorical form of the CH's conclusion (`Dualizable x ∧ ∀ Z, Dualizable (Z x)`), not Lurie's (∞,n)-categorical statement on framed bordisms. The CH (Lurie 2009) is cited: it enters only as the form of its conclusion; its truth is not used. For n = 1, fully dualizable = dualizable. | (a) restricted |
| P3 Cor 5.5(ii) | There is no closed causal curve: End(𝟙) is the identity alone, and nothing creates points from, or annihilates them into, the empty set. | `BordDir.end_unit_eq_id`, `BordDir.isEmpty_hom_unit_xPow`, `BordDir.isEmpty_hom_xPow_unit` — `Bord/ClosedCurves.lean` | [7](../cards/07-no-closed-curves.md) | Immediate from the combinatorial definition, which has no components without endpoints. | (c) |
| P3 Cor 5.5(iv) | Bord^dir_1 carries a dagger with f† = f and σ† = σ⁻¹, and every dagger fixes f (and each fⁿ). | `DaggerStructure`, `BordDir.dagger`, `BordDir.dagger_f`, `BordDir.dagger_perm`, `BordDir.dagger_tensor`, `BordDir.dagger_braiding`, `BordDir.endDagger_f`, `DaggerStructure.dag_f`, `DaggerStructure.dag_f_pow` — `Bord/Dagger.lean` | [8](../cards/08-dagger.md) | Stated geometrically (orientation reversal of bordisms); the Lean states its combinatorial content, that every dagger fixes f. | (a) restricted |
| P3 Prop 5.4; Cor 5.6, first sentence | Bord^dir_1 is free: evaluation at (x, f) is an equivalence between strong symmetric monoidal functors Bord^dir_1 → 𝒞 and pairs (X, e : X → X). Each pair extends, uniquely up to monoidal isomorphism compatible with the given F(x) ≅ X. | `StrongSymFun`, `EndoPair`, `ev`, `ev_isEquivalence`, `freenessEquivalence`, `extension_unique_at_x` — `Free/Equivalence.lean`; `extension_exists`, `extension_unique`, `extensions_iso` — `Free/Theorem4.lean`; hom-sets End(x^{⊗n}) ≅ ℕ ≀ Sₙ: `Wreath`, `endWreath`, `endWreathPow`, `FreeSym.gen`, `FreeSym.end_decomp`, `FreeSym.end_decomp_unique` — `Bord/Wreath.lean` | [4](../cards/04-freeness.md), [101](../cards/101-wreath-product.md) | Z(x) is 𝟙 ⊗ X, so existence and compatibility with j go through the left unitor. The wreath law is (a, σ)(b, τ) = (b + a ∘ τ, στ), for Mathlib's End convention. 2 Dec: the CTQFT is "$Z\colon\mathrm{Bord}_1^{\mathrm{dir}}\to(\infty\mathrm{Grpd},\times)$"; the Lean target 𝒞 is any symmetric monoidal 1-category, so (∞Grpd, ×) enters through its homotopy category or a 1-truncation; the freeness is proved in that 1-categorical form only, so the row is **restricted** (was "as stated" before the audit of 82a1779). | (a) restricted |
| P3 Cor 5.6, eq. (automaton) | For every such functor Z, Z(fⁿ) = Z(f)ⁿ. | `BordDir.map_f_pow` — `Bord/Theorems.lean` | [5](../cards/05-Z-f-pow.md) | Holds for every functor, not only strong symmetric monoidal ones. | (c) |

## P1 — the generative functor, runs, classifiers and the tower

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P1 §2.1 (definition of 𝒟) | The syntax category 𝒟 has objects x^{⊗n}, only identity morphisms, and ⊗ given by addition. | `Syntax`, `Syntax.tensorObj_as`, `Syntax.tensorUnit_as` — `Bord/Syntax.lean` | [6](../cards/06-syntax-category.md) | The Lean definition is the discrete monoidal category itself (objects ↔ ℕ, ⊗ = +), not its nerve. | (b) definition |
| P1 §2.1 (Λ) | Λ : 𝒟 → V sends x^{⊗n} to 𝔻ⁿ, is strong monoidal, and is fixed by its value Λ(x) = 𝔻. | `Lambda`, `Lambda_obj`, `Lambda.monoidal`, `Lambda_one`, `lambda_exists`, `lambdaIso`, `lambda_unique` — `Generative/Lambda.lean`; tensor powers `FreeSym.T`, `FreeSym.μ` — `Free/TensorPow.lean` | [9](../cards/09-lambda.md) | **Restricted** (since the audit of 82a1779): P1 models Λ as a map of ∞-operads over Assoc^⊗ with Fun^⊗(𝒟, 𝒱) ≃ 𝒱; the Lean works in an ordinary monoidal 1-category V, with D any object, and proves uniqueness up to monoidal isomorphism (not compatibility with the unit isomorphism Λ(1) ≅ D). Λ(n) = D^{⊗n}, and Λ(1) ≅ D via the left unitor. | (a) restricted |
| P1 §2.1 (the input) | Each step is a map from the formal disk into a classifier; such a map is a point of the functor of maps out of 𝔻 (Yoneda). | `StepSpec`, `StepSpec.ofRule`, `hom_eq_coyoneda_obj`, `stepSpecEquivElements`, `stepMapEquivNatTrans` — `Generative/Step.lean` | [10](../cards/10-step-input.md) | `StepSpec` lets each step land in any object; landing in the active classifier is `CompatibleSteps` (card 12). Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |
| P1 §2.1 (each step lands in the classifier active at that step) | The input chooses, at each step, a map from 𝔻 into the classifier in force at that step. | `active`, `active_eq`, `CompatibleSteps`, `CompatibleSteps.toStepSpec`, `StepSpec.toCompatibleSteps` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | Compatibility is data (a chosen map), not an equality of objects. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |
| P1 §2.1 (runs and indices) | A run from step k to step l has as index the word of classifiers entering at steps k+1, …, l, and a run followed by a run has the concatenated index. | `word`, `word_trans`, `runIndex`, `runIndex_comp`, `indexFunctor` — `Generative/Runs.lean` | [11](../cards/11-runs-indices.md) | The index functor lands in the reversed free monoid (Mathlib's composition order); state 0 is the base, and `entry 0` is never read. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (c) |
| P1 eq. (laxator); P1 Def 2.4 | The classifier of a word is the product of its letters, and the comparison μ from the product of two classifiers to the classifier of the concatenation is an equivalence. | `clsList`, `clsMu`, `cls`, `cls.monoidal`, `cls_μ`, `cls_μ_isIso` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | "Equivalence" becomes "isomorphism" (a 1-category); cartesianness is not used in the proofs. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |
| P1 Rem 2.1.1; P1 §2.4.3 | An obstruction at step k forces a classifier to enter at step k+1, and classifiers may also enter silently. | `Valid` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | A definition only: the obstruction is an arbitrary predicate and is not computed. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |
| P1 §2.4.3 (tower map) | The projection onto the classifier reached is the tower map. | `towerStep`, `tower`, `towerMap`, `towerMap_succ`, `towerMap_refl`, `towerMap_comp`, `towerMap_eq_proj` — `Tower/TowerMaps.lean` | [13](../cards/13-tower-maps.md) | Defined step by step and identified with the projection ∏word(0,l) → ∏word(0,k) through an equality of words. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |
| P1 §2.2 (the tower of slices) | The slices 𝓔_dSt ← 𝓔_{ω₁} ← ⋯ along the tower, with composition along each tower map left adjoint to pullback, and composition isomorphisms. | `slice`, `sliceProj`, `slicePullback`, `sliceAdj`, `sliceProjRefl`, `slicePullbackRefl`, `sliceProjComp`, `slicePullbackComp`, `sliceProjComp_assoc`, `sliceProjComp_id_left`, `sliceProjComp_id_right` — `Tower/Slices.lean` | [14](../cards/14-tower-of-slices.md) | Slices of V, not of a topos; coherence is proved for composition but not for pullback. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |
| P1 §2.4.3 (iterated slice) | 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′, where A′ is the new classifier over the old one. | `nextLevel`, `sliceSuccEquiv` — `Tower/Slices.lean` | [14](../cards/14-tower-of-slices.md) | Mathlib's iterated-slice equivalence, applied to the slices of V. Internal form (Agda, slices as families): [card 158](../agda/cards/158-tower-internal.md), Step 2. | (b) |

## P1 §4 — the U(1) level on the pass graph C_N (Stage 3)

P1 (text of 2 December): "The minimal combinatorial space that carries a winding number~$n$ is the
\emph{directed cycle graph}~$C_{N}$, $N\geq2$". The Lean files take `N` with `[NeZero N]`, that
is N ≥ 1, so every row below covers the paper's N ≥ 2. At N = 1, outside the paper's range, the
incidence is set to 0 (`incidence_apply_of_two_le` needs 2 ≤ N), so eq. (incidence-CN) is stated
for N ≥ 2 only (audit of 82a1779; the earlier text said "no contradiction" without this caveat).

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P1 §4.1 | π₁(U(1)) ≅ ℤ through the cover ℝ → U(1): decode n to the n-fold loop, encode reads the winding off the cover, encode ∘ decode = id. | `encode`, `decode`, `encode_eq_lift`, `encode_decode`, `decode_encode`, `fundamentalGroupEquiv` — `U1/Circle.lean` | [31](../cards/31-circle-fundamental-group.md) | Classical covering-space proof from Mathlib, not HoTT encode–decode; U(1) = ℝ/2πℤ; stated on π₁. | (c) Mathlib restatement |
| P1 §4.3, eq. (incidence-CN), (LCN), (LCN-explicit) | d has (dφ)_j = φ_{j+1} − φ_j; Δ₀ = dᵀd = 2I − Adj with (Δ₀φ)_j = 2φ_j − φ_{j−1} − φ_{j+1}. | `incidence`, `incidence_mulVec`, `lap0`, `lap0_mulVec`, `lap0_eq_two_sub_adjacency`, `lap1`, `lap1_eq_lap0` — `U1/PassGraph.lean` | [16](../cards/16-pass-graph.md) | d defined as [k=j+1] − [k=j] (case form for N ≥ 2; 0 at N = 1); any commutative ring. | (a) as stated |
| P1 §4.3, eq. (LCN-eigenvalues); §4.7; §4.8 eq. (kinetic-spectrum) | Δ₀ψ_k = 4 sin²(πk/N)ψ_k with ψ_k orthonormal; the spectrum is exactly these values, real, in [0, 4]. | `psi`, `eigenvalue`, `lap0_psi`, `herm_psi`, `herm_psi_fin`, `sum_psi`, `fourier_inversion`, `lap0_eigenvalue_iff`, `lap0_eigenvalue_real_bounds` — `U1/Spectrum.lean` | [19](../cards/19-spectrum.md) | Full spectrum proved via an orthonormal eigenbasis; integer mode index. | (a) as stated |
| P1 §4.8, eq. (continuum-limit-spectrum) | (N/2π)²·4 sin²(πk/N) → k² for fixed k. | `tendsto_eigenvalue_rescaled` — `U1/Spectrum.lean` | [20](../cards/20-continuum-limit.md) | Restricted (only part of the statement, since the audit of 98034d8; was "as stated"): the equation's limit is proved as stated, for every k ∈ ℤ; the same sentence's "recovering the spectrum {k² \| k ∈ ℤ} of the Hodge Laplacian −d²/dθ² on the circle, with multiplicity two" is not formalized (no Hodge Laplacian on S¹ in the Lean). §4.3's strong resolvent convergence of the operator is a separate sentence, without a row, and not formalized. | (a) restricted |
| P1 §4.4, eq. (DEC-action) | S_DEC[φ] = ½Σ(φ_{j+1} − φ_j)² = ½φᵀΔ₀φ, and S[A⁽ⁿ⁾ + i dφ] = ½‖A⁽ⁿ⁾‖² + S_DEC[φ]. | `actionDEC`, `action`, `sum_sq_eq_lap0`, `actionDEC_eq`, `action_harmonic_add_exact`, `action_windingConn_add_exact` — `U1/Action.lean` | [21](../cards/21-dec-action.md) | Connections recorded by their real coefficient (A = i a); cross term vanishes for every harmonic h. | (a) as stated |
| P1 §4.8, Lem pairing (ii) | S[A⁽ⁿ⁾] = 2π²n²/N = ½Na²n². | `action_windingConn`, `action_windingConn_lattice`, `backgroundField_action` — `U1/Action.lean`, `U1/Gauge.lean` | [22](../cards/22-pairing-action.md) | None beyond the real-coefficient convention. | (a) as stated |
| P1 §4.4, eq. (flat-connection-CN), (holonomy), (background-field) | φ⁽ⁿ⁾_j = 2πnj/N on 0..N has increments A⁽ⁿ⁾ and total 2πn; Hol(A⁽ⁿ⁾) = 1. | `windingConn` — `U1/Action.lean`; `backgroundField`, `backgroundField_increment`, `backgroundField_last_sub_zero`, `hol`, `hol_windingConn` — `U1/Gauge.lean` | [23](../cards/23-background-holonomy.md) | U(1) is Mathlib's `Circle`. | (a) as stated |
| P1 Lem large-gauge-charge (at X = C_N) | The lifted gauge group modulo the small ones is ℤ, by the winding. | `gaugeQuotientEquiv`, `gaugeQuotientEquiv_thetaHom` — `U1/Gauge.lean` | [24](../cards/24-winding-complete.md) | Only at X = C_N; the general π₀(Gau(P)) ≅ H¹(ΠX; ℤ) is out of reach. | (a) restricted |
| P1 §4.8, Lem pairing (i) | g⁽ᵐ⁾ = e^{iθ⁽ᵐ⁾} = √N ψ_m, depending on m only mod N, faithful on \|m\| < N/2. | `gM`, `gM_eq_sqrt_mul_psi`, `gM_eq_iff`, `gM_injective_of_abs_lt` — `U1/Gauge.lean` | [29](../cards/29-pairing-gauge-mode.md) | Stronger: g⁽ᵐ⁾ = g⁽ᵐ'⁾ iff m ≡ m' mod N. | (a) as stated |

## P2 §6.2–6.3 — Hodge theory and large gauge on C_N (Stage 3)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P2 §6.2 (ℋ⁰, ℋ¹ on C_N) | ker d and ker dᵀ are the constants; b₀ = b₁ = 1. | `incidence_mulVec_eq_zero_iff`, `incidence_transpose_mulVec_eq_zero_iff`, `finrank_ker_incidence`, `finrank_ker_incidence_transpose`, `finrank_cokernel_incidence` — `U1/Hodge.lean` | [17](../cards/17-cohomology.md) | b₁ stated as dim Ω¹/im d and as dim ker dᵀ. | (a) as stated |
| P2 §6.2 (pr_ℋ¹), P1 §4.4 | Ω¹ = im d ⊕ ker dᵀ orthogonally; the harmonic part is the mean (Coulomb gauge). | `isCompl_range_ker`, `exact_iff_orthogonal_harmonic`, `harmonicProj`, `hodge_decomposition` — `U1/Hodge.lean` | [18](../cards/18-hodge-decomposition.md) | Projection given explicitly by the mean. | (a) as stated |
| P2 Def 6.9, Prop 6.10 | Lifted gauge transformations, w(θ) = (θ_N − θ_0)/2π; w is a surjective homomorphism and 𝒢/𝒢_small ≅ ℤ. | `gaugeGroup`, `winding`, `winding_eq_div`, `windingHom`, `windingHom_surjective`, `sub_mem_small_iff`, `gaugeQuotientEquiv` — `U1/Gauge.lean` | [24](../cards/24-winding-complete.md) | Remarks on edgewise-affine maps and π₀Map(S¹, U(1)) not formalized. Cohesive form in Agda, with R for ℝ, as lifts along BR → BU(1) and the winding read off them: card 210, listed under r129. | (a) as stated |
| P2 Prop 6.11 | θ preserves harmonic connections iff θ_j = θ_0 + jδ; then δ = 2πw/N and θ·A(t) = A(t + 2πw/N); m ↦ θ⁽ᵐ⁾ splits w. | `harmonic_preserving_iff`, `harmonic_preserving_delta`, `harmonic_preserving_act`, `thetaHom`, `thetaHom_injective`, `windingHom_comp_thetaHom` — `U1/Gauge.lean` | [26](../cards/26-harmonic-preserving.md) | None of substance. | (a) as stated |
| P2 Prop 6.12 | Hol(A(t)) = e^{iNt}, invariant under every gauge transformation. | `hol_const`, `hol_gaugeAct`, `harmonicProj_gaugeAct` — `U1/Gauge.lean` | [23](../cards/23-background-holonomy.md), [25](../cards/25-holonomy-invariant.md) | Extra: the harmonic part shifts by A⁽ʷ⁽θ⁾⁾. | (a) as stated |
| P2 Thm 6.13 | 0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1 is exact and is the covering sequence under τ = Nt/2π. | `large_gauge_exact`, `holHom_covering`, `tau_sectorHom`, `hol_eq_one_iff_windingConn` — `U1/Gauge.lean` | [27](../cards/27-large-gauge-exact.md) | ℋ¹⊗𝔲(1) identified with ℝ; U(1) written additively. | (a) as stated |
| P2 Cor 6.14 | ℋ¹⊗𝔲(1) modulo {θ⁽ᵐ⁾} is U(1); the orbit of A⁽⁰⁾ is ker Hol. | `harmonicQuotientEquiv`, `same_orbit_iff_hol`, `orbit_zero_iff`, `flatModuliEquiv` — `U1/Gauge.lean` | [28](../cards/28-discretization.md) | π₁(C_N) ≅ ℤ for the graph not formalized. | (a) restricted |

## P2 §2 and §6.1–6.6 — the SDR and the DEC-level BV complex (Stage 4)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P2 Def "Strong Deformation Retract", eqs. (SDR1)–(SDR3) | Chain maps i, p and a degree −1 map K with p i = id, id − i p = ∂K + K∂, K i = p K = K K = 0. | `SDR`, `Grading`, `Grading.HasDegree`, `SDR.IsGraded` — `SDR/Basic.lean`; on Mathlib's homological complexes (Step 6): `SDRC`, `SDRC.toHomotopyEquiv`, `SDRC.refl` — `SDR/Homological.lean` | [32](../cards/32-sdr-definition.md), [170](../cards/170-sdr-homological.md) | Card 32: total modules with a separate grading. Since Step 6 also stated on `HomologicalComplex V c` with a Mathlib `Homotopy` (card 170), which removes the modelling gap of the definition; P2's instances are still on total modules. | (b) |
| P2 §6.2 (sec:dec-disc-hodge) | d, d* = dᵀ, Δ₀ = d*d, Δ₁ = dd*, ℋ⁰, ℋ¹, the projections, Ω⁰_red = im d* = (ℋ⁰)^⊥. | `FinGraph`, `FinGraph.d`, `d_apply`, `dstar`, `dstar_eq_transpose`, `dstar_apply`, `lap0`, `lap1`, `H0`, `H1`, `pr0`, `pr1`, `Omega0red`, `Omega0red_eq_orthogonal`, `Omega0red_eq_ker_pr0`, `cycle`, `cycle_incidence` — `SDR/Graph.lean` | [33](../cards/33-discrete-hodge.md) | d* defined as the adjoint and proved to be the transpose; Euclidean cochain spaces. | (a) as stated |
| P2 Lem "Finite Green's Operators" | G₀, G₁ well defined, symmetric, G₀Δ₀ = Δ₀G₀ = id − pr_ℋ⁰, likewise G₁. | `green`, `green_lap`, `lap_green`, `green_isSymmetric` — `SDR/Green.lean`; `G0_lap0`, `lap0_G0`, `G1_lap1`, `lap1_G1`, `G0_isSymmetric`, `G1_isSymmetric`, `lap0_add_pr0_bijective` — `SDR/Graph.lean` | [34](../cards/34-green-operators.md) | Proved for any T : X → Y; invertibility by injectivity, not the spectral theorem. | (a) as stated |
| P2 Lem "Commutation" | dG₀ = G₁d and d*G₁ = G₀d*. | `T_green`, `adjoint_green` — `SDR/Green.lean`; `FinGraph.d_G0`, `FinGraph.dstar_G1` — `SDR/Graph.lean` | [35](../cards/35-commutation.md) | Different proof (intertwining Δ + pr). | (a) as stated |
| P2 Prop "Vanishing of the Curvature Sector on a Graph" | Ω²(𝒢) = 0, so d*d on Ω¹ through Ω² vanishes. | `FinGraph.Omega2`, `FinGraph.curvature_vanishes` — `SDR/Graph.lean` | [36](../cards/36-curvature-vanishes.md) | Trivial: no 2-cells. | (c) |
| P2 eq. (bv-complex), (Qbv), Prop "Nilpotency" | A^BV = Ω⁰_red ⊕ Ω¹ ⊕ Ω¹ ⊕ Ω⁰_red, Q_BV = (0, dc, 0, d*A‡), Q_BV² = 0; B^BV = ℋ¹ ⊕ ℋ¹. | `TwoTermRetract`, `TwoTermRetract.QBV`, `QBV_sq`, `gradingBV`, `gradingBBV` — `SDR/TwoTerm.lean`; `hodgeRetract`, `dRed_adjoint_apply`, `hodge_QBV` — `SDR/Graph.lean` | [37](../cards/37-bv-complex.md) | Stated for abstract two-term retracts, then specialized. | (a) as stated |
| P2 Prop "Cohomology" | H⁻¹ = H² = 0, H⁰ ≅ H¹ ≅ ℋ¹. | `ker_d`, `H0Equiv`, `ker_adjd`, `H2_subsingleton`, `QBV_degree_components` — `SDR/TwoTerm.lean`; `range_dRed`, `hodge_cohomology` — `SDR/Graph.lean` | [38](../cards/38-bv-cohomology.md) | Cohomology computed degree by degree. | (a) as stated |
| P2 Def "complex A" (gauge fixing), Rem "Consistency" | [Q_BV, Q^GF] = (Δ₀, Δ₁, Δ₁, Δ₀) and K^BV = G ∘ Q^GF. | `QGF`, `QBV_QGF_anticomm` — `SDR/TwoTerm.lean`; `hodge_QBV_QGF`, `greenBV`, `homotBV_eq_green_QGF` — `SDR/Graph.lean` | [39](../cards/39-gauge-fixing-laplacian.md) | None of substance. | (a) as stated |
| P2 Defs incl-i, proj-p, homotopy-K, eq. (extended-sdr-data), Thm "Antifield-Doubled DEC-Level SDR" | (A^BV, B^BV, i^BV, p^BV, K^BV) is an SDR; the case A‡ = c‡ = 0 is the un-doubled SDR. | `sdrBV`, `sdr`, `sdrBV_isGraded`, `sdr_isGraded`, `restrictBV`, `restrict_Q`, `restrict_homot`, `projBV_restrict`, `inclBV_zero` — `SDR/TwoTerm.lean`; `hodge_homotBV`, `KHodge_adjoint_apply` — `SDR/Graph.lean` | [40](../cards/40-hodge-sdr.md) | Proved once for abstract data; K‡ = transpose of K, shown to be dG₀. | (a) as stated |
| P2 §6.5 (forward homotopy) | With based ghosts, (KA)_j = Σ_{i<j}(A_i − Ā) gives an SDR (and a doubled one); it is causal; on A⁽ⁿ⁾ + dφ it returns φ_j − φ_0. 2 Dec: "There the antifield component of $Q_{BV}$ is the transpose of $d$ on the based ghosts, which is $d^*A^\ddagger$ with its $v_0$ entry removed. It respects the pass order: $(KA)_j$ depends only on the edges before $j$ and on the mean $\bar A$". | `based`, `fwdK`, `fwdK_apply`, `cycle_pr1`, `d_fwdK`, `fwdK_d`, `fwdK_harm`, `fwdRetract`, `fwdSDR`, `fwdSDRBV`, `fwd_adjd_apply`, `fwdK_causal`, `fwdK_windingConn_add_d`, `bwdVal`, `fwdK_transpose`, `fwdKt_backward` — `SDR/Forward.lean` | [41](../cards/41-forward-propagator.md) | The antifield formula is now the paper's own (`fwd_adjd_apply`). The transpose Kᵀ, acting on antifields, is explicit: (Kᵀc)_i = Σ_{j>i} c_j minus its mean, so it depends on the entries after i (`fwdKt_backward`); the causality sentence is about K on fields. | (a) as stated |
| P2 Prop "Q_BV is Hamiltonian" | The Hamiltonian vector field of S_BV = ⟨A‡, dc⟩ is Q_BV; {S_BV, S_BV} = 0. | `SBV`, `gradC`, `gradA`, `gradA'`, `gradC'`, `hamiltonian`, `antibracket`, `hamiltonian_SBV`, `master_equation` — `SDR/TwoTerm.lean` | [42](../cards/42-hamiltonian.md) | Partial gradients with the ghost sign by hand; no super-vector-space formalism. **Audit (Stage 17):** `master_equation` holds for every S in this even (real-vector) model, so it is (c); the content is `hamiltonian_SBV`. "{S,S} = 0 ⇔ Q² = 0" needs Grassmann ghosts (out of reach). | (a′) second row of r050, counted once there |
| P2 Prop "Q_BV is Hamiltonian", with odd ghosts: the four formulas and "equivalent to Proposition~\ref{prop:nilpotent}" | With c, A‡ odd and P2's pairing signs, s = {S_BV, −} is Q_BV exactly; for every quadratic action generating a linear Q, {S,S} = 0 ⇔ Q² = 0. | `hamiltonian_odd`, `selfBr`, `selfBr_eq_zero_iff`, `Qlin_sq_iff`, `master_iff_Qsq`, `master_equation_odd`, `sBV_sq`, `master_fails`, `wrong_ghost_sign` — `BV/AbelianMaster.lean`; `ham_sq`, `ham_sq_eq_zero`, `br_self` — `Super/Antibracket.lean`; `Oodd_anticomm`, `dθ_mul_odd`, `SDer_ext` — `Super/Functions.lean` | [137](../cards/137-super-functions.md), [138](../cards/138-antibracket.md), [139](../cards/139-master-equation.md) | Finite complex D (C_N with any ghost basis), symmetric Koszul–Tate term M (0 on a graph). Ghost-number grading since Step 1: `Ngh`, `Ngh_sBV` (s has ghost number +1) — `BV/GhostNumber.lean`. Replaces card 42's (c) `master_equation`. | (a) as stated |
| P2 Rem "Linearity of the inclusion" | i and p are linear; the harmonic projection is additive, so Def_h = 0. | `gaugeFix`, `H0Equiv_mk`, `gaugeFix_mk`, `gaugeFix_section`, `additivityDefect_eq_zero`, `starProjection_add`, `harm_add_mem` — `SDR/TwoTerm.lean` | [43](../cards/43-linearity.md) | h is defined on Ω¹ ⧸ im d. | (a) as stated |

## P2 §2.3 and §6.6–6.8, P1 Prop 2.6 — the HPL and the pass chain (Stage 5)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P2 Thm "HPL" | For an SDR and δ with (∂+δ)² = 0 and id + δK invertible, i_δ, p_δ, K_δ, ∂_B^δ form an SDR between the perturbed complexes. | `SDR.Perturbation`, `SDR.Perturbation.key`, `perturbed`, `iδ`, `pδ`, `Kδ`, `dBδ`, `iδ_inverse_form`, `pδ_eq`, `Kδ_eq`, `dBδ_eq` — `HPL/Lemma.lean` | [44](../cards/44-hpl.md) | Inverses in place of the series; Mathlib has no HPL. | (a) as stated |
| P2 Thm "HPL" (series), Rem "Smallness" | When δK is small the geometric series converge and are those inverses; each coefficient is a finite sum. | `ofNilpotent`, `ofNilpotent_iδ`, `ofNilpotent_pδ`, `ofNilpotent_Kδ`, `ofNilpotent_dBδ` — `HPL/Lemma.lean`; `geomInv`, `one_add_geomInv`, `geomInv_one_add`, `geomInv_coeff_finite`, `filteredPerturbation`, `filtered_iδ`, `filtered_pδ`, `filtered_Kδ` — `HPL/Filtration.lean` | [45](../cards/45-hpl-series.md) | Two forms of "small": nilpotent, or raising a complete filtration. | (a) as stated |
| P2 Def "The interaction filtration", Lem "The perturbation raises filtration degree" | F^m = κ^m V^κ; δ raises degree by ≥ 1, K preserves it. | `Fil`, `RaisesBy`, `ext`, `ext_raises`, `SDR.ext`, `kappa`, `kappa_mem_Fil_iff`, `kappa_ext_raises`, `filtration_raise` — `HPL/Filtration.lean` | [46](../cards/46-interaction-filtration.md) | V⟦κ⟧ as sequences; the lemma in abstract form. | (a) as stated |
| P2 Thm "The n-th pass contributes at filtration degree n" | O_{n+1} − O_n ∈ F^{n+1}; linear closed form i^{(n+1)} − i^{(n)} = (−Kδ)^{n+1} i. | `Raises1`, `PassChain.T`, `PassChain.O`, `T_sub`, `increment`, `iLin`, `iLin_closed`, `iLin_increment`, `iLin_eq_O` — `HPL/PassChain.lean`; `PassChain.pass_increment_all_orders`, `PassChain.pass_increment_fact` — `HPL/AllOrders.lean` | [47](../cards/47-pass-filtration.md), [178](../cards/178-pass-filtration-all-orders.md) | Non-linear δ with only the two estimates; since Step 10a (b) also P2's δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) itself (card 178). The 1/k! is the theorem's own formula (P2 line 1016): the coderivation extending Σ κ^{k−1}ℓ_k (eq. (delta-def)) evaluated on x. | (a) as stated |
| P2 Thm "pass-filtration", second sentence | The κ^{n+1}-coefficient of the increment is built from ℓ₂ alone. | `BilinRaises`, `Raises2`, `ell2_alone`, `cauchyKappa`, `cauchyKappa_raises` — `HPL/Ell2.lean`; `kappaPow`, `higherPart`, `higherPart_raises2`, `deltaAll`, `deltaFact`, `PassChain.ell2_alone_all_orders` — `HPL/AllOrders.lean` | [48](../cards/48-ell2-alone.md), [178](../cards/178-pass-filtration-all-orders.md) | Stated by comparison with δ₂ = B(x,x). Since Step 10a (b) the k ≥ 3 terms are constructed from multilinear ℓ_k of every arity, at P2's weights 1/k! (card 178); the tree expansion is not formalized. | (a) as stated |
| P2 Cor "Causal time is the valuation"; P3 Cor 5.6 | (ℕ, +, 0) acts by T_aⁿ, O_n = n·O₀; the automaton Z with Z(f) = T_a, Z(fⁿ) = T_aⁿ. | `passAction`, `O_eq_vadd`, `vadd_const_of_zero` — `HPL/PassChain.lean`; `automaton`, `automaton_f`, `automaton_f_pow`, `O_eq_automaton` — `HPL/Automaton.lean`; `HasOrder`, `hasOrder_iff`, `increment_coeff_ell2`, `order_eq_iff_ell2`, `order_gt_iff_ell2` — `HPL/Valuation.lean` | [49](../cards/49-valuation-automaton.md), [132](../cards/132-valuation-order.md) | The automaton lives in Type (T_a is affine). | (a) restricted |
| P2 Prop "Convergence of the intra-node chain" = P1 Prop 2.6 | (i) finiteness, (ii) Cauchy, (iii) convergence to the unique fixed point, (iv) non-attainment, (v) gauge-fixed, and "It solves the interacting Maurer--Cartan equation $Q_{\mathrm{free}}\mathcal{O}_\infty+\delta(\mathcal{O}_\infty)=0$ exactly when $a$ satisfies the transferred equation $p\,\delta(\mathcal{O}_\infty)=0$" (2 Dec), both directions; linear case i^{(n)} → i_δ. | `coeff_stable`, `cauchy`, `Olim`, `tendsto`, `Olim_fixed`, `fixed_unique`, `nonattainment`, `constant_of_zero`, `Olim_gauge_fixed`, `O_gauge_fixed`, `iLin_tendsto_iδ` — `HPL/PassChain.lean`; `Bianchi`, `p_of_fixed`, `mc_residual`, `transferred_of_mc`, `mc_of_transferred`, `Olim_mc_iff`, `Olim_mc_iff_of_closed`, `bianchi_of_linear`, `raises_neg` — `HPL/MaurerCartan.lean` | [50](../cards/50-convergence.md), [184](../cards/184-maurer-cartan-limit.md) | (i) as coefficient stabilization; convergence is κ-adic. (v) Maurer–Cartan: (⇒) uses only p i = 1, p K = 0, p a chain map; (⇐) uses the curvature identity dA(δx) = D_x(dA x + δx) with D_x raising the filtration (from the L∞ relations; non-vacuous for linear δ); the transferred equation is dB a + pδ(O_∞) = 0, the paper's form when dB a = 0 (card 184). | (a) restricted |
| P2 §6.7 (pass n finishes edge n) | With δ local and K strictly forward, O_n and O_m agree on τ ≤ n; stationary from pass N. | `AgreeLe`, `AgreeLt`, `LocalIn`, `StrictlyForward`, `Tc_forward`, `Oc_agree`, `Oc_stationary`, `DEC.fwdK_not_strictlyForward`, `DEC.fwdKc`, `DEC.fwdK_eq_fwdKc`, `DEC.fwdKc_strictlyForward`, `DEC.fwdK_forward_of_mean` — `HPL/Causality.lean` | [51](../cards/51-causality.md) | Needs K(0) = 0; the forward K is strictly forward only with Ā fixed. | (a) restricted |
| P2 Cors "Synthesis Lift = ι_int", "Analysis Projection = π_int"; Thm "SR is the Geometric HPL" | i_δ = ι_int, p_δ = π_int, (p_int 𝓕)(a) = 𝓕(i_δ a); the passes iterate T_a and converge to ι_int. | `iotaInt`, `piInt`, `Kint`, `pushforward`, `interactingSDR`, `SR_is_HPL` — `HPL/Dictionary.lean` | [52](../cards/52-dictionary.md) | Corollaries as definitions; geometric reading not formalized. | (b) definitions (the corollaries hold by definition) |
| P2 §6.6 (sec:sdr-lift) | The SDR lifts to A^{⊗m} by the telescoping identity. 9 Dec: "No replacement of $\hat K$ is needed. … That the perturbed $i_\delta$, $p_\delta$ are chain maps and $(\partial_B^\delta)^{2}=0$ does not use $\hat K^{2}=0$; the identities $p_\delta i_\delta=\id$, $\hat K i_\delta=0$ and $p_\delta\hat K=0$, and with them the side conditions of $K_\delta$, do." (2 Dec: "K ↦ K∂K secures K² = 0"; "The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use $\hat K^{2}=0$, which only $K_\delta$ requires.") | `SDR.ofNoKK`, `SDR.Sign`, `SDR.tensor`, `SDR.tensorSign`, `SignedSDR`, `SignedSDR.pow`, `SignedSDR.pow_succ_K_tmul` — `HPL/Tensor.lean`; `SDR.ConjData`, `SDR.conj`, `avg`, `avg_idem`, `SDR.Equivariant`, `SDR.avgSDR` — `HPL/SymLift.lean`; `pδ_iδ_of_noKK`, `pδ_iδ`, `pδ_iδ_ne_one`, `iδ_chain`, `pδ_chain`, `dBδ_sq`, `homotopyδ`, `K_sq_ne_zero`, `Kδ_iδ_ne_zero`, `pδ_Kδ_ne_zero`, `Kδ_sq_ne_zero` — `HPL/NoKK.lean`; `HEData`, `HEData.Perturbation.perturbed` — `HPL/HEData.lean` | [53](../cards/53-tensor-lift.md), [179](../cards/179-sym-lift.md), [185](../cards/185-perturbed-retract-without-kk.md) | Unsymmetrized, with Koszul signs. The symmetrization step (conjugating by π_m, ι_m; averaging over a finite group with \|G\| invertible) is proved in general (card 179, Step 10a (b)); the Koszul-signed S_m action, Sym^m, the product over m and the HPL on Ŝ(A[1]) are proved in the next row (card 190), coderivations on the tensor coalgebra and the K̂ ↦ K̂∂K̂ question in card 191. **Paper finding (card 185), addressed in the 9 December text:** the 2 December K̂² sentence was false for p_δ i_δ = id: without K̂² = 0, p_δ i_δ = 1 + p𝒜K̂²𝒜i, and a 6-dimensional counterexample over ℚ has p_δ i_δ = ½; the chain-map properties, (∂_B^δ)² = 0 and (SDR2) hold. The 9 December sentence says exactly this (card 185 proves both halves), and drops K̂ ↦ K̂∂K̂, which card 198 shows is never needed (K̂² = 0 and K̂∂K̂ = K̂ for P2's K̂). `SDR.ofNoKK` (the replacement) is kept as supporting. | (a′) second row of r062, counted once there |
| P2 §6.6 (sec:sdr-lift), the HPL on Ŝ(A[1]) | 9 Dec: "… $\hat S(i)$, $\hat S(p)$, $\hat K$ … form a strong deformation retract of $\hat S(A[1])$ onto $\hat S(B[1])$ \cite{LambeStasheff1987,Berglund2014}"; "Then $\hat K=D_K N^{-1}$ on the image of $\id-\hat S(ip)$ and $\hat K=0$ on the image of $\hat S(ip)$. … hence $\hat K^{2}=0$ and $\hat K\partial\hat K=\hat K$"; "$i_\delta$ and $p_\delta$ are $L_\infty$-morphisms, $\partial_B^\delta$ is the transferred $L_\infty$-structure, and $K_\delta$ is the perturbed homotopy … \cite[Thm.~1.5]{Berglund2014} applies, coefficientwise in $\varkappa$. Each coefficient is a finite computation: the component of $\delta$ extending $\ell_{k}$ lowers arity by $k-1$ and carries $\varkappa^{k-1}$, while $\hat K$, $\hat S(i)$ and $\hat S(p)$ preserve arity, so at a fixed power of $\varkappa$ only finitely many terms of the perturbation series contribute to each $\mathrm{Sym}^{m}$" (2 Dec: "after replacing $\hat K$ by $\hat K\,\partial\,\hat K$ if necessary to secure $\hat K^{2}=0$"); "Since $\partial$, $\id$ and $(ip)^{\otimes m}$ commute with the symmetric group action, conjugating by $\pi_m$ and $\iota_m$ preserves this identity"; the HPL "is applied to the lifted retract". | `kSum`, `pw`, `SDR.powDA`, `SDR.powK`, `SDR.kSum_sq`, `SDR.powSDR` — `HPL/TensorPow.lean`; `Koszul.kz`, `Koszul.kz_mul`, `Koszul.rho`, `Koszul.rho_homog`, `Koszul.kSum_rho`, `Koszul.pw_rho` — `HPL/Koszul.lean`; `SDR.pi`, `SDR.powEquivariant`, `SDR.symSDR`, `SDR.hatSDR`, `SDR.hat_KK`, `SDR.hatPerturbed` — `HPL/SymHat.lean`; `TensorPow.kSum_deconcat`, `SDR.powDA_coder`, `SDR.powK_coalg`, `KdK_eq`, `KdK_defect`, `SymCounterexample.sym2_not_coalgebra_homotopy` — `HPL/CoalgHomotopy.lean`; `TensorPow.kz_leftPerm`, `TensorPow.deconcat_rho_left`, `TensorPow.deconcat_rho_right`, `SDR.deconcat_symA`, `SDR.symCoprod`, `SDR.symCoprod_spec`, `SDR.SymCoalgHomotopy`, `SDR.symCoalgHomotopy_of_K_eq_zero`, `SymCounterexample.hatK_z3`, `SymCounterexample.not_symCoalgHomotopy` — `HPL/SymCoproduct.lean`; `SDR.numOp`, `SDR.hOp`, `SDR.DK`, `SDR.khat`, `SDR.kSum_id_u`, `SDR.khat_numOp`, `SDR.numOp_khat`, `SDR.khat_eq`, `SDR.khat_eigen`, `SDR.khat_sq`, `SDR.khat_d_khat`, `SDR.khat_homotopy`, `SDR.khat_pw_i`, `SDR.pw_p_khat`, `SDR.hatK_eq_khat`, `SDR.symSDR_K_eq_khat` — `HPL/NumberOp.lean`; `SDR.CoalgNumber`, `SDR.CoalgNumber.iδ_coalg`, `SDR.CoalgNumber.pδ_coalg`, `SDR.CoalgNumber.dBδ_coder`, `SDR.numOp_pw_i`, `SDR.pw_p_numOp`, `SDR.pw_deconcat`, `SDR.numOp_deconcat`, `SDR.DK_deconcat`, `SDR.pw_ε_DK`, `SDR.H2op_evenExt` — `HPL/CoalgTransfer.lean`; `deltaK`, `deltaK_apply`, `deltaK_raises`, `deltaK0`, `deltaK_eq_kappa`, `diag`, `InCone`, `ConeLocal`, `ConeLocal.comp`, `ConeLocal.sum`, `ConeLocal.pow`, `diag_coneLocal`, `deltaK_coneLocal`, `geomInv_coneLocal`, `gradedSDR`, `gradedPerturbation`, `hpl_coneLocal`, `hat_hpl_coneLocal`, `hpl_iδ_coeff`, `hpl_term_vanishes`, `deltaK_comp_raises`, `deltaL_raises`, `coder`, `coder_tprod`, `coder_deconcat`, `deltaL`, `gradedDeconcat`, `gradedOddExt`, `deltaL_coder`, `oddExt_smul`, `SDR.CoalgNumber.nil₂_of_smul`, `SDR.CoalgNumber.nil_of_smul`, `SDR.CoalgNumber.coder_of_smul`, `SDR.CoalgNumber.iδ_coalg_ϰ`, `SDR.CoalgNumber.pδ_coalg_ϰ`, `SDR.CoalgNumber.dBδ_coder_ϰ` — `HPL/Coefficientwise.lean` | [190](../cards/190-sym-hat-sdr.md), [191](../cards/191-coalgebra-homotopy.md), [193](../cards/193-sym-coproduct.md), [198](../cards/198-number-operator-coalgebra.md), [208](../cards/208-coefficientwise-hpl.md) | Restricted: the Koszul-signed S_m action on A^{⊗m} (a group homomorphism), Sym^m as the invariants, the SDR on Π_m Sym^m with K̂∂K̂, and the filtered HPL on it, over any field of characteristic 0; δ is any linear map raising the κ-filtration with (∂̂ + δ)² = 0. Not formalized: the arity-k coderivations of the ℓ_k on Sym (on the tensor coalgebra since card 208, below) and D² = 0 ⇔ the L∞ relations. Coderivations and coalgebra homotopies are proved on the tensor coalgebra; K∂K = K − K²∂, and P2's K̂ on Sym² is not a one-sided coalgebra homotopy (card 191). The coproduct on Sym (deconcatenation of symmetric tensors, landing in Sym^p ⊗ Sym^q) is built, and P2's K̂ fails the symmetrized condition ΔK̂ = ½(K̂ ⊗ 1 + 1 ⊗ K̂ + îp̂ε ⊗ K̂ + K̂ ⊗ îp̂)Δ on Sym³ (card 193). Observations, not false sentences: P2's 2 December "L∞-morphisms" was not derived from a coalgebra-homotopy property of K̂ in either sense; the 9 December text derives it from Berglund's Thm 1.5 with K̂ the symmetrized tensor-trick homotopy, and states K̂ = D_K N⁻¹, K̂² = 0 and K̂∂K̂ = K̂, which card 198 proves. Since card 198 it is formalized as in [`HPLCoalgebra.md`](HPLCoalgebra.md): K̂ = D_K/N on Sym^m, K̂² = 0 and K̂∂K̂ = K̂ for P2's K̂ as written (so the replacement K̂ ↦ K̂∂K̂ is never needed), every arity; i_δ, p_δ coalgebra maps and ∂_B^δ a coderivation (Props A–C), every arity, for an abstract coalgebra with a number operator whose hypotheses are proved componentwise for P2's data. Not formalized: assembling the components into one coalgebra on ⊕/Π_m Sym^m, and P2's δ (the ℓ_k coderivations), whose coderivation and local-nilpotence properties Props A–C assume. Attempted in the round of 9 December and stalled (card 198, Differences 5): on Π_m Sym^m the unshuffle coproduct does not land in the algebraic tensor product (the Pascal-matrix example), and δ at ϰ = 1 is not locally nilpotent there, so the instance needs ⊕_m or the ϰ-coefficientwise reading. **Since card 208 (round after the paper pass of 9 December):** the 9 December finiteness sentence is proved as stated on P2's retract on Π_m Sym^m (`hat_hpl_coneLocal`): with δ built from components lowering arity by k − 1 with weight ϰ^{k−1}, every output of the HPL is cone-local, i.e. at (ϰ^n, Sym^m) it depends on the n + 1 input components (n′, n + m − n′), n′ ≤ n, through the n + 1 series terms k ≤ n. P2's δ is built from a family ℓ_k on the ϰ-graded object (`deltaL`, the coderivation of each ℓ_k on the tensor coalgebra) and is an odd coderivation of the ϰ-graded deconcatenation coproduct, coefficientwise (`deltaL_coder`); card 198's nilpotence hypotheses are discharged on the ϰ-truncated object for δ = ϰ • δ' (`iδ_coalg_ϰ`, `pδ_coalg_ϰ`, `dBδ_coder_ϰ`). Still missing for Π_m Sym^m (card 208, Differences 4): a completed tensor product (CoalgNumber uses the algebraic ⊗; the coproduct lands in Π_{n,p,q}), the assembly of card 198's componentwise fields into one instance, NumberOp over a ℚ-algebra for the truncated base ring, and the restriction to Sym with the unshuffle coproduct. Covered by Berglund (AGT 2014) Thm 1.5 with his symmetrized homotopy, which is P2's K̂. | (a) restricted |

## P1 §3.3 and P3 Lem roundtrip — Spectral Realization on classes (Stage 6)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P1 Def "The Realization maps" | J = im j; O gauge-fixed over p; Synthesis maps; Analysis = A. | `Hexagon`, `Hexagon.Section`, `Hexagon.J`, `GaugeFixedOver`, `SynthesisMap`, `Analysis` — `Classes/Basic.lean` | [54](../cards/54-realization-maps.md) | Abstract groups; exactness as hypotheses. | (b) |
| P1 Thm "Analysis retracts Synthesis" | J = ker θ ∩ ker A; gauge-fixed classes over p form a coset of J; Synthesis maps exist and differ by maps into J; A ∘ S_h = id. (i), 9 Dec: "Hence Synthesis maps exist, additive ones when $h$ is additive, which holds constructively when $\pi_0\Becoming_\omega(X)$ is finitely generated, as at every level of the series, and in general by the injectivity of the divisible group $J(X)$"; proof: "When $\pi_0\Becoming_\omega(X)$ is finitely generated the choice is explicit: an additive lift on the generators, corrected in curvature through the Hodge section of $\mathbf{d}$, gives $\mathbb{S}_h$ for every $h$", and the splitting "is built on its generators, one at a time, by division in $J(X)$ … with no appeal to injectivity" (the 2 December text read "free"; the finding is addressed). Finitely generated case: additive Synthesis maps by explicit division in J(X), a quotient of a real vector space; the non-additive Synthesis map explicit, S p = S₀ p + a(K(h(ch p) − θ(S₀ p))). | `mem_J_iff`, `J_eq`, `gaugeFixed_coset`, `synthesis_exists`, `synthesis_diff`, `synthesisDiffHom`, `gfSubgroup`, `additive_synthesis_exists`, `A_S` — `Classes/Basic.lean`; `div_J`, `split_of_generators`, `additive_synthesis_exists_fin`, `additive_synthesis_exists_fg`, `explicitSynthesis`, `explicitSynthesis_add`, `additiveLift_exists_fin`, `explicitSynthesis_exists_fin`, `explicitSynthesis_exists_fg`, `exists_zmod_pi_of_fg`, `torsion_additive_synthesis` — `Classes/Explicit.lean`; `Additive.additive-synthesis`, `Additive.additive-synthesisMap`, `J-mdiv`, `Explicit.explicitSynthesis`, `Explicit.explicitSynthesis-add`, `LiftL.additive-lift`, `explicitSynthesis-exists`, `torsion-additive-synthesis` — `HexagonSynthesis.agda`; `fincyc-splits`, `Div→MDiv` — `FGExtension.agda`; `Z2-cyclic` — `Z2Cyclic.agda` | [55](../cards/55-unit.md), [183](../cards/183-explicit-synthesis.md), [197](../agda/cards/197-hexagon-synthesis.md) | The general additive case needs J divisible (Mathlib's Baer criterion, classical). The finitely generated case (card 183) uses no Baer: π₀Becoming(X) a finite direct sum of cyclic groups (or `AddGroup.FG`, by the structure theorem) and J a quotient of a real vector space; the explicit Synthesis map uses the hexagon's diagonal a : D → Be and a Hodge section K of d (metric data). Agda port of the choice-free part over the Agda hexagon record, so it applies to card 116's U(1) instance formally: [card 168](../agda/cards/168-stage6-port.md) (Step 4). The finitely generated case is also proved in Agda without choice (card 197): additive Synthesis maps for h additive, and the explicit Synthesis map for every h, over an Agda hexagon of abelian groups, with J having (mere) division as a quotient of L, by `fincyc-splits`; non-vacuity at π₀Becoming = ℤ/2. Card 197's `Hexagon` record and the shared `Stage6Hexagon` of cards 116/168 are interconvertible with the same groups and maps (`toHexagon`, `fromHexagon`, `to-data`, `from-data` — `HexagonBridge.agda`, card 204), so card 197's theorems apply to card 116's U(1) hexagon (row r121). | (a) restricted |
| P1 Thm "The residual" | ε_O = θ(O − S_h A O) ∈ ker q = im d; it determines the deviation up to J; it vanishes iff the deviation is in J. | `residual`, `residual_eq`, `residual_mem`, `residual_determines`, `residual_eq_zero_iff` — `Classes/Basic.lean` | [56](../cards/56-residual.md) | None of substance. Agda port of the choice-free part over the Agda hexagon record, so it applies to card 116's U(1) instance formally: [card 168](../agda/cards/168-stage6-port.md) (Step 4). | (a) restricted |
| P1 Thm "Split idempotent and the gauge-fixed sector" | S_h A idempotent; GF = im S_h + J (direct); A : GF/J ≅ Bc, "an isomorphism of groups when $h$ is additive and a bijection of sets otherwise" (2 Dec); inverse bijections iff J = 0. | `SA_idem`, `SA_range`, `GF`, `GF_eq`, `J_subset_GF`, `residualHom`, `GF_direct`, `GF_fibres`, `gfQuotientEquiv`, `gfSetoid`, `gfQuotientEquivSet`, `gfQuotientEquivSet_mk`, `mutually_inverse_iff` — `Classes/Basic.lean` | [57](../cards/57-coreflection.md) | Directness holds for every h; the group isomorphism needs h additive; the bijection of sets holds for every h (`gfQuotientEquivSet`, Step 1 of 3 December). Agda port of the choice-free part over the Agda hexagon record, so it applies to card 116's U(1) instance formally: [card 168](../agda/cards/168-stage6-port.md) (Step 4). | (a) restricted |
| P1 §3.3.1 "The total space and split idempotent" | Be = ker A ⊕ S_h(Bc); 0 → J → ker A → ker q → 0. | `total_split`, `kerA_extension` — `Classes/Basic.lean` | [58](../cards/58-total-space.md) | The splitting needs an additive S_h. | (a) restricted |
| P1 Def "additivity defect", Lem "Landing", Thm "Additivity in the stable sector" | Def_h ∈ ker q; for additive h, ε is a homomorphism and GF = ker ε. | `addDefect`, `addDefect_mem`, `delta_vanishes` — `Classes/Basic.lean` | [59](../cards/59-additivity-defect.md) | Additive Synthesis maps need J divisible. | (a) restricted |
| P1 Rem "The choice of section" (torsor) | Sections of q form a torsor over maps P → ker q vanishing at 0; additive ones over Hom(P, ker q). | `Section.add`, `section_torsor`, `section_torsor_free`, `additive_section_torsor` — `Classes/Basic.lean` | [60](../cards/60-section-torsor.md) | Torsor given by its properties. | (a) restricted |
| P1 Rem "The choice of section" (U(1) at C_N) | Bc = 0, h = 0, ε ≡ 0, GF = Be = J ≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1). | `u1Hexagon`, `u1Section`, `u1_Bc_trivial`, `u1_residual_zero`, `u1_GF_univ`, `u1_J_top`, `u1_ker_j`, `u1_J_equiv`, `u1_S_zero` — `Classes/U1.lean` | [61](../cards/61-u1-instance.md) | The groups are modelled, not derived. | (b) model (the groups are put in by hand) |
| P1 §3.3 (after Thm coreflection), J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ) at X = C_N | H¹(C_N; ℝ) ≅ ℝ and H¹(C_N; ℤ) ≅ ℤ by the total holonomy; J(C_N) = H¹(ℝ)/im H¹(ℤ) ≅ ℝ/ℤ ≅ U(1); H¹(C_N; ℝ) ≅ ℋ¹ by the harmonic projection. | `sumR`, `range_d_eq_ker_sum`, `H1`, `H1Equiv`, `H1Int`, `H1Equiv_H1Int`, `J`, `map_range_H1Int`, `JEquiv`, `JEquiv_mk`, `JEquivU1`, `H1RealEquivHarmonic`, `H1RealEquivHarmonic_mk` — `U1/FlatHolonomy.lean` | [102](../cards/102-flat-holonomy-CN.md) | Cohomology side only. J(X) as the image of the left corner is now card 114 (synthetic, pointed sets); its identification with H¹(ℝ)/H¹(ℤ) is flagged there as not given by the synthetic hexagon. | (a) restricted |
| P1 §3.3 (after Thm coreflection), π₀Becoming_ω(C_N) = H²(S¹; ℤ) = 0 | Lean: H²(C_N; ℤ) = 0, as C_N has no 2-cells. Agda: at U(1), π₀Becoming_ω(C_N) = π₀(C_N → ʃBU(1)_conn) is contractible, because ʃBU(1)_conn ≃ K(ℤ,2) and H²(S¹; ℤ) = 0. | `C2`, `d1`, `H2`, `H2_subsingleton`, `H2_eq_zero` — `U1/FlatHolonomy.lean`; `Bc-contr` — `Cohesion/PassU1.agda` | [102](../cards/102-flat-holonomy-CN.md), [209](../agda/cards/209-pass-u1.md) | Restricted: the U(1) level, with Becoming_ω(C_N) the shape corner of card 116's hexagon over the realization of C_N. The Lean part alone is true by definition (C_N has no 2-cells), class (c) like P2 Prop "Vanishing of the Curvature Sector" (r043); the row is counted for the Agda proof (`Bc-contr`, card 209), which identifies the corner with K(ℤ,2)-cohomology of the circle (card 109's ʃBU(1)_conn ≃ K(ℤ,2), through the cited form data). Before the audit of 98034d8 the row said π₀Becoming_ω(C_N) = H² was out of reach; `Bc-contr` (round after the paper pass of 9 December) closed it. | (a) restricted |
| P3 Lem "Synthesis–Analysis Roundtrip"; P1 Rem "Why A is the shape unit" | For flat O = S(p), reg^intra(σ♭) = p. | `RegulatorData`, `S_flat_iff`, `roundtrip` — `Classes/Roundtrip.lean` | [62](../cards/62-roundtrip.md) | On classes; A = reg ∘ flat output is a hypothesis (`A_eq`), and `roundtrip` is a two-step rewrite from it and A ∘ S = id (card 55): specified, class (c), since the audit of 82a1779. `A_eq` itself is proved at U(1) in Agda card 120 (row r120). | (c) two-step rewrite of the hypothesis A_eq |
| P1 Rem no-strict-adjunction | "A counit 𝕊_h𝔸 ⇒ id of maps into the set π₀Being_ω(X) is an identity, so it would force 𝕊_h𝔸 = id, which fails whenever ker 𝔸 ≠ 0." | `Counit`, `counit_is_identity`, `SA_id_iff`, `no_counit`, `u1_no_counit` — `Classes/Adjunction.lean` | [153](../cards/153-no-strict-adjunction.md) | Stage 6's abstract class groups (card 54); instance at U(1) over C_N (card 61). | (a) restricted |

## P2 §3–§5 — the causal factorization algebra, HDAs and brackets (Stage 7)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P2 Def "Directed Causal Domain"; Lem "No spacelike separation" | 𝓘 = ∅ and the open intervals, ordered by inclusion; disjoint nonempty intervals satisfy exactly one of I₁ ≺ I₂, I₂ ≺ I₁. | `Precedes`, `no_perp`, `no_perp_Ioo`, `CI`, `CI.toSet`, `CI.le_def`, `CI.le_refl'`, `CI.le_trans'`, `CI.Prec`, `CI.toSet_nonempty`, `CI.not_ioo_le_empty`, `CI.no_perp_CI` — `CFA/Domain.lean` | [63](../cards/63-causal-domain.md) | More general: any disjoint nonempty order-convex sets of a linear order; 𝓘 needs a dense order. | (a) as stated |
| P2 Def "Directed Causal Domain" (causal covers); Prop "Local-to-Global Axiom" | Causal (Weiss) covers; {(0,2),(1,3)} covers (0,3) but is not causal; the Čech map is a quasi-isomorphism. | `IsCausalCover`, `example_not_causal_cover`, `finite_causal_cover_mem` — `CFA/Domain.lean`; `cech_quasiIso_of_finite` — `CFA/Factorization.lean`; `PreFA.isFactorization_of_isLocallyConstant`, `discrete_isFactorization` — `CFA/LocalToGlobal.lean` | [64](../cards/64-causal-covers.md), [181](../cards/181-factorization-algebra.md), [182](../cards/182-concat-is-product.md) | Restricted: degree 0, with values in k-modules; for every locally constant prefactorization algebra, in particular the discrete model F(I) = k[G], and every causal cover (card 182, Step 10a (c); by the Weiss condition, without the nerve theorem). P2's F(I) = C_•(ΩΓ(♭Ê\|_I); k) needs the (∞,1)-layer. | (a) restricted |
| P2 Defs "Local Observables", "Structure maps for inclusions", "Binary structure maps"; Prop "Unitality and Associativity" | F(∅) = k, F(I) = k[G]; ι the identity or the unit; ν(s₁, s₂) = ι s₁ · ι s₂; unit, functoriality of ι, associativity for I₁ ≺ I₂ ≺ I₃. | `F`, `instRing`, `instAlgebra`, `ι`, `ν`, `F_empty`, `ι_empty`, `ι_empty_one`, `ι_refl`, `ι_comp`, `ν_assoc` — `CFA/Algebra.lean` | [65](../cards/65-discrete-cfa.md) | Discrete model k[G] (as the brief says); the homotopy-level F(I) = C_•(ΩΓ(♭Ê\|_I)) is out of reach. | (c) |
| P2 Prop "Local Constancy" | Each ι between nonempty intervals is an equivalence; it is ν with a unit factor. | `ι_bijective`, `ν_unit_right` — `CFA/Algebra.lean` | [66](../cards/66-cfa-local-constancy.md) | Isomorphism of algebras, in the discrete model. | (c) |
| P2 Def "Binary structure maps" (commutativity sentence) | The product is commutative exactly when G is abelian. | `ν_comm_iff` — `CFA/Algebra.lean` | [67](../cards/67-cfa-commutativity.md) | Extra hypothesis: k nontrivial. | (a) restricted |
| P2 Prop "The causal slice is an E₁-algebra" | The structure on intervals is an E₁-algebra with product ν and unit F(∅) ≃ k. | `E1_discrete` — `CFA/Algebra.lean` | [68](../cards/68-e1-discrete.md) | Discrete content only: the associative unital algebra k[G]; Lurie's theorem out of reach. **Stage 18:** the 1-categorical form (algebra from the CFA, multiplication = concatenation, unit = F(∅)) is a restatement here: ν is defined as the product of k[G] and `E1_discrete` is `rfl`, so it stays (c). Lurie's ∞-categorical equivalence stays cited. | (c) |
| P2 Def "Higher-Dimensional Automaton", eq. (precubical-id) | Precubical sets; pass graphs are 1-dimensional; C_N has no cubes above dimension 1. | `Precubical`, `oneDim`, `oneDim_no_higher`, `cycle`, `cycle_no_higher`, `point` — `HDA/Precubical.lean`; the cubical completion (Step 7): `BoxC`, `BoxP`, `CubicalSetConn`, `PrecubicalSet`, `forget`, `completion`, `completion_adj` — `HDA/Connections.lean`; the identities (Step 7 of 3 December): `cocubical_5_face_face`, `cocubical_5_degen_degen`, `cocubical_16_conn_conn_eq`, `cocubical_16_face_absorb_left`, `gm16_printed_false`, `precubical_identity`, `PrecubicalSet.toPrecubical` — `HDA/CubicalIdentities.lean` | [69](../cards/69-precubical-hda.md), [171](../cards/171-cubical-connections.md), [192](../cards/192-cubical-identities.md) | 0-indexed faces. Since Step 7 the cubical completion X^Γ is stated: the left adjoint of the forgetful functor from cubical sets with connections (presheaves on the concrete box category with connections) to precubical sets (card 171); the concrete site is Grandis–Mauri's (TAC 11 (2003), Thm 5.2 (a), checked on card 171); the explicit `Precubical` structure is not yet identified with a presheaf. Since Step 7 of 3 December (card 192) every relation of Grandis–Mauri (5) and (16) is proved for the concrete maps, P2's eq. (precubical-id) is (5)'s first line dualized, and every presheaf on `BoxP` gives a `Precubical`; one printed case of (16) (j = i − 1, α ≠ β) is a misprint in the source, refuted by `gm16_printed_false` and proved in corrected form. | (b) |
| P2 Def "Higher-Dimensional Automaton" (𝒢₁ ⊗ ⋯ ⊗ 𝒢_r) | The HDA of concurrent processes is the product of their pass graphs; its n-cubes are passes of n distinct processes with a state of each of the others. | `TX`, `TX.face`, `tensorOne`, `tensor2`, `tensor2_cubes` — `HDA/Precubical.lean`; `Precubical.sq`, `Precubical.tensor2_square_edges` — `HDA/Brackets.lean`; `edges`, `Cubes`, `edges_cons`, `cubesZero`, `cubesSucc`, `tensorN`, `cubesNil`, `tensorN_cubes`, `tensorN_no_higher` — `HDA/Product.lean` | [70](../cards/70-tensor-pass-graphs.md), [90](../cards/90-rfold-cubes.md) | As stated for every r (card 90); built one pass graph at a time. | (a) as stated |
| P2 Def "Cubical Chain Complex", Lem "∂_□² = 0" | ∂_□ = Σ(−1)^{i−1}(∂¹_i − ∂⁰_i) on ℤ[X_n], and ∂_□² = 0. | `Precubical.C`, `Precubical.bdGen`, `Precubical.bd`, `Precubical.eps`, `Precubical.bdGen_eq`, `Precubical.bd_bdGen`, `Precubical.bd_bd` — `HDA/Precubical.lean` | [71](../cards/71-cubical-chains.md) | Cubical Dold–Kan (Brown–Higgins) is stated as a cited theorem (card 171); the identification of this complex with the normalized complex of the completion is not. | (a) as stated |
| P2 Def "The tangent L∞-algebra of the HDA"; Thm "The brackets" (i), eq. (brackets) | L = C^• ⊗ 𝔤; ℓ₁ = d_□; ℓ₂ by the Serre-diagonal cup; ℓ₁² = 0, ℓ₂ graded antisymmetric, ℓ₁ a derivation of ℓ₂. | `Precubical.src`, `tgt`, `ea`, `eb`, `ea'`, `eb'`, `v00`, `v11`, `src_ea`, `tgt_ea`, `tgt_eb`, `tgt_eb'`, `vertex_nf`, `d0`, `d1`, `d1_d0`, `cup00`…`cup20`, `l00`…`l20`, `l00_antisymm`, `l10_antisymm`, `l11_symm`, `l20_antisymm`, `leibniz00`, `leibniz01`, `leibniz10`, `pure`, `l01_pure`, `l11_pure` — `HDA/Brackets.lean` | [72](../cards/72-brackets-i.md) | Degrees 0–2 only; Leibniz in the degree-≤ 2 cases. | (a) restricted |
| P2 Thm "The brackets" (ii) | 𝔤 abelian ⇒ ℓ₂ = 0. | `Precubical.l2_abelian` — `HDA/Brackets.lean` | [73](../cards/73-brackets-ii.md) | Restricted (a truncation, since the audit of 98034d8; was "as stated"): ℓ₂ = 0 is proved on the degree ≤ 2 cochains, the same truncation as r084 (card 72). No full ℓ_k for k ≥ 3 is constructed, so "ℓ_k = 0 for k ≥ 2" is read for k ≥ 3 as "there are none" (card 73); for the vertices constructed, ℓ_k = 0 at abelian 𝔤 is card 205 (r094). | (a) restricted |
| P2 Thm "The brackets" (iii) | The Jacobiator on an edge is ¼ α (d_□f)(d_□g) ⊗ [[Y,Z],X], non-zero when [[Y,Z],X] ≠ 0. | `Precubical.jacobiator`, `jacobiator_edge`, `jacobiator_ne_zero` — `HDA/Brackets.lean` | [74](../cards/74-brackets-iii.md) | 2 ≠ 0 in K; the example uses characteristic 0. | (a) restricted |
| P2 Prop "Plaquette holonomy and the discrete Maurer–Cartan expression", eqs. (bch), (discrete-MC) | log U_x = ℓ₁(A)(x) + ½ℓ₂(A,A)(x) + ½[A a + A b, ℓ₁(A)(x)] + O(A³). | `expT`, `logT`, `q4`, `expT_four`, `q4_mul`, `logT_one_add`, `logT_four`, `Precubical.holonomy`, `Precubical.mc`, `Precubical.l11_self`, `Precubical.bch` — `HDA/BCH.lean` | [75](../cards/75-plaquette-bch.md) | Proved exactly where triple products of edge values vanish (truncated exp/log); no BCH series in Mathlib. | (a) restricted |
| P2 Prop "Plaquette holonomy", the O(A³) claim | In a Banach algebra, along A ↦ tA: U_x(tA) − exp(ℓ₁ + ½ℓ₂ + ½[a+b, ℓ₁])(tA) = O(t³); BCH to second order with remainder for four factors. | `exp_taylor2`, `Expands`, `Expands.mul`, `expands_exp`, `expands_exp_smul`, `bch4`, `Precubical.holonomyExp`, `Precubical.bch_banach` — `HDA/BCHBanach.lean` | [94](../cards/94-bch-banach.md) | Second row (since the audit of 98034d8): the same clause as r087, eq. (bch) through second order, in a second model (a Banach algebra with an O(t³) remainder, in exponential form since Mathlib has no Banach-algebra log; along the paper's scaling A = εA_μ). Counted once, in r087. | (a′) second row of r087, counted once there |
| P2 Prop "Flatness ⇔ Vanishing Bracket" | If ℓ₁(A)(x) = 0, log U_x = ½ℓ₂(A,A)(x), and U_x = 1 iff ℓ₂(A,A)(x) = 0. | `Precubical.flat_log`, `Precubical.flat_square` — `HDA/BCH.lean` | [76](../cards/76-flat-square.md) | In the truncated setting; U_x = 1 itself, not only log U_x = 0. | (a) restricted |
| P2 Prop "Obstruction ⇔ Curvature" | log U_x = F(x) + ½[A a + A b, ℓ₁(A)(x)], F = ℓ₁(A) + ½ℓ₂(A,A). | `Precubical.curvature` — `HDA/BCH.lean` | [77](../cards/77-curvature.md) | In the truncated setting. | (a) restricted |
| P2 Cor "The interaction vertices" | Q_free = ℓ₁, δ = Σ_{k≥2} ℓ_k. | `Precubical.mc_split` — `HDA/BCH.lean`; `gauge_generator`, `gauge_generator_unique`, `generator_on_edge`, `vertex3_ne_zero` — `HDA/GaugeVertex.lean`; `gauge_generator_bernoulli`, `φt_mul_β`, `φt_mul_βneg`, `genB_eq_gen`, `dexpB_eq_dexp` — `HDA/BernoulliVertex.lean`; `der_exp` — `HDA/DexpDerivation.lean` | [78](../cards/78-interaction-vertices.md), [133](../cards/133-cubic-vertex.md), [136](../cards/136-bernoulli-vertex.md), [140](../cards/140-lattice-closure.md) | Through cubic order on C_N (ghost–field sector): the lattice gauge generator is d₀c + ℓ₂ + (1/12)[A,[A,d₀c]], uniquely, with ℓ₂ the bracket of Thm "The brackets" and ℓ₃ ≠ 0 for non-abelian 𝔤 (card 133); at all orders (card 136) the generator is β(ad_A)X − β(−ad_A)Y with Bernoulli coefficients, agreeing with card 133 through ℓ₃; dexp at all orders in the form e^A φ̃(ad_A). The L∞-relations, out of reach here with even ghosts, are proved with Grassmann-odd ghosts in the next row (cards 140, 141). | (a) restricted |
| P2 §sec:sdr-lift, the cyclic L∞-structure of the lattice master action (P2's "D² = 0"), and its arity-3 relation on the inputs of Thm "The brackets" (iii) | The lattice gauge algebra closes with odd ghosts; S_lat = ⟨A‡, VA⟩ − ⟨c‡, Vc⟩ satisfies the master equation, and Q_S² = 0 on all functions; P2's Jacobiator ¼α(df)(dg)[[Y,Z],X] is the ℓ₁ℓ₃ term of the Bernoulli vertex, and only the coefficient 1/12 cancels it. | `closure_exp`, `closure_P`, `even_ghost_defect`, `even_ghost_defect_ne_zero` — `BV/LatticeClosure.lean`; `Vlat_odd`, `lattice_closure_A`, `lattice_closure_c` — `BV/LatticeMaster.lean`; `ham_Slin_field`, `selfBr_Slin` — `BV/MasterLinear.lean`; `ham_Slat_field`, `lattice_master`, `lattice_QS_sq`, `lattice_master_coeff`, `lattice_QS_sq_coeff` — `BV/LatticeLinfty.lean`; `Precubical.homotopy_jacobi`, `Precubical.homotopy_jacobi_iff` — `HDA/HomotopyJacobi.lean` | [140](../cards/140-lattice-closure.md), [141](../cards/141-lattice-linfty.md) | 𝔤 = gl_n, based ghosts c(v₀) = 0 (Stage 21 decision; the paper finding on card 141, that reduced ghosts are not closed under the bracket, is resolved: the 2 December text uses based ghosts), any finite graph, order by order in ϰ (ϰ^{k−1}ℓ_k, every arity ≤ N − 1 for every N); relations in P2's D² = 0 form, the arity-3 relation written out on P2's inputs. | (a) restricted |
| P2 §sec:sdr-lift, the Bernoulli generator (new sentence of 2 Dec) | "On an edge e : s → t the infinitesimal lattice gauge transformation of e^{A_e} is δ_cA_e = (d_□c)(e) + ½[A_e, c(s)+c(t)] + 1/12[A_e,[A_e,(d_□c)(e)]] + ⋯, the higher terms carrying Bernoulli-number coefficients. Its quadratic term is ℓ₂(A,c) of Theorem thm:brackets, and its cubic term supplies ℓ₃(A,A,c), whose homotopy Jacobi identity cancels the Jacobiator of Theorem thm:brackets(iii)." | `gauge_generator`, `gauge_generator_unique` — `HDA/GaugeVertex.lean`; `gauge_generator_bernoulli`, `genB_eq_gen`, `dexpB_eq_dexp` — `HDA/BernoulliVertex.lean`; `der_exp` — `HDA/DexpDerivation.lean`; `homotopy_jacobi`, `homotopy_jacobi_iff` — `HDA/HomotopyJacobi.lean` | [133](../cards/133-cubic-vertex.md), [136](../cards/136-bernoulli-vertex.md), [140](../cards/140-lattice-closure.md), [141](../cards/141-lattice-linfty.md) | Restricted: 𝔤 = gl_n, A nilpotent (order by order in ϰ); the generator is β(ad_A)X − β(−ad_A)Y with β(z) = z/(e^z − 1), X = −c(s), Y = −c(t), whose terms through z² are the quoted ones; the Bernoulli coefficients are forced; the arity-3 relation holds on the inputs of Thm brackets (iii) and only with 1/12 = B₂/2!. No new Lean. | (c) restatement of r091 (no new Lean) |
| P2 Cor "The abelian sector" | 𝔤 abelian ⇒ ℓ₂ = 0, so in the quadratic truncated model (δ = ½ℓ₂) δ = 0 and the curvature is ℓ₁(A)(x); ℓ_k = 0 for every k ≥ 2 at all orders for the vertices of the gauge generator (card 205, round of 9 December). | `Precubical.abelian_sector` — `HDA/BCH.lean`; `Precubical.l2_abelian` — `HDA/Brackets.lean`; `vertexB`, `genB_eq_sum`, `adOp_comm`, `vertexB_comm`, `vertexB_zero`, `genB_comm` — `HDA/AbelianVertices.lean`; `SDR.Perturbation.Aop_of_delta_zero`, `SDR.Perturbation.of_delta_zero`, `coder_zero`, `deltaK_zero`, `deltaL_of_vanishing`, `deltaAll_of_vanishing`, `u1_dynamics` — `HPL/Dynamics.lean` | [79](../cards/79-abelian-sector.md), [205](../cards/205-abelian-vertices.md), [215](../cards/215-dynamics.md) | Curvature statement in the truncated setting with R commutative. **Since card 215 (last round before release):** "hence δ = 0" and its consequences: for one family ℓ_k (k ≥ 2) of zero brackets, card 208's coderivation δ and card 178's chain δ (any weights, P2's 1/k! included) are zero, the coefficientwise HPL returns the free SDR unchanged (i_δ = i, p_δ = p, K_δ = K, ∂_B^δ = ∂_B; P2 §6.6.1 "every perturbed datum below reduces to the free one"), and the chain and its limit are i(a) (Prop convergence (iv)) (`u1_dynamics`). ℓ_k = 0 is a hypothesis there; at abelian 𝔤 it is supplied by cards 73, 79, 205 for the components constructed, not for one constructed family of multilinear ℓ_k. Matched with the Agda pass-U1 (card 209, r129) through P2 Rem DK-summary and Cor synthesis-iint; not a formal bridge (card 215 (c)). | (a) restricted |
| P2 Rem (Physical Interpretation of the Cubes); P2 Rem carrier-grading | "∂_□(x) … is non-zero whenever the four edges are distinct"; "C²(HDA) is in general non-zero even though the curvature … evaluated on a one-dimensional worldline vanishes" | `bdGen_two_ne_zero`, `bdGen_two_ne_zero_of_distinct`, `twoProc`, `C2_nontrivial`, `C2_worldline_trivial` — `HDA/Remarks.lean` | [152](../cards/152-hda-remarks.md) | "In general" shown on 𝒞_N ⊗ 𝒞_M. | (a) as stated |

Names in the HDA rows are in `SRFormal.HDA`; the CFA rows are in `SRFormal.CFA`.

## P1 §5 — the BRST complex on a local patch (Stage 25)

The CE complex of the local Atiyah algebroid's isotropy acting on the connection data, in Stage 21's
super algebra (odd dx^μ and ghosts). The BRST laws are computed from the CE differential d̂ (Stage 24
review, decision 2). Every row below is restricted to one patch and abelian U(1); the polynomial
action model is not connected to the Atiyah algebroid of card 169 (P1 Thm 5.1, row r099).

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P1 Cor "Emergence of the BRST Operator" (cor:BRST) | "the Lie algebroid differential $\hat{d}$ of $\mathcal{A}$ decomposes in the consistent splitting as: $\hat{d} \;=\; d + s$": d̂ = d + s, with d de Rham and s the CE differential along the isotropy; d̂² = d² = s² = 0, ds + sd = 0. The local Atiyah algebroid is a Lie algebroid with abelian isotropy acting by δ_f b = −df. | `anchor_br`, `br_skew`, `br_jacobi`, `br_leibniz`, `br_iso`, `lieDeriv_iso`, `lieDeriv_iso_gauge` — `Atiyah/Local.lean`; `dhat_eq`, `dhat_sq`, `dR_sq`, `sB_sq`, `dR_sB_anticomm`, `vf_sq_zero`, `derivModes` — `Atiyah/BRST.lean` | [144](../cards/144-brst-operator.md) | Restricted: one patch (trivial bundle), polynomial coefficients (finitely many gauge and field modes), abelian; the algebroid is base directions × (connections ⋊ isotropy sections), P1 §5.2's action on the connection data; the diffeomorphism ghosts are not included; Thm 5.1's identification with L_{g_ij} is not used. | (a) restricted |
| P1 Cor "Emergence of the Ghost Field" (cor:ghost) | "The Maurer--Cartan form on the isotropy bundle $\mathfrak{l}$ of~$\mathcal{A}$ … is the \emph{ghost field}": ϖ = Σ c_k φ_k returns every isotropy section; it is the isotropy component of ω̂ = b − ϖ; the ghost number is the isotropy degree, raised by one by s and kept by d. | `ϖ_MC`, `ωh_iso`, `ωh_base`, `Ngh_sB`, `Ngh_dR`, `Ngh_ϖ`, `Ngh_bF`, `comm_isSDer` — `Atiyah/BRST.lean` | [145](../cards/145-ghost-field.md) | Restricted as card 144. | (a) restricted |
| P1 Cor "The Russian Formula" (cor:russian) | "$(d + s)(b_{i} - \varpi) \;=\; F_{i}, \qquad F_{i} \;:=\; db_{i}$", with "the BRST transformation laws $sb_{i} = d\varpi$, $s\varpi = 0$" computed from d̂; the curvature d̂ω̂ is horizontal; F_{μν} = ∂_μ b_ν − ∂_ν b_μ. | `s_b`, `s_ϖ`, `ρD_bμ`, `russian`, `russian_dhat`, `Ω_horizontal`, `db_coeff`, `NF_coeff`, `s_b_ne_zero`, `russian_wrong_sign`, `M₂_s_b_ne_zero`, `M₂_F_ne_zero`, `M₂_wrong_sign` — `Atiyah/BRST.lean` | [146](../cards/146-russian-formula.md) | Restricted as card 144. The BRST laws are theorems, not inputs; horizontality is proved after the formula (in the abelian case they are equivalent). | (a) restricted |
| P1 Thm 5.1 (thm:lie-diff-BV) | "the Lie algebroid obtained by applying the Lie differentiation functor: $\mathfrak{Lie}\bigl(\mathrm{Aut}(\mathcal{O})\bigr) \simeq \mathcal{A}$, is canonically isomorphic to the \v{C}ech presentation $L_{g_{ij}}$": on the chart model, the infinitesimal automorphisms of a trivial U(1)-bundle (U(1)-invariant vector fields, derivations commuting with ∂_θ) are exactly v + f ∂_θ, uniquely (Atiyah's description, proved); families of them respecting the gluing θ_i = θ_j + λ_ij are exactly L_{g_ij}, through (v, {f_i}) ↦ {v + f_i ∂_θ}; L_{g_ij} is closed under the Atiyah bracket and consistent on triple overlaps | `IsInfAut`, `dθ_eq_zero_iff`, `lift_isInfAut`, `isInfAut_iff`, `lift_injective`, `RespectsGluing`, `thm51` — `Atiyah/Invariant.lean`; `compatible_iff`, `thm51_local`, `Lg_bracket`, `patching_cocycle`, `lift_emb`, `glue_emb`, `not_compatible_equal`, `compatible_shift`, `vertical_iff` — `Atiyah/Patching.lean` | [169](../cards/169-atiyah-invariant.md), [147](../cards/147-patching-condition.md) | Restricted: polynomial charts over ℚ (not a smooth manifold with a good cover); U(1); 𝔏𝔦𝔢 taken as the invariant vector fields, not the Lie differentiation of the groupoid through 𝔻. Atiyah 1957 is no longer cited: its local description is proved (Step 5). The remark after the theorem, Rem "Relation to the classical Atiyah sequence" (class C, a cited result; `RemarkAudit.md`), ends since item 90 with: "For higher principal bundles, the same differentiation of the automorphisms yields a higher Atiyah sequence, whose sections are the higher connections \cite{Borsten2026}." Not formalized and not a target: it cites Borsten et al. (arXiv:2612.13370) for higher principal bundles, and this row is about a U(1) bundle on polynomial charts. | (a) restricted |

## P1 and P3 — the homotopy layer in Cubical Agda (Stage 8)

These rows are checked with **`--cubical --safe --guardedness`** (Agda 2.8.0, agda/cubical v0.9):
no postulates, no unsafe pragmas, no holes. `agda/build.sh` runs the check, and
`agda/install.sh` installs Agda. Names are in the Agda modules `SRFormal.*` under `agda/`, and the
cards are in [`agda/cards/`](../agda/cards). Models: U(1) is its homotopy type S¹ ≃ K(ℤ,1), and
the shape corner is K(ℤ,2) (or K(E, k+1)). Stage 13 (b) re-bases cards 80–82, 85, 86, 91, 99 and 103 on ʃU(1)
and ʃBU(1), which are proved from the axioms of the synthetic cohesive layer to be these models
(`Cohesion/ShapeCover.agda`, `Cohesion/Rebase.agda`, checked with `--cohesion`); each re-based
row names the axioms it uses.

| Paper and location | Statement (plain) | Agda name(s) and file | Card | Difference from the paper | Checked with --cubical --safe --guardedness | Class |
|---|---|---|---|---|---|---|
| P1 §4.1 (encode–decode) | π₁(ʃU(1)) ≅ ℤ through the cover R → U(1): the fibres of π descend to ʃU(1) with total space ʃR ≃ 1; decode n is the n-fold loop of the generator, encode reads the winding off the cover (the lift from 0), encode ∘ decode = id, and encode is a group isomorphism (A ∘ S_h = id at U(1)). Stage 8's model: ΩS¹ ≃ ℤ via `helix`. | `𝒢`, `total≃ʃR`, `isContrTotal`, `liftP`, `liftP-is-transport`, `encode`, `Ωʃ≃ℤ`, `decode`, `encode-decode`, `decode-encode`, `lift-decode`, `encode-hom`, `decode-hom`, `gen`, `lift-gen`, `decode-zero`, `decode-pos`, `decode-neg`, `decode-negsuc-zero` — `Cohesion/ShapeCover.agda`; model: `cover`, `decode-ℤ`, `encode-ℤ`, `ΩS¹≃ℤ`, … — `Circle.agda` | [80](../agda/cards/80-circle-encode-decode.md) | **As stated, from the axioms** (Stage 13): the cover is R → U(1) itself, with U(1) = R/ℤ, and π₁ is that of ʃU(1). P1 §4.1 is a statement about U(1), so its U(1) form is the statement itself; the Lean form (r023) is a Mathlib restatement and is specified since the audit of 82a1779. Axioms: those of its ledger row (generated). | yes (+ `--cohesion`) | (a) as stated |
| P1 Lem two-Z | H̃¹(S¹; ℤ) ≅ H̃²(S²; ℤ) by suspension, with naturality, followed by the proof's chain π₂(K(ℤ,2)) ≅ [S², K(ℤ,2)]_* ≅ H̃²(S²; ℤ) (the direct route; card 206 since the re-sync of 9 December). Card 81's route through ℤ is auxiliary: Σ sends charge n to n, and the direct chain is that route after −ₕ. | the lemma (direct route): `two-Z-direct`, `two-Z-direct≡two-Z∘-`, `two-Z-direct-charge`, `K₂-HSpace`, `K₂-conn`, `H²S²≅π₂K₂-direct`, `direct-based`, `direct-vs-ℤ`, `direct-gen`, `ℤroute-gen`, `direct≡ℤroute∘-` — `TwoZDirect.agda`; on ʃU(1): `two-Z-direct-ʃ`, `two-Z-direct-ʃ-charge`, `π₂ʃBU1≅ℤ` — `Cohesion/Rebase.agda`; auxiliary, through ℤ (card 81): `susp-H̃`, `susp-H̃-natural`, `Σ₁`, `suspΩ`, `Σ₁-explicit`, `Σ₁-natural`, `χ₁`, `χ₂`, `Σ-charge`, `Σ-GroupIso`, `π₂K₂`, `H²S²≅π₂K₂`, `two-Z`, `two-Z-charge` — `Suspension.agda`; `two-Z-ʃ`, `two-Z-ʃ-charge` — `Cohesion/Rebase.agda` | [206](../agda/cards/206-two-Z-direct.md), [81](../agda/cards/81-two-Z.md) | π₀(Gau(P)) ≅ H̃¹(S¹) needs the smooth gauge group. Re-sync of 9 December: the lemma is formalized by the paper's direct chain (card 206: K(ℤ,2) as an H-space and card 100's Eckmann–Hilton comparison), re-based on the shape corner ʃBU(1) ≃ K(ℤ,2) (eq. u1-shape, proved). Card 81's composite through ℤ is kept as auxiliary; the direct chain equals it after −ₕ, so in card 81's ℤ-coordinate charge n goes to −n (`two-Z-direct-charge`), a sign convention (card 206, Differences 1, 3). Still restricted by Gau(P) and by the unstable corner ʃBU(1) in place of the spectrum Π Ê_ω (card 163 proves Π Ê_ω ≃ Σ²Hℤ; this row is not restated on it). Axioms: those of its ledger row (generated). | yes (+ `--cohesion` for the re-base) | (a) restricted |
| P1 Lem large-gauge-charge (homotopy form, X = S¹); eq. u1-shape (U(1) ≃ K(ℤ,1)) | π₀(S¹ → K(ℤ,1)) = H¹(S¹; ℤ) ≅ ℤ; the class of the winding-along-ℓ map is winding ℓ; θ⁽ⁿ⁾ has charge n. | `K₁≃S¹`, `H¹-is-π₀Map`, `π₀Map-S¹≅H¹`, `charge`, `windAlong`, `θ`, `charge-winding`, `charge-θ`, `π₀Map-S¹≅ℤ`, `θ-surj` — `LargeGauge.agda`; `S¹≃∙K₁`, `K₂-models` — `EMCorollaries.agda`; re-based on ʃU(1): `K₁≃∙ʃU1`, `postʃ`, `π₀Map-S¹-ʃU1≅ℤ`, `θʃ`, `charge-θʃ`, `θʃ-surj` — `Cohesion/Rebase.agda` | [82](../agda/cards/82-large-gauge-homotopy.md), [99](../agda/cards/99-u1-em.md); X = \|C_N\|: [91](../agda/cards/91-cycle-graph-pi1.md) | U(1) replaced by S¹; general X and Gau(P) out of reach. Re-based (Stage 13): U(1) is ʃU(1) ≃ K(ℤ,1), proved; still restricted to X = S¹, with Gau(P) out of reach. Axioms: those of its ledger row (generated). | yes (+ `--cohesion` for the re-base) | (a′) second row of r030, counted once there |
| P1 eq. (halting), §2.4.4 | 𝐁^{k+1}E ≃ τ_{≤k+1} Π Ê_ω: for a pointed k-connected X with π_{k+1} X ≅ E (abelian for k ≥ 1), τ_{≤k+1} X ≃∙ K(E, k+1); at k = 0 for any group; the U(1) instance τ_{≤2} S² ≃∙ K(ℤ,2). Rests on EM recognition for every n. 2 Dec: "The first delooping exists for any group $E$, and further ones require $E$ abelian, so $k\geq 1$ forces $E$ abelian." | `halting`, `τ₂S²≃∙K₂`, `postnikov₁` — `EMCorollaries.agda`; `Conn`, `connected-ΩEquiv→Equiv`, `EM₁-recognition`, `F`, `cong-F`, `F-Ω`, `EM-recognition` — `EMRecognition.agda`; `deloop²→abelian` — `ChargeConcat.agda`; `halting-U1` — `Cohesion/TowerRegulator.agda` | [95](../agda/cards/95-em1-recognition.md), [96](../agda/cards/96-em-recognition.md), [97](../agda/cards/97-halting-form.md), [125](../agda/cards/125-halting-and-reg-inter.md), [186](../agda/cards/186-charge-concatenation.md) | The shape is a parameter: X stands for Π Ê_ω; its k-connectedness is a hypothesis; the stable form is proved at U(1) since Step 3 (ΠÊ ≃ Σ²Hℤ as spectra, card 163, row r117) and not formalized for general E. Since Stage 16 it is applied to the shape itself at U(1): K(ℤ,2) ≃∙ τ≤2 ʃBU(1) (`halting-U1`, card 125). | yes | (a) restricted |
| P1 §3.3 (after Thm coreflection), the X = S² case | H¹(S²; G) = 0 for every abelian G (S² simply connected, K(G,1) a 1-type); J(S²) = H¹(S²; A)/H¹(S²; B) = 0 for any coefficient map B → A (ℤ → ℝ in the paper); the charge in H²(S²; ℤ) ≅ ℤ is the suspended charge (Lem two-Z). | `S²→K₁-const`, `H¹S²≡0`, `isContr-H¹S²`, `H¹S²≅0`, `ι`, `J-S²`, `isContr-J-S²`, `isContr-J-S²-ℤ`, `charge-S²`, `charge-S²-suspension` — `SphereJ.agda`; re-based on ʃU(1): `isContr-J-S²-line` — `Cohesion/Rebase.agda` | [103](../agda/cards/103-sphere-J.md) | Cohomology side only; ℝ and ℤ are parameters (no reals in Cubical Agda); π₀Becoming_ω(S²) and J as the image of the left corner are out of reach. Re-based (Stage 13): ℝ is the line R and ℤ → R is n ↦ n·1; still the cohomology side only. Axioms: those of its ledger row (generated). | yes (+ `--cohesion` for the re-base) | (a) restricted |
| P2 Cor 6.14 / P1 §4.6 (π₁(C_N) in Hom(π₁(C_N), U(1))) | The realization of the pass graph C_N is the circle; π₁(C_N) ≅ ℤ as groups, generated by the cycle; π₀(\|C_N\| → S¹) ≅ ℤ. | `Cyc`, `pathTo`, `pathTo-suc`, `pathTo-cong`, `pathTo-refl`, `φ`, `ψ`, `Cyc≅S¹`, `Cyc≃S¹`, `π₁Cyc≃ΩS¹`, `π₁Cyc≃ℤ`, `π₁Cyc-hom`, `π₁Cyc-generator`, `π₀Map-Cyc≅ℤ` — `CycleGraph.agda`; re-based on ʃU(1): `π₀Map-Cyc-ʃU1≅ℤ` — `Cohesion/Rebase.agda` | [91](../agda/cards/91-cycle-graph-pi1.md) | **Restricted** (since the audit of 82a1779; was "as stated"): every N ≥ 1, but only π₁(C_N) ≅ ℤ, on a standalone HIT `Cyc` not linked to Lean's `FinGraph.cycle`; the composite Hom(π₁(C_N), U(1)) ≅ U(1) and its match with row r038's quotient are not stated in either system (card 91, Difference 2). Closes the gap noted in Lean cards 24, 28. Re-based (Stage 13): the U(1) clause uses ʃU(1); the row was already as stated. Axioms: those of its ledger row (generated). | yes (+ `--cohesion` for the re-base) | (a) restricted |
| P3 Lem 3.1 (lem:delooping-id) | E ≅ π_{k+1}(K(E, k+1)) for abelian E and every k, by iterating the loop isomorphism; Ω^{k+1}K(E,k+1) ≃ E. 9 Dec: "$\tau_{\le k+1}\Pi\hat{\mathbb{E}}_\omega\;\simeq\;\mathbf{B}^{k+1}E$ of the invariant $E$ of the obstruction …, and the canonical iterated-delooping isomorphism $E\xrightarrow{\sim}\pi_{k+1}(\Pi\hat{\mathbb{E}}_\omega)$ places the obstruction in $\pi_{k+1}(\Pi\hat{\mathbb{E}}_\omega)$. Its class in $\pi_0(\mathrm{hofib}(\Gamma\etacov_X))\cong\mathrm{Hom}(E,E)$ is $\mathrm{id}_E$; when $E$ is cyclic, evaluation at a generator identifies $\mathrm{Hom}(E,E)$ with $E$ and carries $\mathrm{id}_E$ to that generator … The first delooping exists for any group, and further ones require it abelian, so $k\geq1$ forces the group abelian." | `πDeloop`, `ΩDeloop`, `EM≃∙ΩEM+1`, `π₁EM`, `πEM`, `ΩEM`, `Kn≃∙ΩKn+1`, `π₁K`, `πK`, `π₂K₂≅ℤ`, `ΩK` — `Delooping.agda`; `BE`, `ΩBE≅E`, `π₁BE` — `DeloopingNonAbelian.agda`; `deloop²→abelian` — `ChargeConcat.agda`; every k ≥ 1 with P1's E: `Kn→∙Kn≅Hom`, `idₙ↦id`, `pointedτ≅`, `Hⁿτ≅Hom`, `fundamentalτ`, `fundamentalτ↦id` — `EMMapsAll.agda`; `fibʃq-conn`, `lower-vanish`, `E≅π`, `Eab`, `delooping`, `fib≃`, `π₀hofib≅Hom`, `π₀hofib≅H`, `obstruction↦id` — `ExtractEAll.agda` (SU(2) instance: row r165); `ev`, `ev-inj`, `ev≅`, `ev≅-id`, `spanℤ/`, `gen/`, `clause`, `obstruction↦gen`, `obstruction↦1-ℤ/2`, `obstruction↦1-ℤ/3`, `obstruction↦1-ℤ` — `CyclicClause.agda` (SO(3) instance: the SO(3) row) | [83](../agda/cards/83-delooping-iso.md), [89](../agda/cards/89-delooping-nonabelian.md), [186](../agda/cards/186-charge-concatenation.md), [202](../agda/cards/202-delooping-all-k.md), [212](../agda/cards/212-cyclic-clause.md) | E abelian for k ≥ 1 (any group at k = 0, card 89); the halting condition is the condition that the corner is k-connected with π_{k+1} ≅ E (card 97). **Paper finding (Step 1 of 3 December), addressed in the 9 December text:** the 2 December lemma delooped π₀(hofib(Γη_X)); π₀hofib ≅ Hom(E, E) is E only for cyclic E. The 9 December lemma deloops E and puts id_E in Hom(E, E), as the formal statements do. The cyclic clause (evaluation at a generator, id_E ↦ the generator) is proved at E = ℤ (`id↦1`, card 124); for other cyclic E it is not stated (until card 212, below). **Round of 9 December (card 202):** proved for every k ≥ 1 with P1's E (the lowest homotopy group of the fibre, abelian): τ_{≤k+1}ʃBG ≃∙ K(E, k+1) (`delooping`), π₀ hofib ≅ Hom(E, A) at an S-null test object K(A, k+1), and the obstruction class is id_E (`obstruction↦id`); so the finding (π₀ hofib ≅ Hom(E, E), not E) holds in every degree. Non-vacuity at SU(2) (k + 1 = 4, E = ℤ, under 𝒞) for the corner, not the cell. **Item 3a after the paper pass of 9 December (card 212):** the cyclic clause for every cyclic E: evaluation at a generator is a group iso Hom(E,E) ≅ E carrying id_E to the generator (`ev≅`, `ev≅-id`); on card 202's obstruction class, for every k ≥ 1, at E ≅ ℤ/2, ℤ/3 and ℤ (`obstruction↦1-ℤ/2`, `obstruction↦1-ℤ/3`, `obstruction↦1-ℤ`), and every ℤ/(n+2). Instance at SO(3) (E ≅ ℤ/2, k = 1, under 𝒞). No group of P1–P3 has E ≅ ℤ/3 (P1 attributes it to PSU(3) in [P5]). | yes | (a) restricted |
| P3 Prop 2.6 (prop:defect) | Ω²K(ℤ,2) ≃ ℤ, a group ≅ ℤ; refl_refl has class 0; the class cancelling n is −n. | `Id²`, `Id²≃ℤ`, `isSetId²`, `class`, `class-of`, `refl-has-class-0`, `cancelling-class`, `twoPath`, `twoPath-class`, `twoPath-inv` — `Defect.agda`, `Witness.agda` | [84](../agda/cards/84-identity-type-defect.md) | Type-theoretic content only; "no term from the tower data" has no formal counterpart (Lean card 1 is End(x) ≅ ℕ on 1-morphisms, which the sentence appeals to). Re-based on ʃBU(1)_conn (card 204, round of 9 December): row r163, cited-dependent through the form classifiers; this row keeps the hypothesis-free `coHomK` version. | yes | (a) restricted |
| P3 Thm 3.5 (thm:bidirectional) at U(1) | [σ] = Σ(g*u) = (Σg)*Σu = (Σg)*ε*ι = [η]_O, equal to the charge in H²(S²) ≅ ℤ; σ⁻¹ has class −n; η̄ · σ⁻¹ = refl_refl. 2 Dec, Step 2: "With $g$ representing the charge, \eqref{eq:sigma-equals-eta} reads $\epsilon^*\iota=\Sigma u$"; Step 2′: "the extracted path $\sigma$ has a canonical inverse $\sigma^{-1}$, with $[\sigma^{-1}]=-[\sigma]$. It is $\sigma^{-1}$ that cancels the obstruction". | `u`, `ι`, `ε`, `ε*ι≡Σu`, `g*u`, `[σ]`, `Σg`, `[η]O`, `class-equation`, `class-is-charge`, `θ∙`, `class-θ`, `σ-class`, `σ⁻¹-class`, `bidirectional` — `Bidirectional.agda`; re-based on ʃU(1): `gK`, `charge-gK`, `η̄ʃ`, `σʃ`, `σʃ-class`, `σʃ⁻¹-class`, `bidirectionalʃ` — `Cohesion/Rebase.agda`; on the tower's cell (card 124's e₁): `obs`, `obs-e₁`, `obs-e₀`, `obs-charge`, `obs-separates`, `η̄cell`, `η̄cell-class`, `bidirectional-cell`, `return-path-cell`, `return-cancels-cell` — `Cohesion/CellObstruction.agda` | [85](../agda/cards/85-bidirectional-stability.md), [201](../agda/cards/201-cell-obstruction.md) | [η]_O defined as (ε ∘ Σg)*ι; its reading as the Beck–Chevalley cell is out of reach. Re-based (Stage 13): g lands in ʃU(1) and the 2-loops in ʃBU(1), both proved; still restricted: the unstable corner ʃBU(1), not the spectrum Π Ê_ω; X = S¹; g pointed; [η]_O is defined from g and proved equal to the value on the state of the tower cell's class (card 124's e₁; `obs-e₁`, card 201), with η̄ · σ⁻¹ = refl stated on the cell's 2-loop (`bidirectional-cell`); the state is S² clutched by g. Axioms: those of its ledger row (generated). | yes (+ `--cohesion` for the re-base) | (a) restricted |
| P3 Thm 4.1 (thm:charge-witness) at U(1) | Φ : ℤ ≅ π₂(K(ℤ,2)), each Φ(n) a 2-loop and a class of pointed maps S² → K(ℤ,2); Φ(−n) = −Φ(n); trivial composite. 9 Dec display: "$\Phi\colon \mathrm{Charge} \;\simeq\; \mathbb{Z} \;\longrightarrow\; \Omega^2K(\mathbb{Z},2) \;\simeq\; \pi_2\bigl(K(\mathbb{Z},2)\bigr) \;\simeq\; \mathbb{Z}$" (the 2-loop `Φ-loop` and its class `Φ-loop-class`). 2 Dec: Φ sends n "to the $n$-fold concatenation of the generating $2$-loop $f_1$ … since $\Omega^2K(\mathbb{Z},2)\simeq\mathbb{Z}$ is discrete, the class determines the term: $\Phi(n) := f_1^{\,n}$". | `Φ`, `Φ-maps`, `Φ-hom`, `Φf`, `Φ-loop`, `Φ-loop-class`, `Φ-neg`, `Φ-cancel`, `Φ-loop-neg`, `Φ-loop-composite` — `ChargeWitness.agda`; re-based on ʃU(1): `Φʃ`, `isSetΩ²ʃBU1`, `ChargeWitnessʃ` — `Cohesion/Rebase.agda`; `f₁`, `f₁^`, `Φ-loop≡f₁^`, `f₁^-class`, `class-determines-term` — `ChargeConcat.agda` | [86](../agda/cards/86-charge-as-witness.md), [186](../agda/cards/186-charge-concatenation.md) | D^cpt ≅ S² (compactifying the causal diamond) out of reach. Re-based (Stage 13): the corner is ʃBU(1), proved ≃ K(ℤ,2); still restricted by D^cpt. Axioms: those of its ledger row (generated). Re-based on ʃBU(1)_conn (card 204, round of 9 December): row r163, cited-dependent through the form classifiers; this row keeps the hypothesis-free `coHomK` version. | yes (+ `--cohesion` for the re-base) | (a) restricted |
| P3 Cor "The computed return path" (thm:caps-as-types) at U(1) | The return 2-cell σ⁻¹ of Thm Bidirectional Stability has class Φ(−n), σ has class Φ(n), and Φ(n)·Φ(−n) = 1 is realized by η̄ · σ⁻¹ = refl. | `charge`, `return-path`, `extracted-path`, `return-cancels` — `ReturnPath.agda`; `Φ-neg`, `Φ-cancel` — `ChargeWitness.agda` | [127](../agda/cards/127-computed-return-path.md), [85](../agda/cards/85-bidirectional-stability.md), [86](../agda/cards/86-charge-as-witness.md) | At U(1), corner K(ℤ,2); Spec(Ê_ω) only as the charge of a gauge transformation on S¹. Re-based on ʃBU(1)_conn (card 204, round of 9 December): row r163, cited-dependent through the form classifiers; this row keeps the hypothesis-free `coHomK` version. | yes | (a) restricted |
| P3 Cor "Resolution of the Witness Claim" (cor:spectrum-as-witness-resolution) at U(1) | For the winding-n gauge transformation, the extracted charge is n, its witness Φ(−n) is the class of the return 2-cell, and it cancels the obstruction. | `witness` — `ReturnPath.agda` | [131](../agda/cards/131-witness-resolution.md) | One step only (the U(1) level); the charge is the H¹(S¹) class, compared with Lean card 30 across systems. Re-based on ʃBU(1)_conn (card 204, round of 9 December): row r163, cited-dependent through the form classifiers; this row keeps the hypothesis-free `coHomK` version. | yes | (c) restatement of cards 85 and 127 |
| P3 Cor 4.8 (Structural Verification of the Tower), at U(1); every level specified (card 126) | At the U(1) level: Φ carries the extracted charge n to Φ(−n), the class of the return 2-cell, which cancels the obstruction; the corner is ʃBU(1) ≃∙ K(ℤ,2) and the delooping halts there (τ_{≤2}ʃBU(1) ≃∙ K(ℤ,2)). 2 Dec: "At every level at which the extracted invariant $E$ and its degree $k$ satisfy the halting condition … The delooping halts at that corner by the halting condition …, a condition on the chosen $\hat{\mathbb{E}}_\omega$." At U(1) the condition is proved (`halting-U1`). | `witness` — `ReturnPath.agda`; on the cell, in ʃBU(1): `witness-cell`, `witness-corner`, `halting-corner` — `Cohesion/CellObstruction.agda`; `halting-U1` — `Cohesion/TowerRegulator.agda`; `ʃBU≃∙K₂` — `Cohesion/ShapeBU1.agda` | [131](../agda/cards/131-witness-resolution.md), [201](../agda/cards/201-cell-obstruction.md), [125](../agda/cards/125-halting-and-reg-inter.md), [108](../agda/cards/108-shape-BU1.md), [126](../agda/cards/126-tower-verification.md) | Restricted: one level (U(1)); "at every level" needs a hexagon per level (card 126 specifies the structural form). | yes (+ `--cohesion` for the corner) | (a) restricted |
| P3 Cor "Constructive Sufficiency", at U(1); every level specified (card 126) | At the U(1) level the inverse 2-cell is constructed, not posited: σ⁻¹ is built from the computed class [σ] = [η]_O, has class Φ(−n), and η̄ · σ⁻¹ = refl. 2 Dec: "It requires no passage to directed HoTT, because the directedness is carried outside the type theory (Remark~\ref{prop:distinction}) and Spectral Realization computes, from the extracted charge, the class of the $2$-cell that cancels each obstruction." | `return-path`, `return-cancels` — `ReturnPath.agda`; `σ⁻¹-class`, `bidirectional` — `Bidirectional.agda` | [127](../agda/cards/127-computed-return-path.md), [85](../agda/cards/85-bidirectional-stability.md), [126](../agda/cards/126-tower-verification.md) | Restricted: one level (U(1)); "operates within standard DCCT, no directed HoTT" is metatheoretic (card 126). Re-based on ʃBU(1)_conn (card 204, round of 9 December): row r163, cited-dependent through the form classifiers; this row keeps the hypothesis-free `coHomK` version. | yes | (a) restricted |
| P3 Rem 6.3 (rem:relative-rezk-nerve), 1-categorical form | The one-object category of End(x) ≅ (ℕ,+,0) is univalent (Rezk-complete): its only invertible morphism is the identity. In general B(M) is univalent iff the unit is M's only invertible element; B(ℤ/2) is not univalent. | `B`, `OnlyUnit`, `univalent-of-onlyUnit`, `onlyUnit-of-univalent`, `univalent≃onlyUnit`, `ℕ-only-unit`, `Bℕ-univalent`, `Bℤ2-not-univalent` — `CausalCompleteness.agda` | [142](../agda/cards/142-causal-completeness.md) | Restricted: the 1-categorical form (Cubical.Categories' `isUnivalent`); the passage to complete Segal spaces (Rezk 2001, AKS 2015) is cited. End(x) ≅ ℕ is Lean card 1, and "f has no inverse" is Lean card 2 (cross-system; neither is a name of this row). | yes | (a) restricted |
| P3 Thm 4.6 (thm:charge-witness-general), EM part | For abelian E and every k: Φ : E ≅ π_{k+1}(K(E,k+1)), Ω^{k+1}K(E,k+1) ≃ E, (k+1)-loop representatives, trivial bidirectionality composite. k = 0 (2 Dec): "Then $\Phi\colon E\to\pi_1(K(E,1))\cong E$ is the identity of groups, and the composite of $e$ with $e^{-1}$ is trivial", for any group E. 9 Dec: "$\Phi\colon \mathrm{Charge} \;\simeq\; \pi_k(G) \simeq E \;\longrightarrow\; \pi_{k+1}\bigl(K(E, k+1)\bigr) \simeq E$ … and it is an isomorphism of groups"; proof: "both are isomorphisms of groups, as is the identification of the charge with $\pi_k(G)$, so $\Phi$ is one too." | `ΩK≃E`, `isSetΩK`, `Φ`, `Φf`, `Φ-loop`, `Φ-loop-class`, `Φ-neg`, `Φ-cancel`, `Φ-loop-neg`, `Φ-loop-composite`, `cancelling-class` — `ChargeWitnessGeneral.agda`; k = 0: `Φ₀`, `Φ₀-identity`, `Φ₀-loop`, `Φ₀-cancel` — `ChargeConcat.agda`; through the Postnikov map, every k ≥ 1: `τ`, `pmap`, `χ`, `χ≃`, `χ≃-is-χ`, `ηO`, `ηO-is-charge` — `ChargeGeneral.agda` (SU(2) instance: row r165); the charge identification and Φ as group isomorphisms, every k ≥ 1: `EM-HSpace`, `EM-conn`, `χK`, `forgetHom`, `forget≡`, `χHom`, `χHom≡χ`, `χ-hom`, `χ-GroupIso`, `Φ-general`, `Φ-general-ηO`, `Φ-general-cancel` — `ChargeGeneralHom.agda`; against card 100's Φ_G: `u`, `Φ-G-based`, `Φ-twist`, `agree→u≡id`, `u≡id→agree`, `u-sign` — `ChargeCompare.agda` | [87](../agda/cards/87-charge-as-witness-general.md), [186](../agda/cards/186-charge-concatenation.md), [203](../agda/cards/203-charge-postnikov-all-k.md), [207](../agda/cards/207-charge-group-iso.md), [213](../agda/cards/213-charge-vs-card100.md) | G is an H-space (a pointed type), not a Lie group; X = S^k, P trivial. **Round of 9 December (card 203):** the identification is explicit through the Postnikov map, every k ≥ 1: [η]_O(g) = [σ ∘ Σ(pmap ∘ g)] goes to the charge χ[g] under H^{k+1}(S^{k+1}; E) ≅ E (`ηO-is-charge`), and χ : π'_k G ≃ E is a bijection (`χ≃`); instance at SU(2) (k = 3, E = ℤ, under 𝒞). **Item 2 after the paper pass of 9 December (card 207):** χ is a group homomorphism, so πₖG ≅ E is a group iso (`χ-GroupIso`), and Thm 4.6's Φ : πₖG ≅ E ≅ π_{k+1}K(E,k+1) is a group iso (`Φ-general`), whose value on a charge is the delooped E-value of [η]_O (`Φ-general-ηO`); proof: forgetting the base point π'ₖK(E,k) → Hᵏ(Sᵏ;E) is card 100's χ⁻¹ for the connected H-space K(E,k) after π'ₖ ≅ πₖ. Instance at SU(2) (row r165). That χ and card 100's `Φ-G-grp` are the same map for a connected H-space G is not proved; both are group isos (card 207, Differences 1). **Item 3b (card 213):** χ's Φ is card 100's Φ_G followed by an automorphism u of E; they agree iff u = id; at E = ℤ, u = ±id. Whether u = id (two library identifications πₖK(E,k) ≅ E: suspension vs iterated loops) is not decided. Cor 4.8 is row r112 (at U(1)). | yes | (a) restricted |
| P3 Thm 4.6, G a connected H-space | Free = based homotopy classes into a connected H-space; the charge [S^k, G] ≅ π_k(G); Φ_G : [S^k, G] ≅ π_{k+1}(K(E,k+1)) given π_k(G) ≅ E; the U(1) instance. | `leftInv`, `rebase`, `free≅based`, `charge≅π`, `Φ-G`, `Φ-G-hom`, `Φ-U1` — `ChargeWitnessHSpace.agda`; `EH-H`, `EH-H'`, `loop-comm`, `_⋆_`, `χ`, `χ-based`, `χ-hom`, `Φ-G-hom₁`, `π-ab`, `π-ab-iso`, `Φ-G-π` — `ChargeGroup.agda`; `postnikov`, `postnikov-map`, `postnikov-map₁`, `πAb` — `EMCorollaries.agda`; `Ωμ`, `Ωμ∙`, `nat`, `pointwise`, `χ-hom`, `chargeGr`, `chargeGr≅π`, `Φ-G-hom-all`, `Φ-G-grp`, `Φ-U1-grp` — `ChargeGroupAll.agda` | [88](../agda/cards/88-charge-as-witness-hspace.md), [92](../agda/cards/92-charge-group.md), [93](../agda/cards/93-charge-without-hypothesis.md), [98](../agda/cards/98-postnikov-map.md), [100](../agda/cards/100-charge-group-all-k.md) | H-space for the Lie group; X = S^k, P trivial; E := π_k(G) (card 93); Postnikov map (card 98); Φ_G a group iso for every k (card 100). The identification [η]_O = charge through the Postnikov map is card 203 (`ηO-is-charge`, first row r115), as a bijection; card 100's group iso does not use the Postnikov map. Second row of r115 since the audit of 82a1779. | yes | (a′) second row of r115, counted once there |

## P1 — the synthetic cohesive layer in Cubical Agda (Stages 13–16)

These rows are checked with **`--cubical --safe --guardedness --cohesion`**. No postulates.
The axioms are crisp module parameters (README, Foundations; card 104), with SynthDiff∞Grpd as
their common model. The last column lists the axioms each row uses. [Sh] = Shulman,
arXiv:1509.07584v3.

| Paper and location | Statement (plain) | Agda name(s) and file | Card | Difference from the paper | Axioms used | Class |
|---|---|---|---|---|---|---|
| P1 eq. (u1-shape) | Since Step 3, as spectra: ΠÊ_ω ≃ Σ²Hℤ for the spectrum Ê_U(1) with Ω^∞Ê ≃ BU(1)_conn (levelwise K(ℤ, n+2) ≃∙ ʃY(n+1), squares commuting). Before: Π U(1) ≃ 𝐁ℤ and Ω^∞Π Ê_ω ≃ 𝐁(ΠU(1)) ≃ 𝐁²ℤ ≃ K(ℤ,2): ʃU(1) ≃ S¹ and ʃBU(1) ≃∙ K(ℤ,2), for one U(1) = R/ℤ. The coequalizer R/ℤ is a set and is the quotient group ([Sh] Thm 9.2, Cor 9.4). | `isSetCoeq` — `CoeqSet.agda`; `ʃR/ℤ≃S¹` — `ShapeCircle.agda`; `ʃBU≃∙K₂` — `ShapeBU1.agda`; `isSetR/ℤ`, `R/ℤ≃U1`, `ʃU1≃S¹`, `ʃU1≃S¹-pt`, `ʃBU1≃∙K₂` — `CircleU1.agda`; lemmas in cards 104, 105, 107; for BU(1)_conn := fib(Bd : BU(1) → BΛ¹): `ʃforget`, `ʃBU1conn≃∙K₂` — `BU1Conn.agda`; stable (Step 3): `Ê`, `Ê-Ω∞`, `ΠÊ`, `ΠÊ-conn`, `ΠÊ≃Σ²Hℤ` — `Cohesion/EhatU1.agda`; `ʃSp` — `Cohesion/StableLayer.agda`; `ΩSpectrum`, `H`, `Σ²Hℤ`, `SpEquiv` — `Spectra.agda` | [163](../agda/cards/163-u1-shape-stable.md), [106](../agda/cards/106-shape-circle.md), [108](../agda/cards/108-shape-BU1.md), [111](../agda/cards/111-BU1-conn.md) | **Restricted** (since the audit of 82a1779; "as stated" since Step 3 before): ΠÊ ≃ Σ²Hℤ as spectra (card 163), for Ê built as the fibre tower of the cited form data (Λ¹, d), whose comparison with Myers' Def 3.2.1 is not formalized (below). From the stated axioms and the cited form classifiers. BU(1)_conn is covered since Stage 14 (card 111), with the form-classifier data (card 109, cited) and BU(1)_conn := fib(Bd); the comparison with [My] Def 3.2.1 is not formalized. | generated (`scripts/ledger.py`): Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 §2.3 (the hexagon is homotopy exact); eq. (fibq) | "The hexagon is homotopy exact: its two interior squares are homotopy pullbacks, its two diagonals are homotopy fiber sequences …, and its top and bottom outer sequences are long homotopy fiber sequences"; fib(q) ≃ Π_dR Ê_ω, fib(reg^intra) ≃ LeftCorner. [My] Thm 2.4.2 for a crisp higher group G. | `flat-fib`, `flat-pullback`, `♭-discrete` — `FlatFib.agda`; `infCover`, `shape-fibre` — `GoodFib.agda`; `fibθ`, `fibθ-ε`, `left-square`, `right-square`, `top`, `top-ε`, `top-g`, `top-g-θ`, `bottom-♭G`, `bottom-♭π`, `bottom-ʃG`, `bottom-σε`, `ʃg≃♭BG∞` — `Hexagon.agda`; the continuation one step (Stage 15): `Ωʃ`, `eG`, `eʃG`, `eg`, `eʃg`, `eG∞`, `e♭G∞` and the six compatibilities `σG-compat`, `θ-compat`, `σg-compat`, `ʃθ-compat`, `π∞-compat`, `j-compat` — `Deloop.agda`; long sequences on classes: `FibSeq`, `Cl`, `Post` — `FibreGroups.agda`; levelwise for the spectrum Ê_U(1) (Step 3): `LevelHexagon`, `level-G` — `Cohesion/EhatU1.agda` | [110](../agda/cards/110-modal-fracture-hexagon.md), [115](../agda/cards/115-delooped-hexagon.md), [163](../agda/cards/163-u1-shape-stable.md) | Restricted: the hexagon is levelwise. Since Step 3 it is stated at every level of the spectrum Ê_U(1) (card 163), but not as a hexagon of spectra with fiber = cofiber (no spectrification). Since Stage 15 the hexagon continues one delooping at a time (card 115), and the long sequences are those of class groups. | generated (`scripts/ledger.py`): Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 §3.3.2 (no section h as a morphism); §3.1.2 ("admits no splitting as a morphism of objects") | "No such section exists as a morphism h : Π♭_dR Ê_ω → ♭_dR Ê_ω with q ∘ h ≃ id unless Π♭_dR Ê_ω ≃ 0." | `♭g-contr`, `no-crisp-section`, `Ωʃg≃♭G∞`, `isSet-g`, `no-section` — `Hexagon.agda`; `isSet-gU`, `♭G∞-not-prop`, `no-sectionU` — `HexagonU1.agda` | [112](../agda/cards/112-no-section.md) | Restricted: unstable. In general for crisp sections; at U(1), no section at all. | generated (`scripts/ledger.py`): Myers' form classifiers, Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 §3.1.2 (The Gauge-Fixing Lift), the U(1) clause | "… and when π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N, where this group is H²(S¹;ℝ) = 0." The class set of maps from a circle test object (ʃX ≃ S¹: S¹, or the crisp R/ℤ) into Π♭_dR Ê_ω = ʃg for Ê_ω = BU(1)_conn is trivial, and so is card 116's group on it. General lemma: a discrete, connected Z with connected loop space has trivial classes at the circle. | `circle-classes`, `loops-trivial`, `Corner.ʃg-conn`, `S¹-classes-nontrivial` — `CircleClasses.agda`; `classes-trivial`, `class-group-trivial`, `classes-S¹`, `classes-U1`, `ΩΠdR≃K♭R`, `corner-not-contr` — `DeRhamU1.agda`; `q-classes`, `q-surjective`, `ΠdR≃K♭R₂` — `DeRhamU1Lift.agda`; `flatΛ¹-of-B`, `flatΛ¹-of-connected`, `no-B-D₀` — `Cohesion/FlatLambdaNecessary.agda` (supporting) | [143](../agda/cards/143-de-rham-free-U1.md), [199](../agda/cards/199-flat-lambda-necessary.md) | Restricted: only the U(1) clause (the closed-manifold clause stays cited); the surjectivity on classes and the corner ≃∙ K(♭ℝ,2) are proved since Step 1. No de Rham hypothesis. Since card 199, `Infinitesimal` (♭Λ¹ = ∗) is proved necessary for step (B) of card 118 through which this instance runs: ♭BR_conn ≃ K(H,1) implies ♭Λ¹ = ∗ given d₀ ∘ ε = 0 (`flatΛ¹-of-B`); whether the clause can be reached otherwise is open. | generated (`scripts/ledger.py`): Myers' form classifiers, Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 §3.3 (exactness of the class sequences from the fracture squares; Stage 6's hypotheses) | exact_left, square, exact_right, ker_q on π₀(X → −), for every test type X; since Stage 15 as groups (generic, with B²G) and as abelian groups at G = BU(1)_conn, with Be = Being(X). | `square`, `exact-right`, `ker-q→`, `ker-q←`, `exact-left→`, `exact-left←` — `ClassSequences.agda` (pointed sets) and `ClassGroups.agda` (groups); `LoopClasses`, `β-nat`, `Cl-loop-comm` — `FibreGroups.agda`; `ΩY`, `Y₁≃BU1conn`, `Ω³Y₄≃BU1conn` — `DeloopU1.agda`; `U1-hexagon`, `Being≃Be`, `β-θ`, `β-A`, `β-q`, `β-ch`, `β-d`, `β-j` — `ClassesU1.agda`; `Stage6Hexagon` — `HexagonRecord.agda`; card 197's Synthesis on it: `U1-Hexagon`, `U1-gaugeFixed-exists` — `Cohesion/HexagonU1Bridge.agda` ([card 204](../agda/cards/204-rebase-conn-hexagon.md)) | [113](../agda/cards/113-class-sequences.md), [115](../agda/cards/115-delooped-hexagon.md), [116](../agda/cards/116-class-groups-U1.md), [204](../agda/cards/204-rebase-conn-hexagon.md) | Restricted: unstable. Abelian groups at U(1) (card 116); the Agda instance of Stage 6's `Hexagon` is a cross-system correspondence with Lean cards 54–60, not a formal discharge of their hypotheses. | generated (`scripts/ledger.py`): Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 §3.3.1 (J(X) := im(π₀𝓔_ω(X, LeftCorner) → π₀Being_ω(X)); "equivalently … the image of the flat classes that the regulator sends to zero"); Thm unit (i) J(X) = ker θ_* ∩ ker 𝔸 | J(X) as the image of the left corner, characterized both ways. | `inJ`, `J-ker`, `ker-J`, `inFlatKer`, `J→flat`, `flat→J` — `ClassSequences.agda`; `link`, `Transfer`, `J-link` — `HexagonLink.agda`; `BRconn≃G∞`, `K♭R≃♭G∞`, `key`, `J→Φ`, `Φ→J`, `J≃im`, `im≅quotient`, `Divisibility.H¹-div`, `Divisibility.J-div` — `Cohesion/FlatHolonomyJ.agda`; `J-Be`, `J≅quotient` — `Cohesion/JGroup.agda`; `flatΛ¹-of-B` — `Cohesion/FlatLambdaNecessary.agda` (supporting) | [114](../agda/cards/114-flat-holonomy-J.md), [117](../agda/cards/117-flat-holonomy-n1.md), [118](../agda/cards/118-flat-holonomy-J-U1.md), [119](../agda/cards/119-J-divisible.md), [130](../agda/cards/130-J-group-Be.md), [199](../agda/cards/199-flat-lambda-necessary.md) | Restricted: unstable; a subgroup of the abelian group Being(X) at U(1) since Stage 15 (card 116). **Flagged:** "J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)" is not given. At n = 1 it is proved since Stage 16 (card 118, `FlatHolonomyJ.agda`): G∞ ≃ BR_conn, ♭G∞ ≃ K(♭ℝ,1), ker j = im H¹(X; ℤ), so J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) for every X, without de Rham. For n ≥ 2 it stays flagged (Deligne objects, deferred). J(X) is divisible with R a ℚ-algebra (card 119). Since the Stage 16 review, card 118's J(X) is the image of card 116's homomorphism j_* in Be(X), through a crisp pointed equivalence BU(1)_conn ≃ Ω³Y₄ compatible with σ, π∞ and j (`J-link`); since Stage 17 the quotient isomorphism holds as groups with Be(X)'s structure (card 130, `JGroup.agda`, with the H-map lemma `EMMaps.H-map`). Since card 199, ♭Λ¹ = ∗ is proved necessary for step (B), ♭BR_conn ≃ K(♭ℝ,1) (`flatΛ¹-of-B`). | generated (`scripts/ledger.py`): Myers' form classifiers, Myers' form classifiers (the data Λᵏ, d), R a ℚ-algebra, characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 §2.3.1, the intrinsic cell ("It is an equivalence precisely when c_ω is, that is, precisely when π₁(G)=0. The worked U(1) computation of §… is this cell, with c_ω the exponential covering."); §2.4.4, 9 Dec ("π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is the universal obstruction to lifting a G-bundle along ρ. The invariant is $E=\pi_1G$, with which this group coincides when $\pi_1(G)$ is cyclic."; 2 Dec: "E = π₀ hofib(…) ≅ …"); 2 Dec: "In every case $E$ is the lowest homotopy group of the fiber of the comparison and $k$ is its degree. The invariant the tower carries forward, in \eqref{eq:halting} and Definition~\ref{def:reg-inter}, is $E$, the group of which the class is the identity; $\pi_0\hofib\cong\mathrm{Hom}(E,E)$ coincides with it when $E$ is cyclic." | For every map q of classifiers: the intrinsic cell (the unit whiskered by π_ω^*) is invertible exactly when q is an equivalence (card 156). For every crisp G with connected shape: for the universal cover BG̃ → BG (pullback of the 2-connected cover of ʃBG), the cell is invertible exactly when π₁(ʃG) is trivial (card 166); for G a closed manifold, π₁(ʃG) is π₁ of its homotopy type (cited, card 167). At U(1): the intrinsic cell (BR → BU(1), test object ʃBU(1) ≃ K(ℤ,2)) is not invertible; the extracted E is ℤ, with the class of the shape unit (id_{π₁G}) going to 1. Pointed self-maps of K(ℤ,2) are classified by ℤ. | `cell-not-invertible`, `E`, `E≃ℤ`, `e₁↦1`, `E-nontrivial`, `K-not-contr`, `fib≃` — `ExtractE.agda`; `EM₁→∙≅`, `K₂→∙K₂≅ℤ`, `id↦1` — `EMMaps.agda`; `ηcov-invertible≃equiv`, `cover-not-invertible` — `Cohesion/TowerMechanisms.agda`; `cω`, `intrinsic-cell≃π₂`, `intrinsic-cell≃π₁`, `Instances.u1-not-silent`, `Instances.R-silent` — `Cohesion/GeneralG.agda`; `cover-equiv≃π₁` — `UniversalCover.agda`; `K₂→∙K₂≅Hom`, `id↦id`, `H²≅Hom`, `fundamental-class↦id` — `EMMapsGeneral.agda`; `π₂≅π₁`, `ʃBG-1conn`, `E-H²≅Hom`, `E-obstruction↦id` — `Cohesion/EGeneral.agda`; `fibʃq-conn`, `E≅π₂`, `fib≃`, `π₀hofib≅Hom`, `π₀hofib≅H²`, `obstruction↦id` — `ExtractEGeneral.agda`; `U1-E≅π₂`, `U1-π₀hofib≅Hom` — `Cohesion/ExtractE.agda` | [124](../agda/cards/124-intrinsic-cell-U1.md), [156](../agda/cards/156-intrinsic-cell-criterion.md), [165](../agda/cards/165-universal-cover.md), [166](../agda/cards/166-general-G.md), [177](../agda/cards/177-E-general.md), [188](../agda/cards/188-extraction-general.md) | Restricted: "It is an equivalence precisely when c_ω is" is proved for every q (card 156, Step 2), and "precisely when π₁(G)=0" for every crisp G with π₁ read as π₁(ʃG) (card 166, Step 4); H²(ΠBG; π₂ΠBG) ≅ Hom(π₂ΠBG, π₂ΠBG) with the obstruction class ↦ id, and π₂ΠBG ≅ π₁ΠG, for every crisp G with connected shape (card 177, Step 10a); beyond U(1) (Step 2 of 3 December, card 188): for every comparison q with ʃBG̃ 2-connected and ʃBG 1-connected, the fiber of Πq is connected with π₁ ≅ π₂ΠBG (the new E, k = 1), and at a discrete test object K(A,2), π₀hofib ≅ H²(ΠBG; A) ≅ Hom(π₂ΠBG, A) with the obstruction class ↦ id; instantiated at U(1) with no hypothesis; at SO(3) E ≅ ℤ/2 (card 189, cited shape; listed under the cited SO(3) row, not here; likewise `manifold-cell≃π₁` and `S³-silent` are listed only under the cited closed-manifold row, item 3 after the review of #55–#58), the π₀hofib form there needs K(ℤ/2,2) discrete, not proved; only the universal-cover case (k = 1, ΠD' 2-connected) of "The class of a general comparison"; **paper finding (Step 1 of 3 December), addressed in the 9 December text:** the 2 December display "E = π₀hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G)" named π₀hofib E, while E = π₁G; they differ when π₁G is not cyclic (π₁G = ℤ² gives Hom ≅ ℤ⁴); the 9 December display drops "E =" and adds "The invariant is E = π₁G", as proposed; the cell's components (restriction maps), not the 2-morphism of ∞-toposes. Class (a). | generated (`scripts/ledger.py`): characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 Rem classifying-objects-status ("a classifier that is not simply connected cannot enter with its intrinsic cell silent") | For every crisp G with connected shape: if π₁(ʃG) is not trivial, the intrinsic cell of the universal cover is not invertible. Instances: U(1) (not silent), the additive line R (silent), any G whose underlying manifold is the 3-sphere (silent, with the cited shape hypothesis; `S³-silent` is listed under the cited row "P1 §2.3.1 … for G a closed manifold", not here). | `not-simply-connected→not-silent`, `Instances.u1-not-silent`, `Instances.R-silent` — `Cohesion/GeneralG.agda` | [166](../agda/cards/166-general-G.md) | **Restricted** (since the audit of 82a1779): π₁(G) is read as π₁(ʃG); that this is the topological π₁ of a Lie group is the cited hypothesis `ClosedManifoldShape` (card 167), not used by the row. | generated (`scripts/ledger.py`): characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 Rem shape-corner-identification ("Π𝐁G_conn ≃ 𝐁(ΠG), which agrees with the discrete 𝐁^{k+1}E only when ΠG is itself an Eilenberg–MacLane space K(E,k)") | For every crisp connected BG: ʃBG is a delooping of ʃG, and if ʃBG ≃∙ K(E, k+1) then ʃG ≃ K(E, k). | `ʃG≃ΩʃBG`, `shape-corner-only-when` — `Cohesion/GeneralG.agda` | [166](../agda/cards/166-general-G.md) | Restricted: BG in place of BG_conn (the two have the same shape at U(1), card 111; for non-abelian G that needs 𝔤-valued form classifiers). | generated (`scripts/ledger.py`): crisp Id-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 Lem coefficient-truncated (lem:coefficient-truncated), n = 1 | Ω^∞Γ(♭Ê) ≃ Ω^∞ΓÊ ≃ 𝐁U(1)^disc: ♭♭BU(1)_conn ≃ ♭BU(1)_conn ≃ K(♭U(1),1); π_k = 0 for k ≥ 2; π₂(reg^intra) = 0, with target π₂(ʃBU(1)_conn) ≅ ℤ. | `Γ♭≃Γ`, `ΓÊ≃B♭U` — `CoefficientTruncated.agda`; `isGroupoid-ΓÊ`, `π-vanish`, `reg∙`, `reg-π₂-zero`, `Φʃ` — `Cohesion/RegIntraU1.agda`; `flatΛ¹-of-ΓÊ`, `no-ΓÊ-D₀` — `Cohesion/FlatLambdaNecessary.agda` (supporting) | [128](../agda/cards/128-coefficient-truncated.md), [199](../agda/cards/199-flat-lambda-necessary.md) | Restricted: unstable, n = 1; Γ is ♭ on crisp data. Since card 199, the cited ♭Λ¹ = ∗ is proved necessary: ♭BU(1)_conn ≃ K(H,1) implies it given d₀ ∘ ε = 0 (`flatΛ¹-of-ΓÊ`), and the form data with Λᵏ = ℝ, d₀ = d = 0 refute the conclusion (`no-ΓÊ-D₀`). | generated (`scripts/ledger.py`): Myers' form classifiers, Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 Prop "Stability is a property of the seeding mechanism" (prop:stability-mechanism), at U(1) | (i) The intrinsic cell of card 124 in a context D of pass data has E_D ≃ (D → ℤ), and the class of the shape unit is the constant 1: independent of the pass and of the accumulated data. (ii) The relational datum depends on the accumulated section: for a family over S¹ ≃ ʃU(1) with monodromy, it is contractible for one section and empty for another. | `curry-fib`, `cell-pass`, `E-pass≃`, `shape-class-constant`, `datum-trivial-at`, `datum-empty-at` — `Cohesion/Stability.agda` | [134](../agda/cards/134-stability-mechanism.md) | Restricted: (i) at U(1); (ii) a witness; "once discharged it remains discharged" rests on card 127, the resolution algorithm is not formalized. | generated (`scripts/ledger.py`): characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P1 Lem "Failure modes of the compactness condition" (lem:compactness-failure), part (iii) | The vector factor: ʃRᵐ ≃ 1; the cell along X × Rᵐ → X is invertible at every discrete family (no class); π₀(X → ʃRᵐ) is trivial (no charge). | `ʃRᵐ-contr`, `vec-const`, `proj-cell`, `proj-cell-invertible`, `no-class`, `no-charge` — `Cohesion/VectorFactor.agda` | [135](../agda/cards/135-vector-factor.md) | Restricted: part (iii) only; (i) and (ii) are out of reach (table below). P1 takes G ≅ K × ℝᵐ and the flat-output continuum H¹ ⊗ ℝᵐ; the formal statement is about the undelooped projection X × Rᵐ → X, and `no-charge` is immediate from ʃRᵐ ≃ 1. | generated (`scripts/ledger.py`): none beyond Cubical Agda | (a) restricted |
| P3 Cor "Φ and the regulator close the pass on different data" (cor:phi-vs-reg), at U(1) | reg^intra is zero on π₂ while Φ : ℤ ≅ π₂(ΠÊ); Φ does not factor through reg^intra. 9 Dec: "Together they discharge the two obligations of a pass: $\regintra$ returns the shape datum that seeds the next obstruction, and $\Phi$ returns the class that cancels the one which seeded this one." Since card 209, both obligations in one statement at U(1) on C_N: test datum of winding n, its class in π₀(C_N → ʃU(1)), the Synthesis lift (flat), the cell's [η]_O = n, Φ(−n) cancelling it on 2-cells, reg^intra(σ♭) = p seeding the next Synthesis. Since card 210, one composite: the charge read off the cell is the winding of an R-valued lift of the state the Synthesis map produces (P2 Def 6.9 in cohesive form). | `reg-π₂-zero`, `Φʃ`, `no-factorization` — `Cohesion/RegIntraU1.agda`; `pass-U1`, `PassU1`, `section-of-contr`, `reg-A`, `Bc-contr`, `synth` — `Cohesion/PassU1.agda`; `LiftR`, `liftθ`, `wind`, `windℤ`, `wind-liftθ`, `π₀Lift≅ℤ`, `gN-class` — `Cohesion/LiftU1.agda`; P3 Rem flatness-holds (no row of its own): `♭g-contr`, `crisp-Cyc-null`, `curvature-zero`, `flat-crisp`, `residual-zero`, `F-retract` — `Cohesion/CurvatureU1.agda` | [129](../agda/cards/129-phi-vs-regulator.md), [209](../agda/cards/209-pass-u1.md), [210](../agda/cards/210-lift-u1.md), [211](../agda/cards/211-curvature-corner-U1.md) | Restricted: U(1), unstable; the other half (reg returns the shape datum) is the roundtrip, cards 62 and 120. Card 209's chain runs through one state, Synth p = [f₀], and a lift of f₀ along BR → BU(1); the winding labels the lift, not the class (card 209, "The missing link (closed by card 210)"). P3 Rem flatness-holds' "♭_dR Ê evaluated there vanishes identically" holds for crisp (global) data only: every crisp state over C_N is flat and has ε_O = 0 (card 211); F(C_N) = 0 as a type would force π₀(g) = 0 (`F-retract`) and needs a dimension axiom on the form classifiers that the layer does not have (card 211, "What is missing"). | generated (`scripts/ledger.py`): Myers' form classifiers, Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P3 Rem compactification-halting | "D ≅ ℝ² is contractible, so Map(D, K(ℤ,2)) ≃ K(ℤ,2), whose set of components is a point." | `plane-maps`, `K₂-null`, `diamond-maps`, `diamond-classes`, `K₂-not-contr`, `diamond-maps-not-contr` — `Cohesion/DiamondClasses.agda` | [150](../agda/cards/150-diamond-classes.md) | D is R × R on the synthetic line; "contractible" is shape-contractible. | generated (`scripts/ledger.py`): characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) as stated |
| P1 Rem flat-vs-charge | "for ΠX ≃ S¹ and Ω^∞Ê_ω ≃ 𝐁U(1)_conn its components form Hom(π₁(X),U(1)) ≅ U(1)": ∥S¹ → ΓÊ∥₂ ≅ ♭U(1); generically ∥S¹ → K(A,1)∥₂ ≅ A | `EM₁-HSpace`, `S¹-classes-EM₁` — `EM1Classes.agda`; `flat-output-classes` — `Cohesion/FlatOutputU1.agda`; `flatΛ¹-of-constant-classes` — `Cohesion/FlatLambdaNecessary.agda` (supporting); `R-not-discrete`, `♭U1-nontrivial` — `Cohesion/LineNotDiscrete.agda` (supporting) | [151](../agda/cards/151-flat-output-classes.md), [199](../agda/cards/199-flat-lambda-necessary.md), [200](../agda/cards/200-line-not-discrete.md) | X = S¹; "a continuum" interpretive (♭U(1) is the discrete group). Since card 199, ♭Λ¹ = ∗ is proved necessary for the holonomy reading: if all constant loops lie in one class, ♭Λ¹ = ∗ (`flatΛ¹-of-constant-classes`). **R = ℤ** (audit of 82a1779): characteristic 0 and R♭ exclude a discrete line (`R-not-discrete`, card 200), and with R a ℚ-algebra ♭U(1) is nontrivial (`♭U1-nontrivial`). The row's own axioms do not include the ℚ-algebra axiom and are not shown to exclude ♭R ≅ ℤ, which would make ♭U(1) trivial and the paper's "≅ U(1)" a statement about the trivial group; the row stays restricted on this account too. | generated (`scripts/ledger.py`): Myers' form classifiers, Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |
| P2 Main Theorem (iii) (thm:main (iii)), at U(1) | "At the U(1) level the composite of reg^intra with the rationalization K(ℤ,2) → K(ℚ,2) of its target is null-homotopic": for every homomorphism r : ℤ → ℚ, reg^intra (card 128) followed by ʃBU(1)_conn ≃∙ K(ℤ,2) and K(r,2) is merely pointed null-homotopic. Proved on finitely generated groups: for every finite direct sum of cyclic groups A' and every ψ : A' → ♭U(1), the composite restricted along K(ψ,1) is merely null. Proof: the composite is null on the cover K(♭ℝ,1) (ʃBℝ ≃ 1); pull the cover back along ψ; the kernel ♭ℤ gives λ : ♭ℤ → ℚ; it extends to the pull-back by explicit division in ℚ; the null criterion (card 174) concludes. No choice. | `MainThm-iii`, `rationalized-reg` — `Cohesion/RationalRegulator.agda`; `rreg`, `rationalized-reg-factors`, `rreg-cover-null`, `MainThm-iii-fg`, `MainThm-iii-torus` — `Cohesion/RationalRegulatorProof.agda`; `fincyc-extends`, `cyclic-extends`, `prod-extends`, `ℚ-div` — `FGExtension.agda`; `null-criterion` — `NullCriterion.agda` | [172](../agda/cards/172-rational-regulator.md), [174](../agda/cards/174-null-criterion.md) | Restricted: on finitely generated groups (A' = ℤ² is the torus, H²(T²;ℚ) = ℚ, so not automatic). The case A' = ♭U(1) needs Baer's theorem and is not a target (decisions of 3 Dec). r is any homomorphism (the library has no ℤ → ℚ); merely null. **What is restricted, exactly** (audit of 82a1779): `MainThm-iii-fg` restricts `rreg`, the map on ♭BU(1) ≃ K(♭U(1),1), along K(ψ,1). P2's composite lives on ♭BU(1)_conn = Γ(♭Ê) and equals `rreg` after ♭BU(1)_conn → ♭BU(1) (`rationalized-reg-factors`). So the row covers P2's composite only through that factorization: a map K(A',1) → ♭BU(1)_conn whose image in ♭BU(1) is K(ψ,1) has null rationalized regulator. That every pointed map from K(A',1) to ♭BU(1)_conn arises this way (♭BU(1)_conn ≃ ♭BU(1), `♭fstU` in `FlatHolonomyJ.agda`) needs ♭Λ¹ = ∗ (`Infinitesimal`) and is not used, so the statement on ♭BU(1)_conn itself is not formalized. Since #61 the row uses no `Infinitesimal`; it uses `FormData`, which defines BU(1)_conn. | generated (`scripts/ledger.py`): Myers' form classifiers (the data Λᵏ, d), characteristic 0, crisp Id-induction, crisp S¹-induction, crisp truncation-induction, crisp ♭-induction, real cohesion R♭ (←), real cohesion R♭ (→) | (a) restricted |

### Specified, not formalized (Stage 16 audit)

These paper statements have a card whose formal statements are only **(b) specification** (the
paper's object defined faithfully, nothing proved about it) or **(c) restatement** (true by
definition or by a generic library fact). They are **not counted** as formalized; the summary lists
them in the "specified" column. Each card's audit section gives the class of every formal
statement next to the paper sentence.

| Paper and location | Sentence | Agda name(s) and file | Card | Classes |
|---|---|---|---|---|
| P1 §2.3.1, base-change cells | "On sections at a datum X of 𝓔_dSt/D it is the restriction map Γ_{/D}(X) → Γ_{/D′}(q^*X), and it is invertible at X exactly when every section of X over D′ extends uniquely over D." | `cell`, `invertibleAt`, `extends-uniquely`, `equiv→cell-invertible`, `cell-invertible-all→equiv` — `TowerCells.agda`; `η`, `ΓΠ`, `η-on-sections` — `TowerMechanisms.agda` | [123](../agda/cards/123-promotion-and-cells.md), [155](../agda/cards/155-mechanisms-of-obstruction.md) | (b) cell; (c) extends-uniquely, the definition of isEquiv. The Yoneda statement (invertible at every X iff q is an equivalence) is (a) but generic; it is not P1's sentence. |
| P1 Def mech-obs-gen (Mechanisms of Obstruction Generation) | "For a map q : D′ → D of classifying objects, with c_q … the étale geometric morphism it induces, the cell of q is the unit η_q : id ⇒ (c_q)_* c_q^*. On sections at a datum X … it is the restriction map …" Mechanism 1: "the cell of the universal cover, evaluated on π_ω^*"; Mechanism 2: "the cell of a map q that compares the classifier of the data the tower has accumulated with the classifier the product requires of them … Three kinds occur in this series … η_rel_X : π_𝔸^* X₂ ⇒ π_𝕊^* X₁"; test objects "X_G := Disc K(π₁(G),2)"; "[η] ∈ π₀(hofib(Γη_X))" | `η`, `ΓΠ`, `η-on-sections`, `ηInvertible`, `obstruction-classes`, `π*`, `ηcov`, `Cmp`, `sections-are-comparisons`, `ηrel`, `NodeMap`, `nodeMap`, `testObject` — `Cohesion/TowerMechanisms.agda` | [155](../agda/cards/155-mechanisms-of-obstruction.md) | (b) definition; (c) η-on-sections. Step 2. |
| P3 Def forward-arrow (Causal Forward Arrow) | "When the generative tower appends a new slice … it creates a causal forward arrow … where A = Vac_{ω_n} and B = Vac_{ω_{n+1}} denote the respective vacuum states, the terminal objects of the two levels. The topological obstruction the tower must discharge at this transition is … the functorial Beck–Chevalley base-change 2-cell η, of either mechanism" | `ForwardArrow` (`Vac₀`, `Vac₁`, `slice`, `arrow`, `Vac₀-terminal`, `Vac₁-terminal`, `cellη`) — `Cohesion/TowerInternal.agda` | [159](../agda/cards/159-forward-arrow.md) | (b) definition. Step 2. |
| P1 Def being-becoming (Being and Becoming) | "Let Being_ω := Stab(𝓔_ω), and let Becoming_ω := {A ∈ Stab(𝓔_ω) \| the counit ♭A → A is an equivalence} … Being_ω(X) := 𝓔_ω(X, Ê_ω), Becoming_ω(X) := 𝓔_ω(X, ΠÊ_ω) … these are abelian groups" | `Being`, `isBecoming`, `Becoming`, `Being-at`, `Becoming-at`, `♭Sp`, `ʃSp`, `0Sp-becoming` — `Cohesion/StableLayer.agda`; `ΩSpectrum`, `classesAb`, `classes≅` — `Spectra.agda` | [162](../agda/cards/162-being-becoming.md), [160](../agda/cards/160-spectra.md), [161](../agda/cards/161-flat-shape-spectra.md) | (b) definition; (a) generic: the classes form an abelian group. Step 3. |
| P1 Rem no-curvature-detection (Where curvature is recorded) | "Any functor factoring through either modality is therefore unable to register θ(𝒪), and Theorem~\ref{thm:unit} holds for every choice of section for that reason." | `A-blind`, `θ-gap`, `residual`, `A-S` — `Cohesion/Stage6Port.agda` | [168](../agda/cards/168-stage6-port.md) | (c): a map factoring through A takes the same value on O and S_h A O, while θ differs by the residual; true by the definitions. Step 4. |
| P2 Def preFA (Prefactorization Algebra) | "For each open set U ⊆ X, a cochain complex F(U) … For each configuration of pairwise disjoint open subsets U₁, …, U_m ↪ V …, a structure map … Unitality: F(∅) ≃ k … Associativity" | `PreFA`, `discrete` — `CFA/Prefactorization.lean` | [173](../cards/173-prefactorization.md) | (b) definition, on the causal interval site, valued in k-modules (degree 0). Step 9. |
| P2 Def lcFA (Locally Constant Factorization Algebra) | "for any inclusion U ↪ V of open contractible subsets of M, the structure map F(U) → F(V) is a quasi-isomorphism" | `PreFA.IsLocallyConstant`, `discrete_locallyConstant` — `CFA/Prefactorization.lean` | [173](../cards/173-prefactorization.md) | (b) definition (the local-constancy condition), degree 0; the discrete model satisfies it. Step 9. |
| P2 Def FA (Factorization Algebra) | "for any open cover {U_i} of V that is a Weiss cover …, the canonical map from the Čech complex of F to F(V) … is a quasi-isomorphism" | `CI.iInter`, `cechSimplicial`, `cech`, `PreFA.IsFactorization`, `cechExtraDegeneracy`, `cech_quasiIso_of_finite` — `CFA/Factorization.lean` | [181](../cards/181-factorization-algebra.md) | (b) definition, degree 0, on the causal interval site: the Čech complex as Mathlib's alternating face map complex, Mathlib's `QuasiIso`; "multiplicative for disjoint unions" is carried by the binary maps (no disjoint unions on the site). (a) for covers containing V, so every finite causal cover. Step 10a (c). |
| P1 Def minimal-resolving (promotion datum) | "The minimal resolving classifier of the pair (ω₁,ω₂) is the product A_{ω₁} × A_{ω₂} … The promotion datum is the relational obstruction …: the homotopy fiber of the relational cell at the data the tower has accumulated"; "When the accumulated data extend over the product, the promotion datum is trivial" | `product-universal`, `s`, `promotion-datum`, `datum-trivial`, `TowerSpec` — `TowerCells.agda`; `Cmp`, `fiber-s`, `cell-s-invertible`, `passive`, `passive-Cmp` — `Cohesion/PromotionPassive.agda` | [123](../agda/cards/123-promotion-and-cells.md), [214](../agda/cards/214-two-level-run.md) | (b) promotion-datum, TowerSpec; (c) product-universal, datum-trivial. Item 4 after the paper pass of 9 December (card 214): the object of comparisons `Cmp`; the fibre of s is the path space of A₂; on families of n-types with A₂ (n+1)-connected the cell of s is invertible and the promotion datum contractible at every accumulated section (the passive case); the U(1) → SU(2) run is in the SU(2) row. |
| P1 Prop "The relational obstruction is carried by the data" (prop:mu-eta) | "At a promotion the comparison μ_{ω₁,ω₂} is an equivalence …, and so is every cell formed from the classifiers alone: the Cartesian square … detects nothing, and neither does the mate along μ. The relational cell η_rel is therefore carried by the accumulated test data, and it is non-invertible exactly where those data do not extend over the product." | `μ` — `Cohesion/TowerContexts.agda`; `μ-mate-invertible`, `cartesian`, `ηrel`, `helix-not-invertible`, `passive-invertible` — `Cohesion/TowerMechanisms.agda`; `extends-uniquely`, `datum-trivial` — `Cohesion/TowerCells.agda` | [157](../agda/cards/157-mu-eta-internal.md), [121](../agda/cards/121-slices-as-contexts.md), [123](../agda/cards/123-promotion-and-cells.md) | (c): the paper's proof is "Since μ is an equivalence … The remaining statements are Definition". μ-mate-invertible and cartesian are definitional; "non-invertible exactly where the data do not extend" is the definition of isEquiv. Non-vacuity (Step 2): the relational cell between the helix and constant ℤ is not invertible. |
| P1 Def reg-inter (the inter-node regulator) | 2 Dec: "extract by the long exact sequence the invariant $E$ (the lowest homotopy group of the fiber of the comparison, whose identity is the class in $\pi_0\hofib(\Gamma\eta_X)\cong\mathrm{Hom}(E,E)$, …) for the cell $\eta$ seeding level $\omega_{n+1}$ at its test object $X$ … and deloop until (halting) holds — is the inter-node regulator reg^inter : Γ(♭Ê_{ω_n}) ↦ ΠÊ_{ω_{n+1}}. It is an assignment between levels rather than a morphism in a single topos: it carries the discrete output of one tower level to the topological input of the next." | `Extraction` (fields `E`, `k`, `π₀≃Hom`, `cls`, `cls↦id`), `regInter`, `regInter-halts`, `halting-U1` — `TowerRegulator.agda` | [125](../agda/cards/125-halting-and-reg-inter.md) | (b) Extraction, regInter; (c) regInter-halts and halting-U1 (card 97 instantiated). `Extraction` carries E with π₀ ≅ Hom(E, E) and the class ↦ id_E, as the 2 December text says (closes card 125's old `E≃π₀`). Formally a morphism over the product context into pointed types. Resolved, no paper change: a difference of presentation, not a paper error (card 125, note of the audit of 82a1779); the candidate rewording on card 125 is offered for the reader only. |
| P1 Principle "Boundary Realization" (prin:boundary-realization) | The selection rule of the tower: relational instabilities resolve through boundary conditions, on the base or on the data, that restore compactness. | — (recorded, not formalized) | — | framework axiom (Stage 26 review, decision 4) |
| P3 Def inhabited (Inhabited Identity Type) | "An identity type Id_A(a,b) is inhabited if there exists a proof term p : Id_A(a,b) …; inhabitation is never at issue for a loop type" | `Inhabited`, `isPropInhabited`, `loop-inhabited`, `loop²-inhabited`, `class-not-inhabitation` — `Inhabited.agda` | [149](../agda/cards/149-inhabited.md) | (b) definition |
| P3 Def identity-type (Semantic Identity Type in DCCT) | "the \emph{identity type} $\mathrm{Id}_A(a, b)$ has the semantic interpretation of the homotopy pullback $\{a\}\times^{h}_{A}\{b\}$, the fiber over $(a,b)$ of a path object $A^{I}\to A\times A$ …; a manifold is $0$-truncated, so its identity types are propositions" | `PathObj`, `endpoints`, `diag≃PathObj`, `HPullback`, `IdSem`, `IdSem≃Path`, `fiber-endpoints≃Path`, `set-Id-isProp` — `IdentityType.agda` | [194](../agda/cards/194-identity-type.md) | Internal reading; the clause for discrete A = Disc S (the topological path space of \|S\|) concerns the model and is not formalized. | (b) definition |
| P3 Def spec (The charge of a level) | "$\Gau(P)=\Gamma(\mathrm{Ad}\,P)$ its smooth gauge group … The \emph{charge} of the level is $\mathrm{Spec}(\hat{\mathbb{E}}_\omega) := \pi_0\bigl(\Gau(P)\bigr)$ … When $G$ is abelian, or when $P$ is trivial, … $\mathrm{Spec}(\hat{\mathbb{E}}_\omega)=[X,G]$" | `Spec`, `Spec-trivial`, `Spec-is-H¹`, `Spec-U1-S¹`, `Spec-U1-group` — `ChargeOfLevel.agda` | [195](../agda/cards/195-charge-of-level.md) | Ad P a type family, Γ its sections, π₀ the set truncation; smoothness and P itself are not formalized. The U(1) value on S¹ is card 82's (P1 Lem large-gauge-charge). | (b) definition |
| P2 Def complex-B (The IR Complex B) | "the tangent complex of the flat sector … ℋ¹⊗𝔤 together with its antifield double … ∂_free is the restriction of Q_free … and it vanishes there" | `complexB`, `dB`, `QBV_inclBV`, `dB_eq_zero`, `complexB_is_target` — `SDR/ComplexB.lean` | [154](../cards/154-complex-B.md) | (b) definition |

The 22 rows of class (b) or (c) found by the audit of cards 0–117 stay in their tables (Class column) and are listed in the changes note above. Cards 121 and 122 are also specifications (audit sections there). They accompany Lean rows (P1
§2.1, §2.2, §2.4.3, eq. (laxator), Rem 2.1.1) whose own class is assessed with cards 1–117.

### Out of reach (no formalized form)

One row per P1–P3 statement with no formal statement at all, naming the theory it is missing.
These are the summary's "out of reach" column.

| Paper and location | Statement | Missing theory | Class |
|---|---|---|---|
| P1 Lem "Failure modes of the compactness condition" (lem:compactness-failure), parts (i) and (ii) | (i) non-compact base, continuous spectrum, failure of finite-dimensionality; (ii) non-compact semisimple part, no invariant fiber metric | (i) spectral theory of Laplacians on non-compact manifolds (compact resolvent, continuous spectrum); (ii) invariant forms on non-compact semisimple Lie algebras and gauge-covariant operators on ad P (part (iii) is counted, card 135) | — |
| P2 quantum BV pushforward | δ + ħΔ_BV and its homological perturbation | the pushforward along a Lagrangian with a gauge-fixing fermion, and the homological perturbation for δ + ħΔ (cited, Cattaneo 2026); the BV Laplacian, Δ² = 0, the BV relation and Berezin integration with odd Stokes are proved on the odd model (card 180, supporting) | — |

### Pending: definitions not yet stated, and author's claims in remarks (Step 0 audit)

Step 0 of the build order (`SurveyStage26.md` §6; remark audit in [`RemarkAudit.md`](RemarkAudit.md)).
These are P1–P3 statements with no formal form yet, each assigned to the step that states it.
Definitions become "specified" when stated faithfully (Stage 26 review, decision 1); claims become
counted when proved. Not counted.

| Paper and location | Statement | Route | Step | Class |
|---|---|---|---|---|
| P1 Rem left-corner-real | for ordinary differential cohomology the left corner is Hⁿ(X; ℝ) (n = 1: card 118) | spectra (Step 3) and higher Deligne objects from the form classifiers Λⁿ: Ê_U(1)'s deloopings Y_k reach Ĥ² only | 5 | author's claim |
| P2 Rem antifield-scope | on a base of dimension ≥ 2 the curvature sector is non-zero and the Koszul–Tate map no longer vanishes | Lean algebra | 6 | author's claim |
| P2 Rem concat-is-product | "every disjoint pair of nonempty intervals is causally ordered … so concatenation supplies exactly the structure maps that the disjointness indexing requires, and F is a factorization algebra in the sense of Definition def:FA" | the (∞,1)-layer (Step 10); degree 0 and the discrete model are proved (card 182; `discrete_isFactorization`, `PreFA.isFactorization_of_isLocallyConstant` — `CFA/LocalToGlobal.lean`), but the row waits for Step 10 (decisions of 3 Dec) | 10 | author's claim |
| P2 Rem reg-role-in-HPL | at the U(1) level reg^intra carries no rational content (Thm main (iii)) | rational (ℚ-localization) | 8 | author's claim |
| P3 Rem postnikov-staging | one Postnikov layer per node; at ΠX ≃ S^k, π₀Gau(P) = [X,G] ≅ π_k(G) (H-space form: cards 92, 93, 100) | general G; the SU(2) bottom stage (k = 3, corner K(ℤ,4)) is proved from the cited shape hypothesis (card 175, Step 10a) | 4 | author's claim |

### Not targets (interpretive; metatheoretic)

Stage 26 review, decision 4: interpretive sentences (physical identifications) and metatheoretic
ones are not formalization targets. Remarks of these classes are listed in
[`RemarkAudit.md`](RemarkAudit.md). Not counted.

| Paper and location | Statement | Route | Step | Class |
|---|---|---|---|---|
| P1 §3.2.1 (Extraction) | "Physically, this isolates the connection forms on trivial bundles." | — | — | interpretive |
| P3 §6, the directed HoTT comparison, apart from Rem 6.3 (card 142) | which foundation suffices (dHoTT vs. DCCT); Rem 6.3 is counted | — | — | metatheoretic |
| P2 Main Theorem (iii) on all of ♭U(1) | the null-homotopy without restriction to finitely generated groups: it needs a homomorphism ♭ℝ → ℚ with 1 ↦ 1, Baer's theorem (choice); no choice-free version exists (card 172) | — | — | needs choice |

### Cited theorems restated in P1–P3 (cited hypothesis; not formalization targets)

Stage 26 review: theorems of others that the papers restate are never targets. Each enters as a
cited hypothesis, stated in the definitions it uses (the HCT inventory of `SurveyStage26.md` §3
says which of those definitions exist), and the author's statements that use it are proved
conditional on it. Not counted.

| Paper and location | Statement | Agda name(s) and file | Depends on | Class |
|---|---|---|---|---|
| P2 Thm "Lurie" (thm:Lurie-equiv) | E₁-algebras in Ch(k) ≃ locally constant factorization algebras on ℝ (Lurie, Higher Algebra, Thm 5.4.5.9) | not yet stated | **Lurie 2017, HA Thm 5.4.5.9**. Stating it needs ∞-operads over Assoc/E₁, E₁-algebras in Ch(k) and locally constant factorization algebras (SurveyStage26 §3). P2 Prop "The causal slice is an E₁-algebra" is proved conditional on it. | — (cited theorem) |
| P2 Thm "Cubical Dold–Kan" (thm:cubical-DK) | normalized chains: cubical abelian groups with connections ≃ chain complexes (Brown–Higgins) | `CubicalDoldKan`, `CubicalAbConn` — `HDA/Connections.lean` (card [171](../cards/171-cubical-connections.md)); stated since Step 7 | **Brown–Higgins 2003** (Thm B3 ≃ B1). Stated as `Nonempty (CubicalAbConn ≌ ChainComplex AddCommGrp ℕ)`; the normalization functor is not stated. | — (cited theorem) |
| P1 §2.2 (sec:tower), the base and its derived extension (9 Dec, option C; published text); also P1 §3.1.3 (dCrit(S) "an object of the derived extension $\mathcal{E}^{\mathrm{der}}$") and P2 §1 | "Define the base topos as $\mathcal{E}_{dSt} = \mathrm{Sh}_\infty(Cart_{\Im})$. … These are the conditions of \cite[Prop.\ 4.4.8]{Schreiber2013}, verified for this site in \cite[\S 4.5]{Schreiber2013}, so $Cart_{\Im}$ is an $\infty$-cohesive site in the sense of \cite[Def.\ 3.4.17]{Schreiber2013}. … this makes $\mathcal{E}_{dSt}$ a differentially cohesive $\infty$-topos \cite[Prop.\ 3.4.18]{Schreiber2013}"; "the inclusion $Cart_{\Im}\hookrightarrow dCart$ embeds $\mathcal{E}_{dSt}$ in it fully faithfully … Right Kan extension along a cocontinuous functor of sites carries sheaves to sheaves \cite[Exp.~III, Prop.~2.3]{SGA4}, by an argument that uses only descent along covering sieves and so applies to $\infty$-sheaves \cite[\S 6.2.2]{Lurie2009}, and Kan extension along a fully faithful functor restricts back to the identity \cite[Prop.~4.3.2.17]{Lurie2009}. … its cohesion is not established there." | not stated (card [187](../agda/cards/187-site-dcart.md)); the cohesion axioms of the synthetic layer are module parameters, and Sh_∞(Cart_ℑ) is the model the paper names for them | **Schreiber, DCCT Prop 4.4.8, §4.5, Def 3.4.17, Prop 3.4.18** (cohesion of the base); **SGA 4 Exp. III Prop. 2.3, HTT §6.2.2 and HTT Prop. 4.3.2.17** (in the published text; Stacks Tag 00XT in the text of 9 December) and **Alfonsi–Young, arXiv:2307.15106, Prop 3.24** (the fully faithful embedding E_dSt ↪ E^der; Alfonsi–Young §4.1 for its differential structure). No cohesion is claimed for E^der, and no formal statement uses it; the formal disk 𝔻 is an object of Cart_ℑ (rows on Λ and the input unaffected). Re-sync of 9 December: the 2 December Lemma "The site dCart" and its Assumption, out of reach, are gone. | — (cited theorem) |

### Statements that depend on a cited hypothesis (de Rham; form classifiers; Atiyah 1957)

These P1 sentences hold in the model by de Rham's theorem. Synthetically that theorem is
[My]'s open Conjecture 3.3.8, "Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ) vanishes for
all k." So it is a cited hypothesis (Phase E), `agda/SRFormal/Cohesion/Cited.agda`, and these rows
**depend on it**. Only the hypothesis and the implication Conj 3.3.8 ⇒ de Rham are formalized, so
the rows are not counted in the summary (docs/CohesivePlan.md §5).

| Paper and location | Sentence | Agda name(s) and file | Depends on | Class |
|---|---|---|---|---|
| P1 §3.1.2 (The Gauge-Fixing Lift) | "On classes at a test object X it is surjective when X is a closed manifold, every real class having a closed representative (de~Rham's theorem), …" | `DeRhamSetting`, `DeRham`, `Conj-3-3-8`, `conj→deRham`, `GaugeFixingLink` — `Cited.agda`; conditional proof (Step 3, card [164](../agda/cards/164-closed-manifold-clause.md)): `lift-surjective`, `closed-manifold-clause`, `U1.u1-closed-manifold-clause` — `Cohesion/GaugeFixingLift.agda` | **de Rham's theorem for closed manifolds** (`DeRham`, implied by `Conj-3-3-8`). This row is now the closed-manifold clause only. Since Step 3 it is proved conditional on `DeRham` and on [My] §3.3's identification of the projection with the de Rham map (`GaugeFixingLink`, cited). Since Stage 25 the clause "π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N" is a counted row of its own (card 143), proved without this hypothesis. | — (cited hypothesis) |
| P1 eq. (u1-shape) for BU(1)_conn ([card 111](../agda/cards/111-BU1-conn.md)); P1 §3.3.2 at U(1) ([card 112](../agda/cards/112-no-section.md)) | the form classifiers Λᵏ and d : U(1) → Λ¹ | `FormClassifiers.FormData`, `FormResolution` — `Cited.agda`; [My] Lemma 3.1.5 `Λ-contractible` — `Forms.agda` ([card 109](../agda/cards/109-form-classifiers.md)); P3 Prop 2.6, Thm 4.1, Thm 3.5 and its Cors re-based on ʃBU(1)_conn (round of 9 December, [card 204](../agda/cards/204-rebase-conn-hexagon.md)): `Id²conn`, `Id²conn≃ℤ`, `classConn`, `refl-has-class-0`, `cancelling-class`, `twoPath`, `twoPath-class`, `twoPath-inv`, `f₁c`, `f₁c^`, `Φ-loop≡f₁c^`, `f₁c^-class`, `class-determines-termc`, `class-transport`, `σc-class`, `σc⁻¹-class`, `return-pathc`, `extracted-pathc`, `return-cancelsc`, `witnessc` — `Cohesion/RebaseConn.agda` | **[My] Assumption 1, form classifiers** (cited because [My] Rem 3.1.2 defers its construction to future work; CohesivePlan §7). Card 111 uses only the data; card 112 also uses exactness at ♭U(1). These rows *are* counted (above): they are proved from the hypothesis. | — (cited hypothesis) |
| P1 §2.3.1 ("precisely when π₁(G)=0") for G a closed manifold; P3 at SU(2) | the shape of a closed manifold is its homotopy type (Layer 2) | `ClosedManifoldShape` (fields `sphere`, `so3`), `Sph`, `RPSph3` — `Cited.agda`; `manifold-cell≃π₁`, `S³-silent` — `Cohesion/GeneralG.agda` (card [167](../agda/cards/167-closed-manifold-shape.md)) | **Schreiber, arXiv:1310.7930 §4.4; Shulman, arXiv:1509.07584 §8–9** (Stage 26 review, decision 2); the instance SO(3) ≅ ℝP³ (Bröcker–tom Dieck I (6.18); Buchholtz–Rijke LICS 2017) since Step 10a. It implies results open in plain HoTT, e.g. that S³ deloops (with a crisp group structure on the 3-sphere); these hold in the model. The counted general-G rows do not use it: they are stated with π₁(ʃG). | — (cited hypothesis) |
| P1 §2.3.1 and P3 Rem postnikov-staging, Thm 4.6 and Cor 4.8 at SU(2) | SU(2) (unit quaternions) is silent; τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4); Φ : [S³, ΠSU(2)] ≅ π₄(K(ℤ,4)), a group isomorphism; H⁴(ΠBSU(2); A) ≅ Hom(ℤ, A) with the fundamental class ↦ id; [η]_O through the Postnikov map is the charge at k = 3 | `SU2`, `norm-mul` — `Quaternions.agda` (no hypothesis); `SU2-silent`, `π₄≅ℤ`, `SU2-halting`, `Φ-SU2`, `Φ-SU2-hom` — `Cohesion/SU2Level.agda` (card [175](../agda/cards/175-su2-level.md)); Lem 3.1 and Thm 4.6 for every k at SU(2) (round of 9 December): `SU2-H⁴≅Hom`, `SU2-fundamental`, `SU2-fundamental↦id`, `SU2-pmap`, `SU2-χ≃`, `SU2-ηO`, `SU2-ηO-is-charge`, `SU2-χ-hom`, `SU2-χ-GroupIso`, `SU2-Φ-general` — `Cohesion/SU2General.agda` (cards [202](../agda/cards/202-delooping-all-k.md), [203](../agda/cards/203-charge-postnikov-all-k.md), [207](../agda/cards/207-charge-group-iso.md)); the two-level run U(1) → SU(2): `homℤ-nontrivial`, `extraction-trivial`, `no-extraction-ℤ`, `fiber-s-SU2`, `fiber-conn`, `TwoLevel`, `two-level` — `Cohesion/TwoLevel.agda` (card [214](../agda/cards/214-two-level-run.md)) | **`ClosedManifoldShape`** (card 167): ʃ(Sph 3) ≃ S³. Step 10a (a). Two-level run (card 214): level 1 is `pass-U1`; at the promotion to SU(2) the fibre of s is ΩʃBSU(2) (E = ℤ, k = 3), and the promotion datum at level 1's accumulated data is contractible (ʃBSU(2) is 4-connected, the data are 2-types), so no extraction with E = ℤ exists and the second pass is not seeded. This is the scope boundary of P1–P3: P1 says the promotion may be silent and refers non-passive data to [P5 §4.2], [P5 Prop 6.1]. | — (cited-dependent) |
| P1 Rem classifying-objects-status and §2.4.4 at SO(3) | SO(3) = SU(2)/±1 is not silent; H²(ΠBSO(3); π₂) ≅ Hom(π₂, π₂) | `SO3`, `q-hom` — `SO3.agda`; `RP3-conn`, `RP3-π₁-nontrivial` — `RP3.agda` (no hypothesis); `SO3-not-silent`, `SO3-E`, `π₁ʃSO3≅ℤ/2`, `SO3-E≅ℤ/2` — `Cohesion/SO3Level.agda` (cards [176](../agda/cards/176-so3-level.md), [189](../agda/cards/189-pi1-so3.md)); `π₁RP3≅ℤ/2`, `π₁RP3≅ℤ/2-at` — `RP3Pi1.agda` (no hypothesis); `SO3-cyclic` — `Cohesion/SO3Cyclic.agda` (card [212](../agda/cards/212-cyclic-clause.md)) | **`ClosedManifoldShape`** with the instance SO(3) ≅ ℝP³. π₁(ʃSO(3)) ≅ ℤ/2 and E ≅ ℤ/2 (Step 2 of 3 December, card 189); π₁(ℝP³) ≅ ℤ/2 needs no hypothesis. Step 10a (a). P3 Lem 3.1's cyclic clause at SO(3): H²(ΠBSO(3); E) ≅ ℤ/2 carrying the fundamental class to 1 (card 212). | — (cited-dependent) |

## P2 Main Theorem (thm:main): where its parts are formalized

| Part | What is formalized (cards) | What remains out of reach |
|---|---|---|
| (i) Causal factorization structure | The discrete model F(I) = k[G]. The causal domain and no spacelike separation (63); unit, functoriality, associativity (65); local constancy (66); commutativity iff G abelian (67); the E₁ content on intervals (68); finite causal covers contain J (64). | The homotopy-level F(I) = C_•(ΩΓ(♭Ê\|_I); k), with ι as the inverse of a restriction; Prop CFA-ltg beyond degree 0 (it holds in degree 0 for every locally constant prefactorization algebra, card 182); the extension to finite disjoint unions; Lurie's theorem. |
| (ii) Cubical cochains and their brackets | Precubical sets, products of pass graphs (every r, 90), ∂_□² = 0 (69–71); ℓ₁, ℓ₂ and Thm "The brackets" (i)–(iii) (72–74); the plaquette formula to second order (with an O(t³) remainder in a Banach algebra, 94), flatness ⇔ ℓ₂(A,A)(x) = 0, the curvature, the interaction vertices, and the abelian sector (75–79). | The cubical completion with connections and cubical Dold–Kan; the general-degree cup and Leibniz rule; ℓ_k for k ≥ 3 and the extending L∞-structure; the full BCH series (second order is proved exactly where O(A³) = 0, and with an O(t³) remainder in a Banach algebra, card 94). |
| (iii) The regulator after rationalization | Only the U(1) ingredients: the exact sequence 0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1 with ker Hol ≅ ℤ (27); the discretization ℋ¹⊗𝔲(1)/ℤ ≅ U(1) (28); the class-level U(1) instance (61) and the roundtrip on classes (62). Since the review of Steps 1–9: the claim itself at U(1), reg^intra composed with K(ℤ,2) → K(ℚ,2) is null-homotopic on every finitely generated subgroup (172, 174), by explicit division in ℚ (decisions of 3 December; the case of all of ♭U(1) needs Baer and is not a target). | The rational model 𝓜(Π Ê) and the factorization through ℚ (P4); the suspension isomorphism. These need rational homotopy theory. |
| (iv) The HPL identification | The SDR and DEC-level BV complex (32–43); the HPL, its series, the interaction filtration, the pass chain and its convergence (44–50); causality (51); the dictionary i_δ = ι_int, p_δ = π_int and "SR is the geometric HPL" (52); the lift to tensor powers (53); δ = ½ℓ₂(A,A) through second order (78). | Lie differentiation of the cohesive data (the tangent complexes as Lie derivatives of the stacks); the quantum BV pushforward; the symmetric coalgebra (the symmetrization step is card 179); the k ≥ 3 terms of δ are constructed since Step 10a (b) (card 178). |

## P3 Thm 4.9 at U(1) (Stage 3)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P3 Thm 4.9, proof at U(1) | The charge is read off the lift as the integer w(θ) = (θ_N − θ_0)/2π, computed, and it is n for A⁽ⁿ⁾. 2 Dec: the class is "a specific element of $\pi_{k+1}$ of the halting stage $\tau_{\le k+1}\Pi\hat{\mathbb{E}}_\omega\simeq K(E,k+1)$, where $\Omega^{k+1}K(E,k+1)\simeq E$ is discrete and the class determines its term"; at U(1) the term is Φ(n) = f₁ⁿ (card 186, `class-determines-term`). | `windingTurns`, `winding_eq_windingTurns`, `windingTurns_thetaM` (with `#eval`s) — `U1/Constructive.lean`; `winding`, `winding-spec`, `winding-unique`, `winding-θ⁽ⁿ⁾`, `winding-θ⁽ⁿ⁾'`, `example-5-3`, `example-7-−2` — `WindingConstructive.agda`; `class-determines-term` — `ChargeConcat.agda` | [30](../cards/30-constructive-winding.md), [196](../agda/cards/196-winding-constructive.md), [186](../agda/cards/186-charge-concatenation.md) | Computational content only; lifts given in rational turns. Agda port (card 196): the winding is extracted from the mere existence of a lift by unique choice, with no choice principle, and computes by `refl` on θ⁽ⁿ⁾. "Read off the lift" of the Synthesis state, in the --cohesion layer: card 210 (`wind-liftθ`), in card 209's composite (r129). | (a) restricted |

## P4 — Thm 8.1 (the classifier and the lax evaluation)

| Paper and location | Statement (plain) | Lean name(s) and file | Card | Difference from the paper | Class |
|---|---|---|---|---|---|
| P4 Thm 8.1, first part | At each promotion, the classifier of the new level is the product of its factors (the laxator μ is an equivalence). | `cls_μ_isIso`, `activeSuccIso` — `Generative/Classifier.lean` | [12](../cards/12-classifier.md) | On classifier words only, without Π and Γ. | (b) |
| P4 Thm 8.1, second part (lax, coherent) | Evaluation ω ↦ (the slice over cls ω) is lax monoidal for concatenation via the external product, associatively and unitally up to coherent isomorphism. | `Lev`, `levMap`, `levUnit`, `extProd`, `extProdAssoc`, `extProdLeftUnit`, `extProdRightUnit`, `Tot`, `Tot.monoidal`, `Tot.tensorObj_X`, `Tot.associator_hom_top`, `Tot.associator_hom_base`, `Tot.pentagon`, `Tot.triangle` — `Tower/LaxEvaluation.lean` | [15](../cards/15-lax-evaluation.md) | Explicit data plus isomorphisms (Mathlib's Cat is strict); the pentagon and triangle are stated in the total category. | (a) |
| P4 Thm 8.1, proof | The external product is not essentially surjective, so the evaluation is lax but not strong. | `boolLetter`, `w1`, `diagObj`, `extProd_not_essSurj` — `Tower/LaxEvaluation.lean` | [15](../cards/15-lax-evaluation.md) | One example in V = Type (the diagonal Bool → Bool × Bool), not a claim about every pair of words. | (a) |

## What is not formalized

The tables above say, row by row, what is formalized and how it differs from the paper; the
sections "Out of reach", "Pending" and "Not targets" list the statements with no formal form.
Beyond them, the repository does **not** formalize (updated in the audit of 82a1779; the earlier
list of Stages 2–11 is in git history):

- **∞-toposes as external objects.** 𝓔_dSt, its slices as ∞-categories, 𝒱, and global sections
  as a functor to ∞Grpd. The cohesive layer is internal: ♭, ʃ, the hexagon as homotopy pullback
  squares (card 110), the class sequences from the fracture squares (cards 113–116), slices as
  type families (card 121), Spectral Realization on classes (Lean cards 54–62, Agda card 168);
  reg^inter is a morphism over the product context (card 125).
- **Differential cohesion beyond the cited form classifiers** (card 109), and Ê compared with
  Myers' Def 3.2.1.
- **Spectrification and stable ∞-categories.** Spectra are levelwise Ω-spectra (cards 160–163).
- **Λ as a map of ∞-operads**, and the equivalence Fun^⊗(𝒟, 𝒱) ≃ 𝒱 (card 9 proves uniqueness up
  to monoidal isomorphism in a 1-category).
- **The Beck–Chevalley cell as a mate.** The intrinsic cell is stated internally (cards 124, 159).
  [η]_O of cards 85, 127, 131 is defined from the gauge map; at U(1) it is proved equal to the
  value on the state of the cell's class (card 201, `obs-e₁`). Its reading as a mate is not
  formalized.
- **Lie groups and smooth gauge groups** (U(1) is R/ℤ for the line R; G in Thm 4.6 is an H-space;
  π₁(G) is read as π₁(ʃG)).
- **The quantum BV pushforward** (out of reach), the full BCH series, and E₁- and factorization
  algebras in the ∞-sense (the discrete model is Step 9).
- **The coherence of pullback between slices** (card 14) and the tower of slices as one
  pseudofunctor into Cat (card 14); a lax monoidal functor into Cat in Mathlib's strict sense
  (card 15).
- **The nodes and the physics (P5–P9)**, including the physical identifications in P3 Cor 5.6.
