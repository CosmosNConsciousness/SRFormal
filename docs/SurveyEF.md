# Survey: phases E and F (no code)

*Stage 16 review:* "Then survey only: phases E and F of the plan. E: which P1–P3 statements would
become provable conditional on a cited theorem (Lurie's theorem, cubical Dold–Kan, BV/L∞), and
whether adding each to Cited.agda produces real content or only restatement. F: a blueprint site
mapping every paper statement to its card and formal statement. Propose a format (leanblueprint
or a generated static page) that includes the Agda cards. Stop for review."

Classes are those of [`Audit.md`](Audit.md):
- (a) content: proves something beyond unfolding definitions;
- (b) specification: defines the paper's object, proves nothing about it;
- (c) restatement: true by definition or by a generic library fact.

## 1. Phase E: statements conditional on a cited theorem

**Where a citation can live.** `agda/SRFormal/Cohesion/Cited.agda` holds hypotheses as *types*
taken as module parameters (cards 109 and the de Rham entry). The three theorems below are about
P2's objects: chain complexes, E₁-algebras, cubical sets, L∞-algebras. Those are formalized in
**Lean** (cards 32–79), not in the Agda layer. So a citation has two possible homes:
- **in Cited.agda,** the objects would first have to be defined in Cubical Agda, where none exist;
- **in Lean,** as a hypothesis structure with the same discipline: a `structure` taken as an
  argument, never an `axiom`. `scripts/Axioms.lean` would then still report only the three
  standard axioms.

The second home is the realistic one. Either way the question is the same: what would the
citation make provable, and is it content?

### E1. Lurie's theorem (P2 Thm "Lurie", [Lurie HA, Thm 5.4.5.9])

*P2:* "Restriction along the morphism of ∞-operads Disk(ℝ) → E₁ induces a fully faithful functor
from E₁-algebras in Ch(k) to Disk(ℝ)-algebras … its essential image is the full subcategory of
locally constant ones."

- **What would become provable:** P2 Prop "The causal slice is an E₁-algebra" (prop:CFA-E1) and
  the E₁ clause of Main Theorem (i). P2's own proof: "Immediate from Theorem Lurie together with
  Propositions …".
- **Content or restatement:** **restatement (c).** Applied to F, the theorem gives the
  proposition with no further argument. The proposition's real inputs are its hypotheses:
  - unit and associativity (card 65, (c) in the discrete model);
  - local constancy (card 66, (c));
  - no spacelike separation (card 63, (a)).

  Stating the citation needs ∞-operads and E₁-algebras in Ch(k). Mathlib has neither, so the
  hypothesis would be a specification of objects that do not exist yet: weeks of (b) work for one
  (c) consequence.
- **The content alternative (recommended):** prove the **1-categorical form**:
  - locally constant, multiplicative prefactorization algebras on intervals in a monoidal
    category V are equivalent to unital associative monoids in V;
  - every ι between nonempty intervals is an isomorphism, and ν is the product.

  This is provable in Lean (estimate 1–2 weeks). It would be (a) for P2 Prop CFA-E1 "on
  underlying objects", and it covers the discrete model (k[G]) as an instance. The ∞-categorical
  statement stays cited, or out of reach.

### E2. Cubical Dold–Kan (P2 Thm "Cubical Dold–Kan, Brown–Higgins")

*P2:* "the normalized chain complex functor establishes an equivalence of categories" (cubical
abelian groups with connections and chain complexes).

- **What would become provable:** only the sentence in P2's proof of the Main Theorem (ii): "the
  normalized chain complex of the associated free cubical abelian group with connections, which
  corresponds to that cubical abelian group under the cubical Dold–Kan theorem, is the cubical
  chain complex (C_•(HDA), ∂_□)".
- **Content or restatement:** **restatement (c), and not needed.** Nothing in the Lean depends
  on it:
  - card 71 defines C_•(HDA) directly and proves ∂_□² = 0;
  - cards 72–79 work on those cochains.

  The citation would identify card 71's complex with a normalized complex that the repository
  never uses. Stating it needs cubical sets with connections and their normalization: (b) work
  with no consumer.
- **Recommendation:** do not cite. If the author wants the sentence covered, the content form is
  "the normalized chains of the free cubical group with connections on a precubical set P equal
  C_•(P)". That needs only the free completion, not the equivalence of categories (estimate
  1–2 weeks in Lean).

### E3. BV / L∞: homotopy transfer, ℓ_k for k ≥ 3, the quantum BV pushforward

P2 §6.6–6.8 use:
- (i) the HPL on the cofree coalgebra Ŝ(A[1]), i.e. homotopy transfer of L∞-structures
  (Kontsevich–Soibelman; Loday–Vallette §10.3);
- (ii) the brackets ℓ_k for k ≥ 3 and the L∞-structure extending ℓ₁;
- (iii) the quantum BV pushforward;
- (iv) the master equation ⇔ Q_BV² = 0.

| Item | Would become provable | Content or restatement if cited |
|---|---|---|
| (i) homotopy transfer | the existence of transferred brackets on H, and "δ = ½ℓ₂(A,A) + higher" in P2 Cor "The interaction vertices" and Main Theorem (iv) | **restatement (c)** for the existence statements. **Content (a)** only through explicit computation: at C_N, H = ℋ¹ is one-dimensional, the tree formulas are finite, and ℓ₃ could be computed and checked. That needs no citation, only the tree formula as a definition (estimate 2–3 weeks) |
| (ii) ℓ_k, k ≥ 3, and the L∞ relations | Thm "The brackets" beyond (i)–(iii), Cor "The interaction vertices" at all orders | citing the L∞ relations is (c). On the cubical cochains, ℓ_k for k ≥ 3 comes from the Serre-diagonal cup's higher homotopies, which P2 does not write down. So the specification itself is missing: an author question before any formal work |
| (iii) the quantum BV pushforward | P2 Cor "Analysis Projection = HPL Projection π_int; the BV Pushforward" (quantum part) | **restatement (c)**, and the statement needs Berezin integration over odd fibres, which Mathlib lacks. Out of reach |
| (iv) master equation ⇔ Q_BV² = 0 | the equivalence P2 states for S_BV | **no citation needed; content (a) is in reach.** Card 42 proves {S_BV, S_BV} = 0 and Q_BV = X_{S_BV}, and card 37 proves Q_BV² = 0. The equivalence is Q_S² = ½ X_{{S,S}}, which follows from the graded Jacobi identity for the finite-dimensional antibracket (estimate 3–5 days in Lean) |

### E4. Already cited, for comparison

| Hypothesis (Cited.agda) | What it yields | Class of the consequences |
|---|---|---|
| de Rham for closed manifolds (`DeRham`, `Conj-3-3-8`) | P1 §3.1.2 surjectivity of gauge-fixing on classes; §3.2.1 forms mod exact forms | **restatement (c):** the sentences are the hypothesis read at X. They are already not counted |
| [My] Assumption 1, form classifiers (card 109) | BU(1)_conn, its deloopings, the U(1) hexagon, J(X) at n = 1 (cards 111, 112, 116–120) | **content (a) from the hypothesis.** The hypothesis supplies objects, and the theorems about them are proved |

**The pattern.** A citation produces content when it supplies objects that later cards prove things
about (form classifiers). It produces only restatement when the paper statement *is* the cited
theorem applied (Lurie, Dold–Kan, homotopy transfer existence).

### E5. Phase E recommendations

1. **Do not add Lurie, cubical Dold–Kan or homotopy transfer** as cited hypotheses. Each would be
   (b) specification work for (c) consequences.
2. **Prove the content forms instead,** in this order:
   - E3 (iv) master equation ⇔ Q² = 0 (3–5 days);
   - E1 1-categorical Lurie (1–2 weeks);
   - E3 (i) ℓ₃ at C_N by the tree formula (2–3 weeks);
   - E2 normalized chains of the free completion (1–2 weeks, optional).
3. **Author question (E3 (ii)):** which ℓ_k for k ≥ 3 does P2 mean on cubical cochains: the
   transferred ones, or the cup's higher homotopies? Neither is written in P2.

## 2. Phase F: a blueprint site

### 2.1 What the site must show
For every paper statement (PaperMap row, and the 69 theorem-like environments of `Audit.md`):
- paper and location, and the exact sentence;
- class (a)/(b)/(c), and column (as stated / restricted / out of reach / specified);
- card (link) and sign-off state;
- formal names, each linked to its source line in Lean or Agda;
- axioms or cited hypotheses used.

It should also give a dependency view: which cards a card's proofs use.

### 2.2 The two formats

| | leanblueprint | generated static page |
|---|---|---|
| Source | a LaTeX blueprint (`blueprint/src/content.tex`) with `\lean{…}`, `\leanok`, `\uses{…}` | the cards and PaperMap already in the repository, read by a script |
| Agda | **not supported.** `\lean{}` links go to doc-gen4 and `checkdecls` checks Lean names only. Agda entries would be plain text, unchecked | **supported:** `agda --html` produces hyperlinked source with an anchor per definition. The script checks that each Agda name on a card exists |
| Dependency graph | built in (from `\uses`) | from card cross-references (cards cite cards), drawn with Graphviz or a JS graph |
| Duplication | the statements would be retyped in LaTeX, a third copy next to cards and PaperMap, which can drift | none: the cards stay the single source |
| Build cost | plasTeX, and doc-gen4 for Mathlib-scale docs (long CI) | a Python script plus `agda --html` (minutes); Lean links can go to GitHub source lines instead of doc-gen4 |
| Checks | Lean names exist (`checkdecls`) | Lean names: `lake env lean` on a generated file of `#check`s. Agda names: grep of the `--html` anchors. Class and sign-off: parsed from the cards |

### 2.3 Proposal

A **generated static page**, `scripts/blueprint.py`, writing `site/`:
1. **Parse** each card (title, status, sign-off, paper reference, the names in its statements
   block, the audit class) and each PaperMap row (location, class, cards).
2. **Generate** `site/index.html`: one table per paper, one row per statement, filterable by
   class and column. Also `site/cards/NN.html`, the card rendered, with name links.
3. **Link names:**
   - Agda: to `site/agda/<Module>.html#<anchor>`, from `agda --html --html-dir=site/agda` on
     `All.agda` and `AllCohesion.agda`;
   - Lean: to the GitHub source line, found by a `#check`/declaration-range script, with no
     doc-gen4.
4. **Check** and fail the build on:
   - a name with no declaration;
   - a card without a class;
   - a PaperMap row whose cards disagree with its class.
5. **Graph** of card dependencies, from "card NN" references, as an SVG.

Optional later: a leanblueprint for the Lean half alone, if the author wants its graph style. It
could be generated from the same parsed data, so the site does not depend on it.

**Licensing and privacy.**
- The site contains the author's paper sentences, as the cards do.
- It must not contain the cited PDFs (Shulman 2018, Myers 2021) or long extracts from them.
- Publishing (e.g. GitHub Pages) waits for the author's decision on making the repository public.

**Estimate:** 3–5 days for the script, the checks and CI; 1 day more for the dependency graph.

## 3. Summary for review

- **Phase E:** cite nothing new. The three named theorems would give restatements only. Prove
  instead, in this order:
  - master equation ⇔ Q² = 0;
  - 1-categorical Lurie;
  - ℓ₃ at C_N;
  - optionally, the normalized chains.
- **Phase F:** a generated static page from the cards, with `agda --html` links and name checks
  for both systems. leanblueprint is not used for the core, because it cannot check Agda.
- **Audit (Audit.md):** every card classed, and a Class column in PaperMap.
  - Counted (a): P1 31, P2 40, P3 14; total 85.
  - Specified (b)/(c): 27.
  - 25 of the 69 theorem-like environments have no content card, or content for part only. That
    list is the remaining work.
- **Decisions for the author:**
  1. whether faithful definitions get their own column instead of "specified";
  2. E3 (ii), which ℓ_k is meant;
  3. the phase E order;
  4. the site format.
