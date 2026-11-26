# Survey, Stage 24: Deferred items (1)+(4) and (8), no code

*Stage 22 review:* "Then survey only, next in the Deferred order: items (1)+(4) and (8). For each
candidate (the partial derivation of Myers' Assumption 1 from CohesivePlan §7, removing the de Rham
hypothesis, and P1 Thm 5.1 with its corollaries), state which PaperMap rows it would move (out of
reach → counted, or cited-dependent → counted), the estimate, and what it needs. Recommend an order
by rows moved per week. Stop for review."

The current counts (after Stage 23):

| | Counted | Specified | Out of reach |
|---|---|---|---|
| P1 | 34 | 13 | 5 |
| P2 | 44 | 6 | 5 |
| P3 | 20 | 5 | 2 |
| **Total** | **98** | **24** | **12** |

There are also 3 cited-hypothesis rows (PaperMap, "Statements that depend on a cited hypothesis"):
- two rest on de Rham and are **not counted**;
- one records the form classifiers, whose consequences **are counted** in their own rows.

---

## 1. Item (1): Myers' Assumption 1 (form classifiers)

**What depends on it.** `Cited.agda`'s `FormClassifiers` (card 109) is used by the modules
`BU1Conn`, `HexagonU1`, `ClassesU1`, `DeloopU1`, `FlatHolonomyU1`, `FlatHolonomyJ`,
`HexagonLink`, `AeqU1`, `CoefficientTruncated` and `JGroup`:
- that is cards 111, 112, 116–120 and 128–130;
- they feed about nine **counted** rows: P1 eq. (u1-shape) for BU(1)_conn, P1 §3.3.2, P1 §3.3
  exactness, P1 §3.3.1 J(X), the J divisibility and A_eq rows, P1 Lem coefficient-truncated, and
  P3 Cor "Φ and the regulator".

These rows are already counted, as "proved from the cited hypothesis". **Removing Assumption 1
would therefore move no row in the counts.** It would strip a hypothesis from about nine counted
rows, a gain in strength, not in count.

| Candidate | What it needs | Rows moved | Estimate |
|---|---|---|---|
| **(1a) partial** (CohesivePlan §7): the principle of constancy as a crisp axiom (model: the Cahiers topos), and Λ¹_cl := R/♭R, giving 0 → ♭R → R → Λ¹_cl → 0 hypothesis-free and ʃΛ¹_cl = ♭BR by card 110's hexagon | one new crisp axiom; degree-1 *closed* forms only | **0.** It does not free card 111, which needs Λ¹ and d : U(1) → Λ¹ (CohesivePlan §7, point 2), so none of the nine rows loses the hypothesis | 3–4 days |
| **(1b) full** derivation (Myers Rem 3.1.2: "with tiny infinitesimals and a principle of constancy") | tininess of 𝔻 (Lawvere's amazing right adjoint √, or ♯ to internalize it); not available under `--safe` in Agda 2.8, since `--cohesion` has no ♯ and `--flat-split` is not safe | **0** in the counts; removes the hypothesis from the ~9 counted rows | research-level; Myers announced the construction as forthcoming and I know of no published version |

---

## 2. Item (4): the de Rham hypothesis

The two cited-dependent rows (not counted):

| Row | P1 sentence | What de Rham supplies |
|---|---|---|
| P1 §3.1.2 (The Gauge-Fixing Lift) | "On classes at a test object X it is surjective when X is a closed manifold, every real class having a closed representative (de~Rham's theorem), and when π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N, where this group is H²(S¹;ℝ) = 0." | the first clause, for all closed manifolds. The second clause needs no hypothesis (CohesivePlan §5) |
| P1 §3.2.1 (Extraction) | "Physically, this isolates the connection forms on trivial bundles." | the reading of Π_dR classes as forms modulo exact forms (Myers' H^{0,k}_∇ agrees with Λᵏ/im d when H^{1,k−1}_∇ and H^{1,k−2}_∇ vanish) |

| Candidate | What it needs | Rows moved | Estimate |
|---|---|---|---|
| **(4a) the hypothesis-free clause of §3.1.2**: at the U(1) level over C_N, "this group is H²(S¹;ℝ) = 0", so surjectivity holds there with no hypothesis. Synthetically: maps from the crisp circle R/ℤ into the discrete K(♭ℝ, 2) factor through ʃ(R/ℤ) ≃ S¹ (card 106), and π₀(S¹ → K(A,2)) = 0 for every abelian A (a map S¹ → K(A,2) is a loop in a simply connected type; compare card 103's H¹(S²; G) = 0) | cards 106 and 96 (EM spaces), no new axiom, no form classifiers | **1:** the §3.1.2 row is split. Its U(1)/C_N clause becomes **counted (restricted)**; the closed-manifold clause stays cited | 2 days |
| **(4b) de Rham for closed manifolds** | Myers' Conjecture 3.3.8 ("Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ) vanishes for all k."), **open** in the synthetic setting (it fails for general types, Myers Prop 3.3.6); it also needs the form classifiers (item 1) and integration | 1 (the §3.1.2 closed-manifold clause). §3.2.1 is interpretive ("Physically, …"), so it would at most become specified | research problem, no estimate |

---

## 3. Item (8): P1 Thm 5.1 and its corollaries

Four out-of-reach rows (PaperMap "Out of reach"): Thm 5.1 (thm:lie-diff-BV), Cor "Emergence of
the BRST Operator" (cor:BRST), Cor "Emergence of the Ghost Field" (cor:ghost), Cor "The Russian
Formula" (cor:russian).

P1's statements, quoted:
- **Thm 5.1:** "Then the Lie algebroid obtained by applying the Lie differentiation functor:
  $\mathfrak{Lie}\bigl(\mathrm{Aut}(\mathcal{O})\bigr) \;\simeq\; \mathcal{A}$, is canonically
  isomorphic to the \v{C}ech presentation $L_{g_{ij}}$ of the Atiyah Lie algebroid associated to
  the principal $U(1)$-bundle $P = \{g_{ij}\}$ underlying~$\mathcal{O}$."
- **Its proof** reduces to the patching computation, eq. (patching): "$f_{i} - f_{j} \;=\;
  i_{v}\,d\ln g_{ij}$", obtained by "Differentiating~\eqref{eq:bundle-gluing} in the $v$-direction".
- **Cor BRST:** "the Lie algebroid differential $\hat{d}$ of $\mathcal{A}$ decomposes in the
  consistent splitting as: $\hat{d} \;=\; d + s$".
- **Cor ghost:** "The Maurer--Cartan form on the isotropy bundle $\mathfrak{l}$ of~$\mathcal{A}$ …
  is the \emph{ghost field}".
- **Cor Russian:** "$(d + s)(b_{i} - \varpi) \;=\; F_{i}, \qquad F_{i} \;:=\; db_{i}$", from the
  horizontality of the algebroid curvature.

**What Mathlib and the repository have.**
- *Mathlib:* smooth manifolds, `fderiv`, Lie algebras, some vector-bundle theory.
- *Not in Mathlib:* Lie groupoids, the Lie functor, Lie algebroids, principal bundles, the Atiyah
  sequence.
- *The repository (Stage 21):* super function algebras with odd generators, superderivations and
  vector fields (cards 137, 138). That is the Chevalley–Eilenberg machinery the corollaries need:
  odd generators for dx^μ and for the ghost ϖ.

| Candidate | What it needs | Rows moved | Estimate |
|---|---|---|---|
| **(8a) the three corollaries, on a local patch** (trivial U(1)-bundle over U ⊆ ℝⁿ, polynomial coefficients): the Atiyah algebroid TU ⊕ (U × 𝔲(1)) with its bracket and anchor; its Chevalley–Eilenberg complex in the Stage 21 algebra (even x^μ; odd dx^μ and ϖ); prove d̂² = 0, d̂ = d + s with s² = 0 and ds + sd = 0 (BRST); ϖ the Maurer–Cartan form of the isotropy (ghost); horizontality of the curvature of b̂ = b − ϖ, and hence (d + s)(b − ϖ) = db (Russian). The BRST laws `s b = dϖ`, `s ϖ = 0` are **derived** from d̂, not assumed | cards 137, 138; Lie algebroid axioms for this one algebroid; no Lie functor | **3:** Cors BRST, ghost and Russian go from out of reach to **counted (restricted:** local trivialization, abelian, polynomial coefficients; the identification 𝒜 ≡ L_{g_ij} of Thm 5.1 is taken as the definition of 𝒜, which is how the corollaries are stated) | 2–3 weeks |
| **(8b) Thm 5.1, restricted to its proof's computation**: for trivial bundles glued by g_ij, an infinitesimal automorphism (v, {f_i}) (Atiyah's classical description of 𝔏𝔦𝔢(Aut 𝒪), cited, Atiyah 1957) is compatible with the gluing iff f_i − f_j = i_v d ln g_ij, i.e. it is a section of JWZ's L_{g_ij} | calculus on overlaps (Mathlib `fderiv`, `Circle`, a logarithm of g_ij locally); infinitesimal automorphisms as a definition | **1:** Thm 5.1 → counted (restricted; the Lie functor of the gauge groupoid stays cited) | 1–1.5 weeks, after (8a) |
| **(8c) Thm 5.1 as stated** | Lie groupoids, the Lie functor in a cohesive ∞-topos (Schreiber §3.9), Lie algebroids | — | out of reach (months; no Mathlib basis) |

**A classification caveat for (8a).** In the abelian case the Russian formula is a two-line
computation *once* `s b = dϖ` and `s ϖ = 0` are given. If they were taken as inputs, the row would
be (c). As content, (8a) must derive them from the algebroid differential d̂ of TU ⊕ 𝔲(1). The
non-vacuity note would then show that a different anchor or bracket breaks d̂² = 0 or the
horizontality.

---

## 4. Recommended order (rows moved per week)

| Rank | Candidate | Rows moved | Estimate | Rows per week |
|---|---|---|---|---|
| 1 | (4a) §3.1.2 at the U(1) level over C_N: H²(S¹; ♭ℝ) = 0 | 1 (cited-dependent → counted, restricted) | 2 days | ≈ 2.5 |
| 2 | (8a) Cors BRST, ghost, Russian on a local patch | 3 (out of reach → counted, restricted) | 2–3 weeks | ≈ 1–1.5 |
| 3 | (8b) Thm 5.1 restricted to the patching computation | 1 (out of reach → counted, restricted) | 1–1.5 weeks | ≈ 0.7–1 |
| 4 | (1a) partial Assumption 1 | 0 | 3–4 days | 0 |
| — | (1b) full Assumption 1, (4b) de Rham for closed manifolds, (8c) Thm 5.1 as stated | — | research / out of reach | — |

**Recommendation.**
- **(4a), then (8a), then (8b).** That is 5 rows in about 4–5 weeks:
  - P1 out of reach 5 → 1, keeping only Lem compactness (i)–(ii);
  - P1 counted 34 → 39;
  - the cited-dependent rows stay at 2: §3.1.2 keeps its closed-manifold clause, and its U(1)
    clause is split off as a counted row; §3.2.1 is unchanged.
- **Skip (1a).** It moves no row and does not remove the hypothesis from any counted row.
- **(1b) and (4b)** stay deferred as research items. (4b) is an open conjecture of Myers.

**Decisions for the author:**
1. the order above, or another;
2. whether (8a)'s local, polynomial-coefficient restriction is an acceptable form for the three
   corollaries;
3. whether (8b), which cites Atiyah's classical description of infinitesimal bundle automorphisms,
   is acceptable as a restricted Thm 5.1, or should stay out of reach.
