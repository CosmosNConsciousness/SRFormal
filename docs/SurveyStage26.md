# Survey, Stage 26: the exact remaining list, the HCT inventory, and the build order

*Stage 26 brief* (Stage 25 review): "Change of order from the author: before P4–P5, the higher
category theory they need. … Stage 26, survey only: the two missing synthetic layers. A. The stable
layer … B. Non-abelian levels …"

*First correction:* "The target is literally the statements of P1–P3, as stated. Theorems of others
that the papers cite (Lurie, cubical Dold–Kan/Brown–Higgins, the cobordism hypothesis, de Rham,
Atiyah, Cattaneo's BV pushforward, etc.) are never formalization targets: each enters as a cited
hypothesis, and the author's statement that uses it is proved conditional on it. … 1. Reclassify the
PaperMap. … 2. Produce the exact remaining list … 3. Write libraries only where an author's statement
cannot be stated without them."

*Second correction:* "the higher category theory P1–P3 use is in scope. A cited theorem can only be
a formal hypothesis if its statement can be written, which needs the higher-categorical definitions
it uses. Add to the Stage 26 survey an HCT inventory … For each cited theorem: whether its proof is
feasible, or it will be a hypothesis stated in those definitions. Then a build order whose end state
is: every statement in P1–P3, the author's and the cited ones, is formally stated, and every
author's statement is proved as written."

**What this survey does.**
- §1: the reclassification (done in this PR, with one new proof).
- §2: the exact remaining list.
- §3: the HCT inventory.
- §4: the cited theorems.
- §5: the two layers of the original brief (stable; non-abelian), now justified by §2–§4.
- §6: the build order.
- §7: decisions for the author.

No library code is written here. The one new proof (card 148) was asked for in item 1 of the first
correction.

**P4–P5 (dropped, Stage 26 review).** P4 and P5 are not in `papers/`. Their statements (P4 Thm 3.2,
Thm 11.1, Def 10.1, Lem 10.3, Thm 10.4; P5 Prop 6.1, Thm 6.7) are known here only through P1–P3's
citations of them. They are outside this survey's target. Unlocking them is recorded only where
P1–P3's own sentences describe them.

---

## 1. Reclassification (done in this PR)

| Row | Before | After |
|---|---|---|
| P2 Thm "Lurie" (thm:Lurie-equiv) | out of reach | **cited theorem** (Lurie, HA Thm 5.4.5.9), new section "Cited theorems restated in P1–P3"; not counted |
| P2 Thm "Cubical Dold–Kan" (thm:cubical-DK) | out of reach | **cited theorem** (Brown–Higgins 2003); not counted |
| P3 Prop 5.3(iii), second sentence: "Consequently the Cobordism Hypothesis does not determine the CTQFT functor $Z_{\mathrm{CTQFT}}$ …, which is accordingly not a fully extended theory." | out of reach | **counted, as stated** (Lean card 148). Both halves of the CH's conclusion fail for Bord^dir_1: x is not dualizable (card 3), and some strong symmetric monoidal Z (freeness, card 4) sends x to Bool, which is not dualizable in (Type, ×). The CH is cited; only the form of its conclusion is used. |

**Counts after §1:**

| | Counted | As stated | Restricted | Specified | Out of reach | Cited rows |
|---|---|---|---|---|---|---|
| P1 | 38 | 10 | 28 | 13 | 1 | 4 (cited hypotheses) |
| P2 | 44 | 24 | 20 | 6 | 3 | 2 (cited theorems) |
| P3 | 21 | 6 | 15 | 5 | 1 | — |
| **Total** | **103** | **40** | **63** | **24** | **5** | **6** |

`scripts/Axioms.lean` checks 689 results.

**A rule this survey proposes (decision 1).** The end state needs two kinds of row:
- **Definitions** of the papers (P3 Def 5.1, P2 Def "Strong Deformation Retract", …) are at their
  end state when they are **formally stated** faithfully: class (b).
- **Statements** are at their end state when **proved as written**: class (a). A class (c) row whose
  paper statement is itself trivial (P2 Prop "Vanishing of the Curvature Sector on a Graph": "no
  2-cells") is also proved as written. It should count as such once the author confirms that the
  triviality is the paper's own.

So the remaining list (§2) contains statements whose proof is restricted, missing or only
specified, and definitions that are not yet stated faithfully.

---

## 2. The exact remaining list

**Coverage.** All 99 theorem-like environments of P1–P3 (theorem, proposition, lemma, corollary,
definition, principle) were checked against the PaperMap.
- 13 of the 21 whose labels do not appear in the PaperMap are covered under their numbers (P3 Prop
  5.3, Cor 5.5, Cor 5.6, Def 5.1), their titles, or a row that names them.
- **8 have no row:**
  - P1 Def mech-obs-gen (Mechanisms of Obstruction Generation);
  - P1 Principle boundary-realization;
  - P1 Def being-becoming;
  - P2 Def preFA (Prefactorization Algebra);
  - P2 Def lcFA (Locally Constant Factorization Algebra);
  - P2 Def complex-B (the IR complex);
  - P3 Def inhabited (Inhabited Identity Type);
  - P3 Def forward-arrow (Causal Forward Arrow).
- **Remarks** are not yet audited systematically: 22 in P1, 19 in P2, 20 in P3. Several are
  already rows (P1 Rem "The choice of section", P3 Rem 6.1, 6.3). Step 0 of the build order audits
  the rest for claims.

**Gap codes.**

| Code | Gap | Shortest route (layer of §6) |
|---|---|---|
| **G** | one level only (U(1)), or "at every level" only specified | general crisp G and its shape (layer L-G, §5.B) |
| **S** | unstable: higher groups, not spectra | spectra in the cohesive layer (layer L-S, §5.A) |
| **X** | one test object (C_N, S¹, S²), or the cohomology side only | general crisp X: maps into the hexagon's corners, already generic in Agda (cards 113–118); needs L-S for π₀Becoming = H^{n+1} |
| **M** | a model in place of the object: k[G] for C_•(ΩΓ(♭Ê\|_I)); S¹ for U(1); V for a topos; ℝ, ℤ as parameters | the object itself, from the layers below (L-T, L-S, L-C) |
| **P** | local patch, polynomial coefficients | manifolds and gluing: Mathlib smooth manifolds plus the Čech data of card 147, or synthetically from microlinearity (L-L) |
| **T** | truncated (degree ≤ 2, O(A³), cubic order) | the full series (BCH in a Banach algebra; ℓ_k for all k; card 136's all-orders method) |
| **H** | an extra hypothesis (J divisible, K(0) = 0, 2 ≠ 0, k nontrivial) | prove it where the paper's setting gives it, or flag it as a paper finding |
| **C** | cross-system correspondence, not a formal discharge (Lean cards 54–62 against Agda 116–120) | port Stage 6's abstract theorems to Agda and instantiate them (1 week) |
| **D** | depends on a cited theorem that is not yet stated, or stated but not used to prove the sentence | state the cited theorem in the definitions of §3, then prove the sentence conditional on it |
| **N** | needs a notion that does not exist yet: (∞,1)-categorical, E₁, factorization algebras, spectral theory, … | §3 |

### P1 (28 restricted, 13 specified, 1 out of reach, 4 cited-dependent, 3 definitions without a row)

| Statement (PaperMap row) | Gap | Shortest route |
|---|---|---|
| §2.1 the input; each step lands in the active classifier; runs and indices | M, (b)/(c) | the tower stated internally: slices as type families A → 𝒰 (L-T). Then "lands in the active classifier" is a typing, not chosen data |
| eq. (laxator), Def 2.4 | M ("equivalence" as isomorphism in a 1-category) | L-T: μ as an equivalence of families |
| Rem 2.1.1, §2.4.3 (obstruction) | M (an arbitrary predicate) | L-T + L-G: the obstruction as a Beck–Chevalley failure computed from the hexagon (Def mech-obs-gen) |
| §2.4.3 tower map; §2.2 tower of slices; §2.4.3 iterated slice | M (slices of V; coherence for pullback missing) | L-T: synthetic slices are families, so base change is precomposition, coherent by definition; "étale geometric morphism" (HTT Prop 6.3.5.1) as the Σ ⊣ base change ⊣ Π triple |
| §2.3.1 base-change cells; Def minimal-resolving; Prop mu-eta; Def reg-inter | (b)/(c); M | L-T: cells as 2-morphisms of families; Prop mu-eta's "non-invertible exactly when the data do not extend" proved from L-G instances |
| §2.3.1 intrinsic cell ("equivalence precisely when π₁(G) = 0"); §2.4.4 E ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) | G (U(1) only); M (components, not the 2-morphism) | L-G (any crisp connected G) + L-T |
| eq. (halting), §2.4.4: Σ^{k+1}HE ≃ τ_{≤k+1}ΠÊ | S | L-S: the EM spectrum and its truncations |
| §2.3 stable enhancement, eq. (left-corner), eq. (fibq), the hexagon exact | S; G ("G not yet Ê_ω") | L-S: the stable hexagon levelwise (Myers' hexagon of each delooping + card 115) |
| eq. (u1-shape): ΠÊ ≃ Σ²Hℤ | S | L-S: Ê_U(1) from DeloopU1's Y_k, ʃ levelwise, EM recognition (card 96) |
| §3.3.2 no section h; §3.1.2 no splitting | S | L-S (the argument is levelwise) |
| §3.1.2 the closed-manifold clause (de Rham) | D (DeRham stated; the surjectivity of the lift not proved from it) | prove "surjective at closed manifolds" conditional on `DeRham` (2–3 days; the hexagon is in place) |
| §3.1.2 the U(1) clause (card 143) | X ("this group is H²(S¹; ℝ)": the corner is not identified with K(♭ℝ,2)) | EM recognition (card 96) with the H-structure from Deloop (3–4 days) |
| §3.2.1 "Physically, this isolates the connection forms" | D (de Rham, [My] Conj 3.3.8) | decision 4: interpretive sentence, possibly not a target |
| §3.3 exactness of class sequences; §3.3.1 J(X); Lem coefficient-truncated; J(X) = Hⁿ(ℝ)/Hⁿ(ℤ) (flagged) | S; n = 1 | L-S; then every n by the deloopings Y_k |
| §3.3 Def Realization maps; Thm unit; Thm residual; Thm coreflection; total space; additivity (Lean cards 54–62) | C; H (J divisible, proved at U(1), card 119) | port to Agda over the U(1) hexagon (1 week). For general G, J divisible follows when the left corner is a ♭ℝ-module (L-S) |
| §3.3 J(X) at C_N, π₀Becoming(C_N) = H²(S¹;ℤ) = 0, the X = S² case | X (cohomology side only) | L-S: Becoming = ♭-modal spectra; π₀Becoming(X) = H^{n+1}(X; ℤ) by card 96 |
| Lem large-gauge-charge (C_N; homotopy form at S¹); Lem two-Z | X; M (smooth gauge group) | Gau(P) synthetically as sections of the adjoint bundle: π₀Gau(P) ≅ H¹(ΠX; ℤ) for crisp X (2 weeks, Agda) |
| §4.8 eq. (continuum-limit-spectrum) | N (strong resolvent convergence) | Mathlib unbounded operators: thin. 4–6 weeks, or decision 4 |
| P3 Lem roundtrip / P1 Rem "Why A is the shape unit" | H ("A = reg ∘ flat output" assumed) | prove from the hexagon (Agda, 1 week) |
| Prop stability-mechanism; Lem compactness (iii) | G; M (the resolution algorithm) | L-G; the resolution algorithm as a procedure on the tower (L-T) |
| Lem compactness (i), (ii) (out of reach) | N: (i) spectral theory on non-compact manifolds; (ii) invariant metrics on non-compact semisimple 𝔤 | (ii) Mathlib Lie algebras: the Killing form of a non-compact semisimple 𝔤 is not definite (2 weeks); (i) Mathlib analysis, 6+ weeks |
| Cors BRST, ghost, Russian (cards 144–146) | P | L-L: glue the local CE complexes along card 147's patching (2–3 weeks) |
| Thm 5.1 (card 147) | D (Atiyah 1957 is recorded but not stated: stating it needs 𝔏𝔦𝔢(Aut 𝒪)) | L-L: the Lie algebroid of a crisp groupoid via 𝔻 (Myers' microlinearity, card 104's 𝔻). Atiyah's description then becomes a hypothesis in those terms, and Thm 5.1 follows from `thm51_local` |
| Def mech-obs-gen; Principle boundary-realization; Def being-becoming | no row | Def being-becoming: L-S (Being = Stab, Becoming = ♭-modal). Def mech-obs-gen: L-T + L-G. Principle: decision 4 (a principle, not a theorem) |

### P2 (20 restricted, 6 specified, 3 out of reach, 3 definitions without a row)

| Statement | Gap | Shortest route |
|---|---|---|
| Def "Strong Deformation Retract" | M (total modules plus a grading) | Mathlib `HomologicalComplex` (3–4 days) |
| Prop "Vanishing of the Curvature Sector on a Graph" | (c), trivial in the paper too | decision 1 |
| Prop "Q_BV is Hamiltonian" (odd model) | parity only, no ghost-number grading | card 145's `Ngh` (2 days) |
| Thm "pass-filtration", second sentence | T (k ≥ 3 terms) | card 136's Bernoulli method (1 week) |
| §6.7 pass n finishes edge n | H (K(0) = 0) | check the paper's forward K; else flag |
| Cors ι_int, π_int; Thm "SR is the Geometric HPL" | (b)-like: corollaries as definitions | identify Lean Stage 5's HPL maps with Stage 6's Synthesis/Analysis maps (1 week) |
| §6.6 sdr-lift; HPL on the cofree coalgebra Ŝ(A[1]) (out of reach) | N (Sym^m, completed cofree coalgebras, coderivations) | Mathlib `SymmetricAlgebra`, tensor coalgebras: build Ŝ(A[1]) with its coderivations (3–4 weeks) |
| Quantum BV pushforward (out of reach; Cattaneo cited) | N (BV Laplacian, Berezin integration) | on Stage 21's super algebra: Δ_BV and Berezin integration over odd fibres (2–3 weeks). Cattaneo's theorem stated there as a hypothesis |
| Main Theorem (iii) (out of reach) | N (rational homotopy: 𝓜(ΠÊ), K(ℚ,2)) | synthetic ℚ-localization of K(ℤ,2) (HoTT localization, Christensen–Opie–Rijke–Scoccola), or Sullivan models in Lean (§3) |
| CFA rows: F(I) = C_•(ΩΓ(♭Ê\|_I)); local constancy; E₁-algebra; causal covers (Čech, nerve) | M (discrete model k[G]); D (Lurie; nerve theorem, Hatcher Cor 4G.3) | the homotopy-level F(I): chains on loop spaces (N, §3); Prop E₁ conditional on Lurie once E₁ and lcFA are stated |
| Def HDA (cubical completion X^Γ); Def cubical chain complex | N (cubical sets with connections) | Lean, 1–2 weeks (§3) |
| Thm "The brackets" (i)–(iii), degrees ≤ 2; ℓ_k for k ≥ 3 | T; H (2 ≠ 0: the paper works over ℝ) | card 136's all-orders ℓ_k on the HDA (2 weeks) |
| Prop plaquette (BCH), O(A³); flatness ⇔ bracket; obstruction ⇔ curvature; abelian sector | T | BCH in a Banach algebra (Mathlib has `NormedSpace.exp`; log near 1 and BCH convergence: 4–5 weeks) |
| Lattice master action (gl_n, based ghosts) | paper finding awaiting the author (card 141) | — |
| Main Theorem (i), (ii) | M; N | as the CFA and HDA rows |
| Def preFA; Def lcFA; Def complex-B | no row | preFA, lcFA: 1-categorical forms in Lean (1 week; the (∞,1) form with the E₁ notion, §3). complex-B: Lean (2 days) |

### P3 (15 restricted, 5 specified, 1 out of reach, 2 definitions without a row)

| Statement | Gap | Shortest route |
|---|---|---|
| Def 5.1 (skeletal) | (b): a faithful definition | at its end state (decision 1) |
| Prop 5.3 (⊗ is composition, on runs); Prop 5.3(iii) first sentence; Cor 5.5(ii); Cor 5.6 (automaton) | (c), trivial in the paper too | decision 1 |
| Cor 5.5(iv) (orientation reversal) | M (combinatorial content) | define orientation reversal on Bord^dir_1 and show it is not an endomorphism of the category (2–3 days) |
| Prop 2.5 (defect) | type-theoretic content only | check the remaining clause against P3 (2 days) |
| Lem 3.1 | E abelian for k ≥ 1, as in the paper | as stated? decision 1 (the restriction is P3's own: "further ones require E abelian") |
| Thm 3.5 (bidirectional) at U(1); Thm 4.1 at U(1); Cor caps-as-types; Cor witness-resolution; Cor 4.8; Cor Constructive Sufficiency; Thm 4.6 (EM part; H-space form) | G; M ([η]_O as the Beck–Chevalley cell; D^cpt ≅ S²) | L-G + L-T. D^cpt ≅ S² by Mathlib's `OnePoint` and a cross-system link, or synthetically (research, §5.B) |
| Cor "Φ and the regulator" (cor:phi-vs-reg) | S | L-S |
| Thm 4.9, proof at U(1) | computational content only | L-G |
| Rem 6.3 (1-categorical) | D (Rezk 2001 / AKS 2015 cited, not stated) | state "univalent ⇔ complete Segal" in the definitions of §3 (CSS: N), then cite |
| §6 directed HoTT comparison (out of reach) | metatheoretic sentences | decision 4 |
| Def inhabited; Def forward-arrow | no row | Agda definitions, from card 84's identity types (1–2 days) |

**Size of the remaining list.**
- About 63 restricted rows, 24 specified rows, 5 out of reach, 6 cited rows, and 8 definitions
  without a row.
- Grouped by route, almost all of it falls into six layers (§6): L-T, L-S, L-G, L-L, L-C, and the
  Lean analysis items.

---

## 3. HCT inventory

Status is one of:
- **done**: in the repository, synthetic or Lean;
- **reachable**: can be done synthetically in Cubical Agda `--safe --cohesion`, or in Lean on
  Mathlib;
- **external**: needs a library that does not exist yet, or one outside both systems.

| Notion | Used by (P1–P3 / cited theorem) | Status | Route | What exists | Estimate |
|---|---|---|---|---|---|
| Cohesive ∞-topos: Π ⊣ Disc ⊣ Γ ⊣ coDisc; ʃ, ♭ | P1 §2.2, everywhere | **done** (ʃ, ♭; axioms as parameters, card 104) | synthetic | Agda `--cohesion` (♭), ʃ = R-nullification, cards 104–110 | — |
| ♯ (coDisc) | P1 §2.2 (the adjoint quadruple) | **external** in `--safe` | Agda `--flat-split` is not `--safe`; agda-unimath has ♯ only with `--flat-split`. Option: ♯ as a crisp record of axioms (Shulman's spatial type theory) | Shulman 2018 [Sh] (the spatial type theory); agda-unimath `modal-type-theory.sharp-modality` (unsafe flags) | 1 week as an axiom record; no P1–P3 statement uses ♯ beyond naming it |
| Differential cohesion: 𝔻, ♭_dR, ʃ_dR, infinitesimal shape ℑ | P1 §2.1 (𝔻), §2.3 (♭_dR, Π_dR) | **done** for 𝔻 (card 104), ♭_dR/Π_dR as fibres (card 110); ℑ not needed | synthetic | cards 104, 110 | — |
| ∞-groups, deloopings, B ⊣ Ω (HA Thm 5.2.6.10) | P1 §2.4, P3 Lem 3.1 | **done** | synthetic (pointed connected types) | cubical EM spaces, cards 89, 95–96, 115 | — |
| Eilenberg–MacLane spaces, Postnikov stages | P1 §2.4.4, P3 Thm 4.6 | **done** (EM, recognition, Postnikov map for H-spaces) | synthetic | cards 95–100 | — |
| Slice ∞-toposes E/A, the tower, étale geometric morphisms (HTT Prop 6.3.5.1), parameterized Grothendieck construction (Schreiber Thm 3.4.20) | P1 §2.2–2.4 | **reachable** | synthetic: E/A internally is A → 𝒰; base change is precomposition; Σ_f ⊣ f* ⊣ Π_f is the étale triple; the tower is a sequence of families. The (∞,1)-category of slices as an external object is not needed for P1's statements | Lean cards 13–15 (1-categorical, V); Agda cards 121–126 (specified) | 2–3 weeks (L-T) |
| Beck–Chevalley cells as 2-morphisms | P1 §2.3.1, Def mech-obs-gen, P3 Thm 3.5 | **reachable** | synthetic: natural transformations between maps of families; the BC cell of a square of types is a map of fibres | card 121 (specified) | in L-T (+1 week) |
| Stable ∞-category Stab(E_ω) (HA Def 1.1.1.9), spectrum objects, T E_ω | P1 §2.3, Def being-becoming | **reachable** in the form P1 uses: Stab(E/A) as families A → Spectrum, and fibre and cofibre sequences in the shifted form (cofib f ≃ Σ fib f); the "stable ∞-category" axiom as a theorem needs spectrification (sequential colimits commuting with Ω) | synthetic (L-S, §5.A) | cubical `Homotopy.Spectrum`, `Cohomology.Base` (families of spectra); agda-unimath spectra (not cohesive) | 4–6 weeks |
| ♭, ʃ on spectra; the stable differential cohomology hexagon (Schreiber Prop 4.1.17, BNV13 Prop 3.5) | P1 §2.3, §3 | **reachable** for spectra with connected levels (all of P1's Ê) | synthetic: levelwise, through [My] Lemma 2.4.1 (`Ωʃ`, Deloop) and [Sh] Thm 6.1 | cards 110, 115 (levelwise compatibility) | in L-S |
| Lie groups (compact, non-abelian), BG, BG_conn, ʃG | P1 §2.3.1, Rem sm-app; P3 Thm 4.6, Cor 4.8, Rem postnikov-staging | **reachable** for G, BG = EM₁ G and the hexagon of BG. ʃSU(2) ≃ S³ is **research** synthetically (no known computation of the shape of a sphere of dimension ≥ 2), unless cited. BG_conn needs 𝔤-valued form classifiers (cited, as Assumption 1) | synthetic (L-G, §5.B) | U(1) only (cards 106–120) | §5.B |
| Lie algebroids, the Lie functor 𝔏𝔦𝔢 (Schreiber §3.9), Atiyah sequence | P1 Thm 5.1, §5 | **reachable** synthetically: tangent spaces via 𝔻 (Kock–Lawvere, card 104), the Lie algebroid of a crisp groupoid as 𝔻-paths (Myers, *Orbifolds as microlinear types*). In Lean, Mathlib has Lie groups but no Lie groupoids or algebroids | synthetic (L-L) | Lean cards 144–147 (local, algebraic) | 3–5 weeks |
| ∞-operads, maps of ∞-operads over Assoc (HA Def 2.1.2.10, Rem 2.1.3.4) | P1 §2.1 ("Λ modeled as a map of ∞-operads over Assoc") | **external** | Lean: Mathlib has simplicial sets, quasicategories (`SSet.Quasicategory`), the nerve; the InfinityCosmos project (Riehl–Verity's formal ∞-category theory) has ∞-cosmoi of quasicategories; **no ∞-operads** anywhere. Synthetic: no workable notion (A∞-coherence has infinitely many cells) | Mathlib quasicategories; InfinityCosmos (in progress) | months; recommend stating P1 §2.1 at the strict level (Λ is strong monoidal out of a discrete category, which is as stated, card 6) and recording the ∞-operad phrasing as a cited reading |
| E₁-algebras in Ch(k) (HA Thm 5.4.5.9), locally constant factorization algebras on ℝ | P2 Thm Lurie (cited), P2 Prop "the causal slice is an E₁-algebra", P2 Def lcFA | **external** for the (∞,1)-statement; **reachable** in Lean in a model: A∞-algebras (Stasheff) in Mathlib's `HomologicalComplex`, and lcFAs as prefactorization algebras on intervals with quasi-isomorphic structure maps. Lurie's equivalence of ∞-categories can then be stated only up to the homotopy categories (Mathlib has `HomotopyCategory`, `DerivedCategory`) | Lean | Mathlib chain complexes, derived categories; Lean card 68 (E₁ content on intervals) | A∞ and lcFA models 3–4 weeks; the full ∞-statement external (months) |
| Factorization homology, nonabelian Poincaré duality (HA Thm 5.5.6.6), Ayala–Francis | P1 §3.4 ("computes the factorization homology"), Ayala2025 Thm 1.0.1 in P1 §4 | **external** | none in Lean or Agda | — | months; interpretive sentences (decision 4) |
| Cubical sets with connections, normalization, Brown–Higgins | P2 Def HDA (X^Γ), Thm cubical-DK (cited) | **reachable** | Lean: precubical sets exist (cards 69–71, 90); add degeneracies and connections, and the normalized chain functor | Lean cards 69–74, 90 | 1–2 weeks to state; Brown–Higgins' proof feasible but long (6–8 weeks, cf. Mathlib's simplicial Dold–Kan, which exists) |
| Chains on loop spaces C_•(ΩX) as an E₁/A∞-algebra | P2 Def CFA (F(I) = C_•(ΩΓ(♭Ê\|_I); k)) | **external** | Lean: singular chains on topological spaces exist in Mathlib; C_•(ΩX) with the Pontryagin product as A∞ is not; synthetically no chains | Mathlib `AlgebraicTopology.SingularHomology` (partial) | 6+ weeks |
| Rational homotopy, Sullivan models 𝓜(−) | P2 Main Thm (iii); P4 Def 10.1 (via P2) | **reachable** synthetically as ℚ-localization (K(ℤ,2)_ℚ ≃ K(ℚ,2)); Sullivan models in Lean are **external** (CDGAs exist in Mathlib only partially; minimal models none) | synthetic localization (Cubical `HITs.Localization`) | cubical localization; EM spaces | 2–3 weeks (localization); Sullivan models months |
| (∞,n)-bordism categories, full dualizability, the Cobordism Hypothesis | P3 §5 (cited) | **external** | n = 1 reduction done (card 148); (∞,n) none | Lean card 148 | — (cited; the n = 1 form suffices for P3's sentence) |
| Complete Segal spaces, Rezk completeness; univalent categories (AKS 2015) | P3 Rem 6.3, §6 | **reachable** to state in Lean: simplicial spaces and the Segal/completeness conditions on Mathlib's simplicial objects; the AKS equivalence itself is cited | Lean | Agda card 142 (univalent categories) | 2 weeks to state |
| Directed HoTT (Riehl–Shulman), Rzk | P3 §6 | **external** (Rzk deferred, Stage 22) | — | `SurveyStage22.md` | deferred |
| Spectral theory of Laplacians; strong resolvent convergence | P1 §4.8, Lem compactness (i) | **external** in practice (Mathlib's unbounded operators are thin) | Lean | Mathlib self-adjoint bounded operators, finite-dimensional spectral theorem | 6+ weeks |
| BV Laplacian, Berezin integration | P2 quantum BV pushforward (Cattaneo cited) | **reachable** | Lean on Stage 21's super algebra | cards 137–141 | 2–3 weeks |
| Completed symmetric coalgebras, coderivations | P2 §6.6 | **reachable** | Lean (Mathlib `SymmetricAlgebra`, `TensorAlgebra`) | — | 3–4 weeks |
| BCH series in a Banach algebra | P2 Prop plaquette | **reachable** | Lean (`NormedSpace.exp`; log near 1 to build) | card 94 (O(t³)) | 4–5 weeks |
| Smooth gauge group Gau(P), one-point compactification D^cpt | P1 Lem two-Z, P3 Thm 4.1 | **reachable**: Gau(P) synthetically as sections; D^cpt via Mathlib `OnePoint` | synthetic + Lean | cards 81–86 | 2–3 weeks |

---

## 4. The cited theorems

| Cited theorem | Used by | Can be stated once … | Proof feasible? | Plan |
|---|---|---|---|---|
| Lurie, HA Thm 5.4.5.9 (E₁ ≃ lcFA on ℝ) | P2 Thm Lurie, Prop E₁ | A∞ and lcFA models (§3), or ∞-categories (external) | no (needs ∞-operads) | hypothesis in the A∞/lcFA model; P2 Prop E₁ proved conditional on it |
| Brown–Higgins 2003 (cubical Dold–Kan) | P2 Thm cubical-DK, HDA | cubical sets with connections (§3) | yes, but 6–8 weeks | hypothesis first; proof optional later |
| Lurie 2009b (Cobordism Hypothesis) | P3 Prop 5.3(iii) | n = 1 form: now | no | done in its n = 1 form (card 148); the author's sentence is proved without using it |
| de Rham (via [My] Conj 3.3.8) | P1 §3.1.2, §3.2.1 | now (`DeRham`, `Conj-3-3-8`, Cited.agda) | open synthetically | hypothesis; prove §3.1.2's closed-manifold clause conditional on it (§2) |
| Atiyah 1957 (infinitesimal bundle automorphisms) | P1 Thm 5.1 | 𝔏𝔦𝔢 of a crisp groupoid (L-L) | classically yes; synthetically plausible via microlinearity (research-level effort) | hypothesis in L-L's definitions; Thm 5.1 from `thm51_local` |
| [My] Assumption 1 (form classifiers) | P1 §3, cards 109–120 | now | Myers Rem 3.1.2 defers it (Stage 24: 1b research) | hypothesis (as now) |
| [My] Thm 2.4.2 (modal fracture hexagon) | P1 §2.3 | now | **proved** (card 110) | done |
| Schreiber Prop 4.1.17; BNV13 Prop 3.5 (stable hexagon) | P1 §2.3, eq. left-corner | spectra (L-S) | yes, levelwise from [My] Thm 2.4.2 | proof in L-S |
| HTT Prop 6.3.5.1 (slices, étale geometric morphisms); Schreiber Thm 3.4.20 | P1 §2.2 | L-T | yes in the internal form | proof in L-T |
| HA Thm 5.2.6.10 (B ⊣ Ω) | P1 §2.4 | now | yes (pointed connected types) | done (cards 89, 115) |
| HA Thm 5.5.6.6 (nonabelian Poincaré duality); Ayala2025 Thm 1.0.1; SatiSchreiber2026 Thm 5.4.24 | P1 §3.4, §4 (interpretive) | factorization homology (external) | no | decision 4: readings, not targets |
| Cattaneo2026 Thm 5.1, Cor 5.2, Thm D; Cattaneo–Mnev Lem 3.2 (BV pushforward, HPL) | P2 §2.3, quantum pushforward | BV Laplacian on the super algebra (§3) | the HPL is **proved** (P2 Thm HPL, cards 52–55); the quantum statement is feasible in finite dimensions | prove in finite dimensions; cite the general form |
| Rezk 2001; Ahrens–Kapulkin–Shulman 2015 | P3 Rem 6.3 | CSS (§3) | no (long) | hypothesis |
| Hatcher Cor 4G.3 (nerve theorem) | P2 Prop CFA-ltg | Čech nerves (Lean) | finite case done (card 64) | hypothesis for infinite covers |
| Mueller2026 Def 3.7, Thm 4.2 (O(2)-dagger) | P3 Cor 5.5(iv) | orientation reversal (§2) | not needed: P3 only negates it | state the negation |
| JWZ2026 eqs. (29)–(42), Prop A.1 | P1 §5 | now (cards 144–146) | **proved** in the local form (the BRST laws computed) | done |
| Kenig–Pavlov 2026, Grady–Pavlov 2026 (geometric field theories) | P3 §5 (comparison) | — | — | decision 4 |
| Freudenthal / homotopy groups of spheres (π₃S³ = ℤ, πₙSⁿ) | P3 Rem postnikov-staging (SU(2)) | now | in cubical (`Homotopy.Group.PinSn`) | use |

---

## 5. The two layers of the original brief

### A. The stable layer (L-S)

- **P1's stable sentences, as written.**
  - §2.3: "work in the stable $\infty$-category … given by the stable enhancement
    $\mathrm{Stab}(\mathcal{E}_\omega) \hookrightarrow T\mathcal{E}_\omega$ …, where fiber and cofiber
    sequences coincide."
  - "$\flat_{dR} A := \cofib(\flat A \to A), \qquad \Pi_{dR} A := \fib(A \to \Pi A)$."
  - eq. (left-corner): "$\LeftCorner \;:=\; \fib\bigl(\flat\Ebom \xrightarrow{\ \regintra\ } \Pi\Ebom\bigr) \;\simeq\; \Sigma^{-1}\,\Pi\flat_{dR}\Ebom$."
  - "Fix the stable cohesive homotopy type $\widehat{\mathbb{E}}_\omega \in \mathrm{Stab}(\mathcal{E}_\omega)$."
  - Def being-becoming: "$\Being_\omega \;:=\; \mathrm{Stab}(\mathcal{E}_\omega)$ … $\Becoming_\omega \;:=\; \{A\in\mathrm{Stab}(\mathcal{E}_\omega) \mid \text{the counit } \flat A \to A \text{ is an equivalence}\}$."
  - §2.4.4: "$\Sigma^{k+1}HE\simeq\tau_{\le k+1}\Pi\widehat{\mathbb{E}}_{\omega}$."
  - eq. (u1-shape): "$\Pi\widehat{\mathbb{E}}_\omega\;\simeq\;\Sigma^2H\mathbb{Z}$."
- **Synthetic form.**
  - A spectrum is a sequence of crisp pointed types Eₙ with Eₙ ≃∙ ΩEₙ₊₁. This is cubical's
    `Spectrum`, ℤ-indexed. Families A → Spectrum give Stab(E/A).
  - ♭ acts levelwise ([Sh] Thm 6.1).
  - ʃ acts levelwise when the levels are connected, by [My] Lemma 2.4.1 (`Deloop.Ωʃ`, which is
    already used). All of P1's Ê are of this kind: for U(1), Ω^∞Ê = BU(1)_conn, with deloopings
    Y_k (DeloopU1, card 116).
  - cofib f is defined as Σ fib f, the shift. That this is the cofibre, so that "fiber and cofiber
    sequences coincide", needs spectrification. That in turn needs sequential colimits commuting
    with Ω (Sojakova–van Doorn–Rijke, LICS 2020) and their interaction with ʃ. Research-adjacent:
    3+ weeks.
- **What exists.**
  - agda/cubical v0.9: `Homotopy.Prespectrum`, `Homotopy.Spectrum` (after van Doorn's thesis) and
    `Cohomology.Base` (cohomology with coefficients in a family of spectra). There is no EM spectrum
    as a `Spectrum` yet, though the EM spaces and ΩK(G,n+1) ≃ K(G,n) exist.
  - agda-unimath: prespectra, spectra, suspension prespectra, maps of prespectra; ♭/♯ with
    `--cohesion --flat-split` (not `--safe`, so not usable here); no ʃ.
- **Literature.**
  - Riley–Finster–Licata, *Synthetic Spectra via a Monadic and Comonadic Modality* (arXiv:2102.04099),
    and Riley's thesis (bunched HoTT): a different type theory, not available in Agda.
  - Myers, *Modal Fracture of Higher Groups* (arXiv:2106.15390): the unstable hexagon we use.
  - Bunke–Nikolaus–Völkl, *Differential cohomology theories as sheaves of spectra* (arXiv:1311.3188):
    the stable hexagon in the model.
  - Buchholtz–van Doorn–Rijke, *Higher Groups in HoTT* (arXiv:1802.04315): stabilization.
- **Rows that lose "unstable".** P1 eq. (u1-shape), §2.3 hexagon, §3.3.2/§3.1.2 no section, §3.3
  class sequences, §3.3.1 J(X), Lem coefficient-truncated, and P3 Cor phi-vs-reg: 6 P1 rows and 1 P3
  row. Also newly statable: P1 Def being-becoming, §2.4.4's stable form, π₀Becoming(X) = H^{n+1}.
- **Estimate.**

  | Step | What | Time |
  |---|---|---|
  | S1 | spectra of crisp pointed types; ♭ levelwise; families over A | 3–4 days |
  | S2 | ʃ on spectra with connected levels | 1 week |
  | S3 | the stable hexagon (levelwise Myers + card 115) | 1–1.5 weeks |
  | S4 | Ê_U(1) as a spectrum (Y_k), Hℤ (cubical EM), ΠÊ ≃ Σ²Hℤ, the 7 rows restated | 2 weeks |
  | S5 | spectrification and "fib = cofib" as a theorem | 3+ weeks, optional |

  **Total 4.5–5.5 weeks without S5.**

### B. Non-abelian levels (L-G)

- **What P1–P3 say.**
  - P3 Rem postnikov-staging: "each node extracts one layer, the bottom layer of its own classifier,
    isolating the obstruction class in $\pi_{k}(G)$ … and producing the truncated shape corner
    $K(E,k+1)$ … The classifier carries the rest of its Postnikov tower, with its $k$-invariants
    \cite[Thm.~3.2,~Thm.~11.1]{Shaw2026P4}."
  - P1 Rem sm-app: "the $\mathbb{Z}/2$ twist of $SO(1,3)$ spacetime".
- **What is reachable synthetically.**
  - **G and BG.** SU(2), SO(3), SO⁺(1,3) as crisp sets of matrices over the line R, with
    BG := EM₁ G. This is the U(1) pattern of card 107. Myers' hexagon (card 110) applies to any
    crisp pointed connected BG, so the *unstable hexagon of BSU(2)* is immediate: 1 week.
  - **The shape.** ʃG of a non-abelian G is the obstacle. For U(1) = R/ℤ, card 106 used the cover
    R → R/ℤ with ʃR = ∗ (Shulman; Myers, *Good Fibrations through the Modal Prism*,
    arXiv:1908.08034). For SU(2) ≅ S³ there is no contractible cover. No synthetic computation of
    the shape of a sphere of dimension ≥ 2 is known: the nLab and Myers treat the circle only.
  - **A consequence worth recording.** In cohesive HoTT, ʃBSU(2) is a delooping of ʃSU(2) ([My]
    Lemma 2.4.1). So *proving* ʃSU(2) ≃ S³ there would deloop S³. In plain HoTT that is an open
    problem: Buchholtz–Rijke, *The Cayley–Dickson Construction in HoTT* (arXiv:1610.01134), give S³
    an H-space structure, but its delooping (ℍP^∞) is open (*Hypercubical manifolds in HoTT*,
    arXiv:2506.19402).
- **Two routes.**
  - **(B-cited)** Cite "ʃ of a crisp closed manifold is its homotopy type" (true in the model:
    Schreiber §4; Shulman's real-cohesive model), in the instances ʃSU(2) ≃ S³. Then:
    - π₃ʃSU(2) ≅ ℤ (cubical `PinSn`);
    - π₁ʃSO(3) ≅ ℤ/2 from the double cover SU(2) → SO(3), whose fibres are crisp and discrete
      (a ʃ-fibration by Myers' good fibrations);
    - SO⁺(1,3) ≃ SO(3) × R³ (polar decomposition) needs the matrix square root, absent from the
      ring-only line; cite it, or state the SO(1,3) level on SO(3) (Wick-rotated, as P2 does with
      SO(4));
    - the bottom layers τ_{≤k+1}ʃBG ≃ K(E, k+1) by EM recognition (card 96): K(ℤ/2, 2) at SO(3),
      K(ℤ, 4) at SU(2).

    Estimate 2–3 weeks.
  - **(B-model)** Homotopy models as in Stage 8: S³ as an H-space (port Buchholtz–Rijke's
    Cayley–Dickson construction from Lean 2; cubical has only S¹ as an H-space), then cards 98 and
    100 at G = S³, k = 3. 1–2 weeks; restricted ("model").
- **BG_conn (𝔤-valued connections)** needs non-abelian form classifiers: Assumption 1 for Λ¹ ⊗ 𝔤.
  Cited; 2–3 weeks more.
- **Rows unlocked** (all within P1–P3):
  - P3 Cor 4.8 and Cor Constructive Sufficiency at a second level;
  - P3 Thm 4.6 for a Lie group G (EM part and H-space form);
  - P1 §2.3.1 intrinsic cell at SO(3) (E ≅ Hom(ℤ/2, ℤ/2));
  - P1 Prop stability-mechanism beyond U(1);
  - P3 Thm 3.5 and Thm 4.1 at G.

  These are restricted → closer to as stated. The *every*-level statements also need the tower
  (L-T).

---

## 6. Build order (end state: every statement of P1–P3 formally stated; every author's statement proved as written)

| Step | Layer | Content | Rows it serves | Estimate |
|---|---|---|---|---|
| 0 | audit | the 61 remarks of P1–P3 for claims; the 8 definitions without a row; decision-1 reclassification of trivial (c) rows | coverage | 1 week |
| 1 | cleanup | items needing no new layer: Stage 6 ported to Agda (C); §3.1.2 closed-manifold clause conditional on `DeRham`; U(1) clause with K(♭ℝ,2); roundtrip's "A = reg ∘ flat output" proved; ghost-number grading for P2 Prop hamiltonian; P2 SDR in `HomologicalComplex`; P3 Cor 5.5(iv) orientation reversal; P3 Defs inhabited, forward-arrow; P2 Def complex-B | ~15 rows | 3–4 weeks |
| 2 | **L-T** the tower internally | slices as families, étale triples, BC cells; P1 §2 rows and the cells | ~12 P1 rows (b)/(c) → (a) | 3–4 weeks |
| 3 | **L-S** spectra | §5.A | 7 rows lose "unstable"; Def being-becoming; Becoming rows | 4.5–5.5 weeks |
| 4 | **L-G** general crisp G | §5.B, route B-cited (decision 2) | every-level rows of P1, P3 | 3–5 weeks |
| 5 | **L-L** Lie algebroids via 𝔻 | 𝔏𝔦𝔢 of crisp groupoids, Atiyah stated as hypothesis, Thm 5.1; global BRST by gluing | P1 Thm 5.1 → counted; Cors global | 4–6 weeks |
| 6 | Lean algebra | all-orders ℓ_k on the HDA; BCH in Banach algebras; Ŝ(A[1]) and coderivations; BV Laplacian and Berezin integration; pass-filtration k ≥ 3 | P2 T-rows, 2 out-of-reach rows | 8–10 weeks |
| 7 | **L-C** cubical with connections | statement of Brown–Higgins; HDA completion | P2 Def HDA, Thm DK stated | 2 weeks (+6–8 for the proof, optional) |
| 8 | rational | ℚ-localization of K(ℤ,2) synthetically; P2 Main Thm (iii) | 1 out-of-reach row | 2–3 weeks |
| 9 | E₁ / lcFA (model) | A∞ and lcFA in Lean, Lurie's theorem stated up to homotopy categories as a hypothesis; P2 Prop E₁ conditional | P2 CFA rows | 3–4 weeks |
| 10 | external, long | (∞,1)-forms (∞-operads, chains on loop spaces, factorization homology), spectral theory for P1 §4.8 and Lem compactness (i) | the remaining M/N rows | months; decision 3 |

**Through step 9: about 33–43 weeks.**
- **At that point:** every P1–P3 statement is formally stated except those that need step 10's
  (∞,1)-notions. Every author's statement is proved as written except the M-rows that depend on
  those notions: the homotopy-level F(I), the ∞-operad reading of Λ, the factorization-homology
  sentences, and the analytic continuum limits.
- **Step 10** is the only part that needs an external library: ∞-operads, (∞,1)-categories of chain
  complexes, Mathlib's thin spectral theory.

---

## 7. Decisions for the author

1. **Definitions and trivial statements.** Faithful definitions (class (b)) count as "formally
   stated" in the end state. (c)-rows whose paper statement is itself trivial count as "proved as
   written". Agree?
2. **Shapes of non-abelian groups.** Cite "ʃ of a crisp closed manifold is its homotopy type", in
   the instances ʃSU(2) ≃ S³ (B-cited), or use homotopy models (B-model, restricted)? Proving it
   synthetically would deloop S³, which is open in plain HoTT.
3. **The (∞,1)-layer (step 10).** Build it externally (Lean: Mathlib quasicategories, InfinityCosmos)
   over months? Or state those few sentences at the strict / homotopy-category level, with the
   (∞,1)-forms recorded as cited readings?
4. **Interpretive and metatheoretic sentences.** Are these targets?
   - P1 §3.2.1 "Physically, …";
   - P1 Principle boundary-realization;
   - the factorization-homology and geometric-field-theory comparisons (P1 §3.4, P3 §5);
   - P3 §6's "which foundation suffices".
5. **The order of steps 2–9.** The proposal is by rows served per week: L-T, then L-S, then L-G.
**Decisions (Stage 26 review).**
1. "Done" = formally stated and checked. Faithful definitions, and statements that are trivial in the
   paper itself, are recorded as specified; they are not counted as content.
2. Non-abelian shapes: cite "the shape of a closed manifold is its homotopy type" as a Layer 2
   hypothesis, stated formally in the cohesive layer, with the model and citation named; the card
   records that it implies results open in plain HoTT (e.g. S³ deloops), which hold in the model.
3. The (∞,1)-layer is built externally in Lean as the last step, after the author has coordinated
   with the InfinityCosmos project. Until then those sentences are stated at the homotopy-category
   level as restricted rows.
4. Interpretive sentences (physical identifications) and metatheoretic ones (P3 §6) are not
   targets: classes "interpretive" and "metatheoretic". Principles such as Boundary Realization are
   recorded as framework axioms (specified).
5. Order: the tower, then spectra, then general G.
6. P4–P5 are dropped (the former item 6 is removed).

---

### Sources

- [Riley, Finster, Licata — Synthetic Spectra via a Monadic and Comonadic Modality (arXiv:2102.04099)](https://arxiv.org/abs/2102.04099)
- [Myers — Good Fibrations through the Modal Prism (arXiv:1908.08034)](https://arxiv.org/abs/1908.08034)
- [Myers — Modal Fracture of Higher Groups (arXiv:2106.15390)](https://arxiv.org/abs/2106.15390)
- [Myers, Riley — Commuting Cohesions (arXiv:2301.13780)](https://arxiv.org/abs/2301.13780)
- [Bunke, Nikolaus, Völkl — Differential cohomology theories as sheaves of spectra (arXiv:1311.3188)](https://arxiv.org/abs/1311.3188)
- [Buchholtz, van Doorn, Rijke — Higher Groups in Homotopy Type Theory (arXiv:1802.04315)](https://arxiv.org/abs/1802.04315)
- [Buchholtz, Rijke — The Cayley–Dickson Construction in Homotopy Type Theory (arXiv:1610.01134)](https://arxiv.org/abs/1610.01134)
- [Hypercubical manifolds in homotopy type theory (arXiv:2506.19402)](https://arxiv.org/abs/2506.19402) — delooping S³ open
- [Fiorenza, Schreiber, Stasheff — Čech cocycles for differential characteristic classes (arXiv:1011.4735)](https://arxiv.org/abs/1011.4735)
- [agda-unimath — prespectra](https://unimath.github.io/agda-unimath/synthetic-homotopy-theory.prespectra.html) (local checkout inspected: `spectra`, `prespectra`, `modal-type-theory`)
- [nLab — differential cohomology hexagon](https://ncatlab.org/nlab/show/differential+cohomology+hexagon)
- [nLab — real-cohesive homotopy type theory](https://ncatlab.org/nlab/show/real-cohesive+homotopy+type+theory)
- Shulman, *Brouwer's fixed-point theorem in real-cohesive homotopy type theory*, arXiv:1509.07584v3
  (the PDF the author attached; not in git).
- Local: agda/cubical v0.9 (`Cubical/Homotopy/Spectrum.agda`, `Prespectrum.agda`,
  `Cohomology/Base.agda`, `HITs/S3`, `HITs/RPn`, `Homotopy/HSpace.agda` (S¹ only),
  `Homotopy/Group/PinSn.agda`).
