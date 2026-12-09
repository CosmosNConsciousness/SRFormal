# Remark audit (Step 0 of the build order, `SurveyStage26.md` §6)

Stage 26 review: "Step 0: audit the 61 remarks (classify each: author's claim / definition / cited /
interpretive / metatheoretic) and add the 8 missing definition rows."

**Classes** (Stage 26 review, decision 4):
- **A**: an author's claim, a formalization target;
- **D**: a definition, notation or framework convention (specified, not counted);
- **C**: restates or applies a cited result (a hypothesis, not a target);
- **I**: interpretive (a physical identification or reading), not a target;
- **M**: metatheoretic (about foundations or which logic suffices), not a target.

A remark with several kinds of sentence gets several classes; the A-part is listed explicitly.

**Status of each A-claim:**
- **covered**: by an existing PaperMap row and card;
- **pending (step n)**: a new row in the PaperMap's "Pending" section, assigned to step n of the
  build order.

## P1 (22 remarks)

| # | Remark (label) | Classes | A-claim and status |
|---|---|---|---|
| 1 | Status of the classifying objects (rem:classifying-objects-status) | D, A | D: ω ↦ A_ω is the model, a specification. A: "a classifier that is not simply connected cannot enter with its intrinsic cell silent". **Pending (step 4)**; at U(1) it is card 124's intrinsic cell |
| 2 | Standard Model Applications (rem:sm-app) | I | — (physical identifications; P5) |
| 3 | Chaining and promotion are independent (rem:termination-independent) | A, D | A: the limit is attained at no finite pass exactly when infinitely many increments are non-zero. **Covered**: P1 Prop 2.5(iv) = P2 Prop Convergence, card 50 (`nonattainment`). D: promotion is independent of the chain |
| 4 | The shape corner and the extracted invariant (rem:shape-corner-identification) | A | "Π𝐁G_conn ≃ 𝐁(ΠG), which agrees with the discrete 𝐁^{k+1}E only when ΠG is itself K(E,k)". **Pending (step 4)**; the U(1) case is covered (cards 108, 111) |
| 5 | The two regulators (rem:reg-inter-vs-intra) | D, A | A: reg^intra "is a morphism that is not an equivalence". **Covered**: card 129 (zero on π₂, while π₂ of the target is ℤ). D: reg^inter is an assignment between levels |
| 6 | Mechanism 1 is the worked instance (rem:mech1-is-boundary) | A, I | A: "The extracted obstruction E ≅ π₁(U(1)) ≅ ℤ is precisely that deck group". **Covered**: card 106 (the cover R → R/ℤ with fibre ℤ). I: the remaining sentences |
| 7 | The spectral engine of progression (rem:spectral-engine) | I | — (a reading of the Principle) |
| 8 | Status and scope (rem:boundary-status) | I, D | — (the Principle as a selection rule; its physical form) |
| 9 | The left corner is real-valued (rem:left-corner-real) | A, I | A: for ordinary differential cohomology the left corner is Hⁿ(X; ℝ). **Pending (step 3)**; n = 1 is covered (card 118, ♭G∞ ≃ K(♭ℝ,1)). I: Aharonov–Bohm |
| 10 | The flat output and the charge are different data (rem:flat-vs-charge) | A | A1: at ΠX ≃ S¹ the flat output's components form Hom(π₁X, U(1)) ≅ U(1). A2: Ω^∞ΓÊ ≃ 𝐁U(1)^disc is 1-truncated (**covered**, card 128). A1 **pending (step 1)** |
| 11 | Why 𝔸 is the shape unit (rem:A-is-u) | A | **Covered**: P3 Lem roundtrip / P1 Rem row (card 62) |
| 12 | Where curvature is recorded (rem:no-curvature-detection) | A | "Any functor factoring through either modality is therefore unable to register θ(𝒪)". **Pending (step 3)** |
| 13 | Physical reading, and the two registers (rem:counit-physical) | I, A | A: the residual "vanishes exactly on the gauge-fixed sector". **Covered**: Thm "The residual", card 56. I: the rest |
| 14 | The scope of the adjunction (rem:no-strict-adjunction) | A | A1: a counit 𝕊_h𝔸 ⇒ id of maps into a set forces 𝕊_h𝔸 = id, which fails when ker 𝔸 ≠ 0. A2: no section h is a morphism, so 𝕊_h is not natural in X (**covered**, card 112). A1 **pending (step 1)** |
| 15 | The choice of section, and the flat holonomy (rem:contractible-scope) | A | **Covered**: Rem "The choice of section" rows (cards 54–62, 118) |
| 16 | The locus of non-linearity (rem:nonlinearity-locus) | A, C | A: at abelian levels the harmonic projection is linear, so Thm delta-vanishes applies. **Covered**: Thm "Additivity in the stable sector" row. C: Singer's theorem (via P4) |
| 17 | Causal Stability and the Hexagon (rem:causal-stability) | A, M | A: the second-order identity type at the shape corner is a group inhabited by refl_refl; the defect is of class, not of inhabitation. **Covered**: P3 Prop 2.5, card 84. M: the rest |
| 18 | The fiber of reg^intra (rem:reg-intra-scope) | A | **Covered**: cards 128, 129 |
| 19 | Two normalizations of N → ∞ (rem:two-limits) | A, I | A: a⁻²Δ₀^{C_N} → −d²/dθ². **Covered** (eigenvalues, restricted): continuum-limit row, card 20. I: the half-line limit and its use |
| 20 | The charge and the bundle class (rem:charge-not-chern) | A | **Covered**: H²(S¹; ℤ) = 0 (card 102); H¹ classifies gauge transformations up to homotopy (cards 24, 82) |
| 21 | The two routes to ℤ (rem:two-Z-role) | A | **Covered**: Lem two-Z (cards 81, 103) |
| 22 | Relation to the classical Atiyah sequence | C | — (Atiyah 1957; card 147, Cited.agda). Since item 90 (P1 with one added sentence): the higher Atiyah sequence for higher principal bundles, citing Borsten et al. 2026; also C, not a target |

## P2 (19 remarks)

| # | Remark (label) | Classes | A-claim and status |
|---|---|---|---|
| 1 | The two regulators (rem:two-regulators) | A, D | A: ΓBU(1)_conn ≃ BU(1)^disc; the fiber of reg^intra is the left corner, generally non-trivial. **Covered**: cards 128, 143 |
| 2 | The Directed Causal Base and DEC (rem:recap-DEC) | A, I | A: Δ₀ = 2I − Adj, λ_k = 4 sin²(πk/N). **Covered**: P1 §4.3 rows. I: "requires no analytic continuum limit" |
| 3 | Notation of Cattaneo2026 (rem:CM-notation) | D, C | — |
| 4 | The structure maps of 𝓕 (rem:shape-mismatch) | A | A1: eq. (preFA-mult) never applies to a causally disconnected pair (**covered**, Lem no-perp, card 63). A2: no canonical ΠÊ\|_I ≃ Γ(♭Ê\|_I) (**covered** at U(1), card 129) |
| 5 | Concatenation is the source of the algebra structure (rem:concat-is-product) | A | "𝓕 is a factorization algebra in the sense of Definition~\ref{def:FA}". **Pending until Step 10** (decision of 3 December). Cards 181, 182 prove it in degree 0 for the discrete model (and every locally constant prefactorization algebra); P2's F with chains on loop spaces needs the (∞,1)-layer |
| 6 | Physical Interpretation of the Cubes | A, I | A: "∂_□(x) … is non-zero whenever the four edges are distinct". **Pending (step 1)**. I: particles, forces |
| 7 | Grading and the causal base (rem:carrier-grading) | A, I | A: "C²(HDA) is in general non-zero". **Pending (step 1)** |
| 8 | Physical Summary of the Linearization (rem:DK-summary) | I | — (a summary of formalized results) |
| 9 | Where directedness resides (rem:directedness-located) | M | — |
| 10 | SDR Verification across Continuum Levels (rem:so13-sdr) | C | — (P4, P6: dropped) |
| 11 | Scope of the large gauge quotient (rem:largegauge-scope) | A | **Covered**: im d ⊥ ker d* and Thm 6.13 (cards 27, 42) |
| 12 | Linearity of the inclusion (rem:i-linear) | A | **Covered**: its row |
| 13 | Algebraic Convergence of the Interacting Pushforward (rem:algebraic-convergence) | A, C | A: κ-adic convergence, not resting on finite dimension. **Covered**: card 50. C: Cattaneo Thm 5.1 |
| 14 | Terminology: Antifield versus Antighost (rem:terminology) | D | — |
| 15 | Consistency with the General SDR Data (rem:consistency) | A | **Covered**: its row |
| 16 | Scope of the antifield construction (rem:antifield-scope) | A, I | A1: on a 1-dimensional base the curvature sector vanishes (**covered**, card 36). A2: "On a base of dimension at least two … the curvature sector is non-zero and the Koszul--Tate map no longer vanishes": **pending (step 6)** |
| 17 | Smallness of the perturbation (rem:smallness) | A | **Covered**: its row |
| 18 | Convergence of the chain (rem:no-termination) | A | **Covered**: card 50 and the pass-filtration cards ((−Kδ)ⁿi on Sym^m is in the §6.6 row, step 6) |
| 19 | The regulator's role (rem:reg-role-in-HPL) | A, I | A: "at the U(1) level it carries no rational content" (Thm main (iii)). **Pending (step 8)** |

## P3 (20 remarks)

| # | Remark (label) | Classes | A-claim and status |
|---|---|---|---|
| 1 | Holonomy and the charge are different data (rem:spec-correction) | A, I | **Covered**: Thm 6.13 (card 27), Hol(A⁽ⁿ⁾) = 1 |
| 2 | The obstruction class (rem:inhabited-vs-null) | A | **Covered**: card 84 |
| 3 | What the framework must supply (rem:tension) | A, M | A: the roundtrip is the identity only if the return carries −[η]. **Covered**: card 85 |
| 4 | Shape preservation versus charge transport (rem:loop-application) | A | **Covered**: card 129 (π₂(ΓÊ) = 0) |
| 5 | Scope of Lemma roundtrip (rem:flatness-holds) | A | **Covered**: Ω² = 0 on C_N (card 36); 𝔸 ∘ 𝕊_h ≃ id without the flatness hypothesis (card 55) |
| 6 | Inductive Maintenance of the DCCT Environment (rem:inductive-maintenance) | M | — |
| 7 | Measurement as the Inverse Path (rem:physical-meaning) | I | — |
| 8 | A moduli-of-submanifolds reading (rem:ayala-scope) | C, I | — (Ayala 2025 Thm 1.0.1) |
| 9 | Winding number versus bundle topology (rem:not-chern) | A | **Covered**: cards 102, 81 |
| 10 | Computational Interpretation of Compactification (rem:compactification-halting) | A, I | A: "D ≅ ℝ² is contractible, so Map(D, K(ℤ,2)) ≃ K(ℤ,2), whose set of components is a point". **Pending (step 1)**. I: Smyth's dictionary |
| 11 | Postnikov staging and base promotion (rem:postnikov-staging) | A, C | A: one Postnikov layer per node; at ΠX ≃ S^k, π₀Gau(P) = [X,G] ≅ π_k(G). **Pending (step 4)**; [S^k, G] ≅ π_k(G) for connected H-spaces is covered (cards 92, 93, 100). C: P4 Thm 3.2, 11.1 (dropped) |
| 12 | Why the subdivision is retained (rem:why-combinatorial) | I, D | — |
| 13 | The dagger on 2-cells (rem:dagger-2cells) | A | **Covered**: σ ↦ σ⁻¹ is inversion in π₂ (card 85); no dualizability (card 3) |
| 14 | Bialgebraic Duality across Tower and Hexagon Scales (rem:automata-duality) | I | — |
| 15 | The scope of the return path (rem:no-ctc) | A | **Covered**: Cor no-inverse (cards 2, 3, 7) |
| 16 | Isotopies, group completion (rem:kp-group-completion) | C | — (Kenig–Pavlov Cor 4.2.11) |
| 17 | dHoTT vs. Dynamically Constructed Inverses (prop:distinction) | M | — (card 127's rewording adopted in the text of 2 December: "Path induction gives every $2$-cell an inverse") |
| 18 | Spectral Realization and Rezk Completeness (rem:directed-univalence) | M, C | — (Riehl 2017) |
| 19 | Completeness of the causal syntax (rem:relative-rezk-nerve) | A | **Covered**: card 142 |
| 20 | Constructive Existence, WLPO, and the BHK Interpretation (rem:bhk-interpretation) | M | — |

## Tally

| | Remarks | with an A-claim | A covered | A pending | only D/C/I/M |
|---|---|---|---|---|---|
| P1 | 22 | 18 | 12 | 6 (1, 4, 9, 10, 12, 14) | 4 |
| P2 | 19 | 14 | 9 | 5 (5, 6, 7, 16, 19) | 5 |
| P3 | 20 | 11 | 9 | 2 (10, 11) | 9 |
| **Total** | **61** | **43** | **30** | **13** | **18** |

The 13 pending claims are rows of the PaperMap's new "Pending" section. Each is assigned to its step.
