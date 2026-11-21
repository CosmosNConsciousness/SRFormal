# Roadmap

This is the plan for formalizing P1–P3 (the versions of 21 November 2026 in [`papers/`](../papers)).
Each stage is one pull request with one statement card per theorem. Every item is marked
**formalizable** (planned) or **out of reach** (Mathlib lacks the theory; listed, not attempted).

The rules are the same as before. Work from the papers' exact statements. Where a statement is
false or needs an extra hypothesis, prove the corrected version and record it in the card's
"Differences" section. No `sorry`, no new axioms, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`.

## Done (Stages 1–2)

P3 §5 (Bord^dir_1, freeness, 𝒟, closed curves, dagger) and the syntax of P1 §2 (Λ, runs, classifiers,
the tower, slices, the lax evaluation). See [`PaperMap.md`](PaperMap.md).

## Stage 3: U(1) on the pass graph C_N (P1 §4.3, P2 §6.1–6.3). Done (cards 16–31)

Files go under `SRFormal/U1/`, with `0 < N` throughout.

| Item | Paper | Status |
|---|---|---|
| a. The incidence matrix d, (dφ)_j = φ_{j+1} − φ_j; Δ₀ = dᵀd with the explicit formula; Δ₁ = d dᵀ | P1 eq. incidence-CN, LCN, LCN-explicit | formalizable |
| b. ker d = constants, ker dᵀ = constants; the orthogonal Hodge decomposition Ω¹ = im d ⊕ ker dᵀ; harmonic projection = the mean (Coulomb gauge) | P1 §4.3, P2 §6.2 | formalizable |
| c. The spectrum Δ₀ψ_k = 4 sin²(πk/N) ψ_k; the ψ_k orthonormal; eigenvalues real, in [0, 4]; the continuum limit (N/2π)²·4 sin²(πk/N) → k² | P1 eq. LCN-eigenvalues, continuum-limit-spectrum | formalizable |
| d. The action S_DEC[φ] = ½ φᵀΔ₀φ; S[A⁽ⁿ⁾ + i dφ] = ½‖A⁽ⁿ⁾‖² + S_DEC[φ]; ½‖A⁽ⁿ⁾‖² = 2π²n²/N | P1 eq. DEC-action, Lem pairing (ii) | formalizable |
| e. The background field φ⁽ⁿ⁾_j = 2πnj/N; Hol(A⁽ⁿ⁾) = 1; holonomy is gauge invariant | P1 eq. background-field, holonomy; P2 Prop 6.12 | formalizable |
| f. Lifted gauge transformations and their winding; winding is a complete invariant; harmonic-preserving gauge transformations; the large gauge exact sequence 0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1; discretization by large gauge equivalence; P1 Lem large-gauge-charge at X = C_N | P2 Def 6.9, Props 6.10–6.12, Thm 6.13, Cor 6.14; P1 Lem large-gauge-charge | formalizable (at X = C_N only; the general statement π₀(Gau(P)) ≅ [ΠX, K(ℤ,1)] is out of reach) |
| g. g⁽ᵐ⁾ = √N ψ_m, depending on m only mod N | P1 Lem pairing (i) | formalizable |
| h. Constructivity at U(1): the winding of a lift is an integer and is computable, with a `#eval` | P3 Thm 4.9 at U(1) | formalizable (the computational content only; the identity-type reading is out of reach) |
| π₁(S¹) ≅ ℤ by the winding number | P1 §4.1 | **cheap**: Mathlib has it (`AddCircle.windingNumberIso`, `AddCircle.windingNumber_eq_div`). Stage 3 restates it and links it to the winding of a lift. The HoTT encode–decode proof itself is out of reach. |

## Stage 4: the free BV complex and its SDRs (P2 §6.1–6.6). Done (cards 32–43)

Files are under `SRFormal/SDR/`. Wherever the paper works on a finite directed graph, so does
the Lean (`FinGraph`); C_N is `FinGraph.cycle N`.

| Item | Paper | Status |
|---|---|---|
| a. The SDR structure (SDR1–SDR3, chain maps, degrees) | P2 Def "Strong Deformation Retract" | done (card 32), reusable in Stage 5 |
| b. d, d*, Δ₀, Δ₁, ℋ⁰, ℋ¹, projections, Ω⁰_red; Green's operators; commutation; curvature sector | P2 §6.2, §6.4 | done (cards 33–36) |
| c. A^BV, Q_BV, nilpotency, cohomology, B^BV | P2 §6.4.1 | done (cards 37–38) |
| d. [Q_BV, Q^GF] = degreewise Laplacian; K^BV = G ∘ Q^GF | P2 Def complex-A, Rem "Consistency" | done (card 39) |
| e. i, p, K; the doubled and un-doubled Hodge SDRs | P2 Defs 6.3–6.5, Thm "Antifield-Doubled DEC-Level SDR" | done (card 40) |
| f. The forward propagator on C_N and its doubled SDR | P2 §6.5 | done (card 41) |
| g. Q_BV is Hamiltonian for S_BV = ⟨A‡, dc⟩ | P2 Prop "Q_BV is Hamiltonian" | done with partial gradients; no super-vector-space formalism (card 42) |
| h. Linearity of the inclusion; Def_h = 0 | P2 Rem "Linearity of the inclusion" | done (card 43) |

## Stage 5: the pass chain (P2 §6.7 = P1 Prop 2.5). Formalizable

- SDR data and the Homological Perturbation Lemma in a complete filtered setting. Mathlib has no
  HPL, so it is proved here from scratch for modules over a ring with a complete filtration.
- The interaction filtration; the perturbation raises the filtration degree; the n-th pass
  contributes at degree n; causal time is the valuation; convergence of the intra-node chain.

## Stage 6: Spectral Realization on classes (P1 §3.3, P3 Lem 3.2). Formalizable as abelian-group algebra

The setting is abelian groups and the exact sequences that the fracture squares give.

- P1 Thm unit (Analysis retracts Synthesis), Thm counit (the residual), Thm coreflection (split
  idempotent, the gauge-fixed sector), and the additivity defect.
- P3 Lem 3.2 (the Synthesis–Analysis roundtrip) and Cor "Constructive Sufficiency".

The ∞-categorical statements are not formalized, only their algebra on classes.

## Stage 7: the combinatorics of P2 §3–§4. Formalizable

- The causal domain; no spacelike separation; the prefactorization structure on intervals
  (structure maps, unitality, associativity); local-to-global for interval covers; local
  constancy; F(I) a group algebra.
- HDAs, cubical chains and ∂² = 0.
- Thm 4.7's brackets and the abelian-sector corollaries.

## Out of reach

Mathlib lacks the theory for these. They are listed here and not attempted.

| Item | Paper | Missing from Mathlib |
|---|---|---|
| The shape modality Π and cohesion | P1 throughout, P3 | cohesive ∞-toposes |
| Eilenberg–MacLane spaces as homotopy types K(ℤ, n) | P1 §2.4.4, §4.1; P3 §4 | EM spaces as ∞-groupoids or homotopy types |
| The suspension identification | P1 Lem two-Z | stable homotopy, suspension isomorphisms |
| The encode–decode proof of ΩS¹ ≃ ℤ | P1 §4.1 | HoTT (univalence, higher inductive types). The classical π₁(S¹) ≅ ℤ *is* in Mathlib; see Stage 3. |
| π₀(Gau(P)) ≅ [ΠX, K(ℤ,1)] ≅ H¹(ΠX; ℤ) for general X | P1 Lem large-gauge-charge | shape, EM spaces, gauge groups of bundles. Done only at X = C_N (Stage 3). |
| Lurie's theorem (E₁-algebras as locally constant factorization algebras on ℝ) | P2 §5 | ∞-operads, factorization algebras |
| Cubical Dold–Kan | P2 §4 | cubical sets with connections, their Dold–Kan correspondence |
| The identity-type and homotopy-group theorems | P3 §3–§4 (Bidirectional Stability, Charge-as-Witness, Type Evaluation) | identity types of ∞-toposes, π_{k+1} of the shape |
| Directed HoTT comparison | P3 §6 | directed type theory, Rezk completeness |
| The Atiyah algebroid and BRST | P1 §5 | Lie algebroids, Lie differentiation of groupoids, BRST complexes |
