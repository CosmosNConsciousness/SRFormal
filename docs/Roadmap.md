# Roadmap

This is the plan for formalizing P1–P3 (the versions of 21 November 2026 in [`papers/`](../papers)).
Each stage is one pull request with one statement card per theorem.

**Status: Stages 1–7 are complete** (cards 00–79, release v1.0). **Stage 8** (the homotopy layer
in Cubical Agda, cards 80–88) is complete. **Stage 9** (closing the remaining in-reach items,
cards 89–94) is in review. Every planned item is done, possibly
with an extra hypothesis or in a restricted form, which its card records. The items **out of
reach** are those for which Mathlib lacks the theory. They are listed per stage and in the final
table, and were not attempted.

The rules are the same as before. Work from the papers' exact statements. Where a statement is
false or needs an extra hypothesis, prove the corrected version and record it in the card's
"Differences" section. No `sorry`, no new axioms, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`.

## Stages 1–2: Bord^dir_1, the syntax of P1 §2, the tower. Complete (cards 00–15)

P3 §5 (Bord^dir_1, freeness, 𝒟, closed curves, dagger) and the syntax of P1 §2 (Λ, runs, classifiers,
the tower, slices, the lax evaluation). See [`PaperMap.md`](PaperMap.md).

## Stage 3: U(1) on the pass graph C_N (P1 §4.3, P2 §6.1–6.3). Complete (cards 16–31)

Files go under `SRFormal/U1/`, with `0 < N` throughout.

| Item | Paper | Status |
|---|---|---|
| a. The incidence matrix d, (dφ)_j = φ_{j+1} − φ_j; Δ₀ = dᵀd with the explicit formula; Δ₁ = d dᵀ | P1 eq. incidence-CN, LCN, LCN-explicit | done |
| b. ker d = constants, ker dᵀ = constants; the orthogonal Hodge decomposition Ω¹ = im d ⊕ ker dᵀ; harmonic projection = the mean (Coulomb gauge) | P1 §4.3, P2 §6.2 | done |
| c. The spectrum Δ₀ψ_k = 4 sin²(πk/N) ψ_k; the ψ_k orthonormal; eigenvalues real, in [0, 4]; the continuum limit (N/2π)²·4 sin²(πk/N) → k² | P1 eq. LCN-eigenvalues, continuum-limit-spectrum | done |
| d. The action S_DEC[φ] = ½ φᵀΔ₀φ; S[A⁽ⁿ⁾ + i dφ] = ½‖A⁽ⁿ⁾‖² + S_DEC[φ]; ½‖A⁽ⁿ⁾‖² = 2π²n²/N | P1 eq. DEC-action, Lem pairing (ii) | done |
| e. The background field φ⁽ⁿ⁾_j = 2πnj/N; Hol(A⁽ⁿ⁾) = 1; holonomy is gauge invariant | P1 eq. background-field, holonomy; P2 Prop 6.12 | done |
| f. Lifted gauge transformations and their winding; winding is a complete invariant; harmonic-preserving gauge transformations; the large gauge exact sequence 0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1; discretization by large gauge equivalence; P1 Lem large-gauge-charge at X = C_N | P2 Def 6.9, Props 6.10–6.12, Thm 6.13, Cor 6.14; P1 Lem large-gauge-charge | done (at X = C_N only; the general statement π₀(Gau(P)) ≅ [ΠX, K(ℤ,1)] is out of reach) |
| g. g⁽ᵐ⁾ = √N ψ_m, depending on m only mod N | P1 Lem pairing (i) | done |
| h. Constructivity at U(1): the winding of a lift is an integer and is computable, with a `#eval` | P3 Thm 4.9 at U(1) | done (the computational content only; the identity-type reading is out of reach) |
| π₁(S¹) ≅ ℤ by the winding number | P1 §4.1 | **cheap**: Mathlib has it (`AddCircle.windingNumberIso`, `AddCircle.windingNumber_eq_div`). Stage 3 restates it and links it to the winding of a lift. The HoTT encode–decode proof itself is out of reach. |

## Stage 4: the free BV complex and its SDRs (P2 §6.1–6.6). Complete (cards 32–43)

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

## Stage 5: the pass chain (P2 §2.3, §6.6–6.8 = P1 Prop 2.5). Complete (cards 44–53)

Files are under `SRFormal/HPL/`, built on the SDR structure of card 32. Mathlib has no HPL; it
is proved here.

| Item | Paper | Status |
|---|---|---|
| a. The HPL with (id + δK)⁻¹; series forms (δK nilpotent; complete filtration) | P2 Thm "HPL", Rem "Smallness" | done (cards 44, 45) |
| b. V⟦κ⟧ as sequences, F^m; the perturbation raises filtration degree | P2 Def "filtration", Lem "filtration-raise" | done (card 46) |
| c. O_{n+1} − O_n ∈ F^{n+1} for a non-linear δ; the linear closed form; the leading coefficient from ℓ₂ alone | P2 Thm "pass-filtration" | done (cards 47, 48); the k ≥ 3 bracket terms are not constructed |
| d. The action of (ℕ, +, 0); the automaton out of Bord^dir_1 in Type | P2 Cor "valuation", P3 Cor 5.6 | done (card 49) |
| e. Convergence (i)–(v); linear case i^{(n)} → i_δ | P2 Prop "convergence" = P1 Prop 2.5 | done (card 50) |
| f. "Pass n finishes edge n"; the forward K | P2 §6.7 | done with K(0) = 0; the forward K is strictly forward only with Ā fixed (card 51) |
| g. ι_int, π_int, K_int, the pushforward; the iteration content of Thm SR-is-HPL | P2 Cors 6.x, Thm "SR-is-HPL" | done (card 52); geometric reading out of reach |
| h. The tensor-power SDR (telescoping), K ↦ K∂K | P2 §6.6 | done unsymmetrized (card 53) |

Not formalized from Stage 5, and left for later or out of reach:

- **The symmetrization to Sym^m and the completed cofree coalgebra Ŝ(A[1])**, with L∞-structures
  as square-zero coderivations, and the HPL applied on Ŝ(A[1]) (P2 §6.6). This needs the
  symmetric coalgebra, Koszul-signed symmetrizers π_m, ι_m in characteristic 0, and coderivations.
  None of these is in Mathlib.
- **The perturbation δ = Σ_{k≥2} κ^{k−1} ℓ_k(x, …, x)/k!** built from multilinear brackets on V⟦κ⟧
  (multiple Cauchy products). Only the κℓ₂ term is constructed (card 48). Stage 7 constructs ℓ₂ on
  cubical cochains through degree 2 (cards 72, 78); ℓ_k for k ≥ 3 remains out of reach.
- **The construction of the Koszul sign ε from a grading** (card 53 takes ε as data).
- **The quantum pushforward** (δ + ħΔ_BV) and the tree formulas of Cattaneo–Mnev.

## Stage 6: Spectral Realization on classes (P1 §3.3, P3 Lem roundtrip). Complete (cards 54–62)

Files are under `SRFormal/Classes/`. The setting is abstract abelian groups at a test object, with
the exactness of the fracture squares and eq. (fibq) as hypotheses (`Hexagon`).

| Item | Paper | Status |
|---|---|---|
| a. J, gauge-fixed over p, Synthesis maps, Analysis | P1 Def "The Realization maps" | done (card 54) |
| b. Thm unit (i), (ii) | P1 Thm "Analysis retracts Synthesis" | done (card 55); additive Synthesis maps need J divisible |
| c. Thm counit | P1 Thm "The residual" | done (card 56) |
| d. Thm coreflection (1)–(3) | P1 Thm "Split idempotent" | done (card 57) |
| e. Be = ker A ⊕ S_h(Bc); 0 → J → ker A → ker q → 0 | P1 §3.3.1 | done (card 58); needs an additive S_h |
| f. Def_h, Lem Landing, Thm delta-vanishes | P1 §3.3.6 | done (card 59) |
| g. Sections of q as a torsor | P1 Rem "contractible-scope" | done (card 60) |
| h. The U(1) instance at C_N | P1 Rem "contractible-scope" | done, modelled (card 61) |
| i. The roundtrip on classes | P3 Lem "roundtrip" | done, with A = reg ∘ flat output as a hypothesis (card 62) |

Out of reach from Stage 6:

- **The homotopy-level roundtrip** (P3 Lem "roundtrip"): points of the pullback, the witnessing path
  for θ(O) ≃ 0, and the descent of u ∘ ε_♭ along the full faithfulness of Disc. It needs the
  hexagon as an ∞-categorical diagram.
- **P3 Cor "Constructive Sufficiency"** (DCCT suffices). It rests on P3 Thm "Bidirectional
  Stability", which is out of reach (P3 §3–§4).
- **The categorical inputs to the class-level setting:** Being and Becoming as subcategories of
  Stab(𝓔_ω), the exactness of the class sequences from the fracture squares, the non-existence of
  a section h as a morphism (via Γ♭_dR Ê ≃ 0), and J(X) as a quotient of a real vector space (the
  source of divisibility in card 55).
- **The cohomology computations** π₀Becoming(C_N) = H²(S¹; ℤ) = 0, J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ), and the
  X = S² case.

## Stage 7: P2 §3–§5, the causal factorization algebra and the HDA. Complete (cards 63–79)

Files are under `SRFormal/CFA/` and `SRFormal/HDA/`. The CFA is the discrete model F(I) = k[G]; the
HDA results hold for every precubical set, with cochains in degrees 0–2.

| Item | Paper | Status |
|---|---|---|
| a. The causal domain; Lem no-perp | P2 Def "Directed Causal Domain", Lem "No spacelike separation" | done (card 63); proved for order-convex sets of any linear order |
| b. F(I) = k[G], ι, ν; Prop CFA-unit-assoc | P2 Defs 3.2–3.4, Prop "Unitality and Associativity" | done (card 65) |
| b. Prop CFA-lc | P2 Prop "Local Constancy" | done (card 66) |
| b. ν commutative iff G abelian | P2 Def "Binary structure maps" | done (card 67); needs k nontrivial |
| b. Prop CFA-ltg | P2 Prop "Local-to-Global Axiom" | partial (card 64): a finite causal cover of J contains J, so the finite case is trivial; the general Čech statement is out of reach (below) |
| b. The discrete content of the E₁ proposition | P2 Prop "The causal slice is an E₁-algebra" | done (card 68) |
| c. Precubical sets, pass graphs, C_N, products | P2 Def "Higher-Dimensional Automaton" | done (cards 69–70); the cube description proved for two factors |
| d. Cubical chains, ∂_□² = 0 | P2 Def "Cubical Chain Complex", Lem "∂_□² = 0" | done (card 71) |
| e. ℓ₁, ℓ₂, the Serre-diagonal cup; Thm brackets (i)–(iii) | P2 Def "Linf-HDA", Thm "The brackets" | done (cards 72–74); degrees 0–2; 2 ≠ 0 in K |
| f. Prop bch, flat-square, curvature; Cors interaction vertices, abelian sector | P2 §4.4–4.5 | done (cards 75–79) where triple products of edge values vanish (truncated exp/log) |
| g. P2 Main Theorem (i)–(iv) mapped to cards | P2 thm:main | done (`docs/PaperMap.md`) |

Out of reach from Stage 7:

- **Prop CFA-ltg for infinite causal covers.** It needs the Čech complex of a factorization algebra
  and the nerve theorem (Hatcher Cor. 4G.3). Neither is in Mathlib. For finite covers it is not
  needed (card 64).
- **The homotopy-level local observables** F(I) = C_•(ΩΓ(♭Ê|_I); k), with ι as the inverse of
  a restriction proved to be an equivalence. They need the flat moduli stack, based loop spaces
  and singular chains as E₁-algebras.
- **Lurie's theorem** (locally constant factorization algebras on ℝ ≃ E₁-algebras), the A∞
  structure, and the extension of F to finite disjoint unions of intervals.
- **The cubical completion with connections and cubical Dold–Kan** (Brown–Higgins). Mathlib has
  no cubical sets.
- **The general-degree cup product and its Leibniz rule**; ℓ_k for k ≥ 3 and the L∞-structure
  extending ℓ₁ (P2 §6.6).
- **The Baker–Campbell–Hausdorff series.** Mathlib does not have it. The plaquette statements are
  proved where O(A³) vanishes identically. The remainder bound in a Banach Lie algebra and the
  lattice-spacing scaling A = εA_μ are not formalized.
- **The r-fold cube description** of 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r for r ≥ 3, as a theorem. It follows from the
  definition by induction.

## Stage 8: the homotopy layer in Cubical Agda (P1 §4.1, Lem two-Z, Lem large-gauge-charge; P3 §2–§4). Complete (cards 80–88)

Files are under `agda/SRFormal/`, checked with `--cubical --safe --guardedness` (Agda 2.8.0,
agda/cubical v0.9) by `agda/build.sh`. Agda is installed only in a session that needs it, by
`agda/install.sh`; it is not part of the environment setup. The models: U(1) is its homotopy type
S¹ ≃ K(ℤ,1), and the shape corner is K(ℤ,2), or K(E, k+1) in general.

| Item | Paper | Status |
|---|---|---|
| 1. ΩS¹ ≃ ℤ by encode–decode | P1 §4.1 | done (card 80); the cover is the library's ℤ-fibred family |
| 2. H̃¹(S¹) ≅ H̃²(S²) by suspension, with naturality; π₂(K(ℤ,2)) ≅ ℤ | P1 Lem two-Z | done (card 81) |
| 3. π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹) ≅ ℤ with the winding reading | P1 Lem large-gauge-charge (homotopy form) | done (card 82) |
| 4. E ≅ π_{k+1}(K(E,k+1)), abelian E, every k | P3 Lem 3.1 | done (card 83) |
| 5. Ω²K(ℤ,2) ≅ ℤ, refl ↦ 0, −n cancels n | P3 Prop 2.5 | done (card 84); "no term from the tower data" is Lean card 1 |
| 6. The class equation [σ] = Σ(charge) = [η]_O; σ ∙ σ⁻¹-composite = refl | P3 Thm 3.5 at U(1) | done (card 85) |
| 7. Φ : ℤ ≅ π₂(K(ℤ,2)), 2-loops, Φ(−n) = −Φ(n) | P3 Thm 4.1 at U(1) | done (card 86) |
| 8. The Eilenberg–MacLane part for any abelian E | P3 Thm 4.6 | done (card 87) |
| 9. G a connected H-space: free = based classes, [S^k, G] ≅ π_k(G), Φ_G | P3 Thm 4.6 | done (card 88); π_k(G) ≅ E a hypothesis |

Out of reach from Stage 8:

- **The shape modality.** It is needed for eq. u1-shape (Ω^∞Π Ê_ω ≃ B(Π U(1)) ≃ K(ℤ,2),
  Π Ê_ω ≃ Σ²Hℤ), for U(1) ≃ K(ℤ,1) read as the shape of the Lie group, and for the halting
  condition τ_{≤k+1} Π Ê_ω ≃ B^{k+1}E (a hypothesis in card 83).
- **U(1) as a Lie group, and the smooth gauge group Gau(P).** These are needed for
  π₀(Gau(P)) ≅ H¹(Π X; ℤ) for general X, and for G a connected Lie group in Thm 4.6. Cubical Agda
  has no real numbers with their topology.
- **D^cpt ≅ S².** The compactly supported maps on the open causal diamond D ≅ ℝ² and its one-point
  compactification (Thm 4.1, eqs. PT and continuum-limit), which are point-set topology of ℝ².
- **P3 Cor 4.8** (Structural Verification of the Tower). It quantifies over every level and uses
  the halting condition. Its per-level content is card 87.
- **Reading [η] as the Beck–Chevalley cell.** That [η]_O is the 2-cell the causal transition
  produces, the tautological class of the tower, is a statement about ∞-toposes. Cards 84 and 85
  take [η]_O := (ε ∘ Σg)*ι as a definition.
- **The Postnikov-stage map G → K(E, k)** for a (k−1)-connected G, and the group structure on
  [S^k, G] (the pointwise H-space product versus the π_k group law, Eckmann–Hilton). Card 88 takes
  π_k(G) ≅ E as a hypothesis and proves the charge bijection. Stage 9 does the group structure at
  k = 1 and removes the hypothesis by taking E := π_k(G) (cards 92, 93); see below.

## Stage 9: closing the remaining in-reach items. In review (cards 89–94)

Each item names its paper statement and PaperMap row, and says what it changes.

| Item | Paper statement and row | Result |
|---|---|---|
| 1. Lem 3.1 at k = 0 for non-abelian G | P3 Lem 3.1 at k = 0, which P1 eq. (halting) allows for non-abelian E; row "P3 Lem 3.1" | done (Agda card 89): removes the abelian hypothesis at k = 0 |
| 2. The r-fold cube description | P2 Def HDA, "n-cubes are the n-tuples of passes of n distinct processes…"; row "P2 Def HDA (𝒢₁ ⊗ ⋯ ⊗ 𝒢_r)" | done (Lean card 90): row moves from restricted to as stated |
| 3. π₁(C_N) ≅ ℤ | P2 Cor 6.14 / P1 §4.6, Hom(π₁(C_N), U(1)); the gap in Lean cards 24, 28 | done (Agda card 91): adds a row, as stated; also π₀(\|C_N\| → S¹) ≅ ℤ |
| 4. The group structure on [S^k, G], Φ_G a group iso | P3 Thm 4.6, "both are isomorphisms of groups … so Φ is one too"; row "P3 Thm 4.6, G a connected H-space" | partial (Agda card 92): done at k = 1; k ≥ 2 not done |
| 5. The cubical cup in every degree, with its Leibniz rule | P2 Def Linf-HDA, Thm brackets (i) | dropped: P2 uses only L⁰, L¹, L² (no C³ or L³ occurs), all covered by card 72 |
| 6. CFA-ltg for finite covers, combinatorially | P2 Prop CFA-ltg; row "P2 … Local-to-Global" (card 64) | folded into card 64: a finite causal cover contains J, so a combinatorial proof would only restate it |
| 7. The Postnikov map G → K(π_k G, k) | P3 Thm 4.6, "the map G → K(E, k) that the Postnikov stage supplies"; row "P3 Thm 4.6, G a connected H-space" | partial (Agda card 93): E := π_k(G), proved abelian, removes the π_k(G) ≅ E hypothesis; the Postnikov map itself is blocked (no EM recognition, uniqueness or torsor theory in agda/cubical v0.9) |
| 8. Second-order BCH with a remainder in a Banach algebra | P2 Prop bch, "+ O(A³)" and "third order in the lattice spacing under A = εA_μ" | done (Lean card 94): adds a row (exponential form, along the scaling) |

Still out of reach after Stage 9:

- **The Postnikov map G → K(π_k G, k)** (the EM recognition theorem). This is formalizable in
  principle but is a multi-day development.
- **The charge group at k ≥ 2.** The pointwise product on [S^k, G] versus the π_k group law
  through k-fold loops.
- **The general-degree cubical cup and Leibniz rule**, which P2 does not use.
- **The full BCH series and a logarithm on Banach algebras.**
- Everything in the table below.

## Out of reach

Mathlib lacks the theory for these, and so does the cubical library for those marked "(in Cubical
Agda)". They are listed here and not attempted. Where Stage 8 proves the homotopy content in
Cubical Agda, the row says so.

| Item | Paper | Missing |
|---|---|---|
| The shape modality Π and cohesion | P1 throughout, P3 | cohesive ∞-toposes |
| Eilenberg–MacLane spaces as homotopy types K(ℤ, n) | P1 §2.4.4, §4.1; P3 §4 | EM spaces as ∞-groupoids or homotopy types. In Cubical Agda the library has them; Stage 8 uses them (cards 81–87). |
| The suspension identification | P1 Lem two-Z | stable homotopy, suspension isomorphisms. Done in Cubical Agda (Stage 8, card 81), with the shape corner modelled by K(ℤ,2). |
| The encode–decode proof of ΩS¹ ≃ ℤ in Lean | P1 §4.1 | HoTT (univalence, higher inductive types). The classical π₁(S¹) ≅ ℤ *is* in Mathlib; see Stage 3. Done in Cubical Agda (Stage 8, card 80). |
| π₀(Gau(P)) ≅ [ΠX, K(ℤ,1)] ≅ H¹(ΠX; ℤ) for general X | P1 Lem large-gauge-charge | shape, EM spaces, gauge groups of bundles. Done only at X = C_N (Stage 3), and in homotopy form at X = S¹ in Cubical Agda (Stage 8, card 82). |
| Lurie's theorem (E₁-algebras as locally constant factorization algebras on ℝ) | P2 §5 | ∞-operads, factorization algebras |
| Cubical Dold–Kan | P2 §4 | cubical sets with connections, their Dold–Kan correspondence |
| The nerve theorem and Čech complexes of factorization algebras | P2 Prop CFA-ltg | nerves of covers, Čech descent for factorization algebras |
| The Baker–Campbell–Hausdorff series | P2 Prop bch | the BCH series in a Lie algebra or Banach algebra. Second order is done exactly in the truncated setting (card 75) and with an O(t³) remainder in a Banach algebra (card 94). |
| The identity-type and homotopy-group theorems | P3 §3–§4 (Bidirectional Stability, Charge-as-Witness, Type Evaluation) | identity types of ∞-toposes, π_{k+1} of the shape. Their homotopy content at U(1), and the EM part of Thm 4.6, are done in Cubical Agda (Stage 8, cards 84–88); the ∞-topos readings remain out of reach. |
| Directed HoTT comparison | P3 §6 | directed type theory, Rezk completeness |
| The Atiyah algebroid and BRST | P1 §5 | Lie algebroids, Lie differentiation of groupoids, BRST complexes |
| U(1) as a Lie group; smooth gauge groups Gau(P) | P1 Lem large-gauge-charge, P3 Def "charge", Thm 4.6 | real numbers with their topology, Lie groups (in Cubical Agda) |
| D^cpt ≅ S² for the open causal diamond | P3 Thm 4.1 | point-set topology of ℝ², one-point compactification, compactly supported maps |
| P3 Cor 4.8 (Structural Verification of the Tower) | P3 §4.3 | the tower of slice ∞-toposes and the halting condition |
| [η] as the Beck–Chevalley 2-cell of the tower | P3 Prop 2.5, Thm 3.5, Lem 3.1 | ∞-toposes, base change, Beck–Chevalley cells |
