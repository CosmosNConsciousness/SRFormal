# Roadmap

> **Current state (9 December 2026).** This file is the plan and its history. For what is proved
> now, see [`docs/PaperMap.md`](PaperMap.md) (every row, with its class and cards) and
> [`docs/ReleaseNote.md`](ReleaseNote.md) (summary, counts, ledger groups, what is not done).
> The papers under `papers/` are now the published versions (Zenodo; DOIs in the README). The
> "releases" v1.0–v1.2 named below were drafts whose tags were never created; the release being
> prepared is v1.0 of `docs/ReleaseNote.md`.

This is the plan for formalizing P1–P3 (the versions of 2 December 2026 in [`papers/`](../papers),
read with the decisions of 3 December; the plan began on the versions of 21 November).
Each stage is one pull request with one statement card per theorem.

**Status: Stages 1–7 are complete** (cards 00–79, release v1.0). **Stage 8** (the homotopy layer
in Cubical Agda, cards 80–88) is complete. **Stage 9** (closing the remaining in-reach items,
cards 89–94) is complete. **Stage 10** (Eilenberg–MacLane recognition and the charge group for
every k, cards 95–100) is complete. **Stage 11** (three partial upgrades from the final
out-of-reach list, cards 101–103) is complete. Every planned item is done, possibly
with an extra hypothesis or in a restricted form, which its card records. The items **out of
reach** are those for which Mathlib (or the cubical library) lacks the theory. They are listed
per stage, in the final list after Stage 10 and in the final table, and were not attempted.

**Current status (9 December 2026).** The paragraph above is the status after Stage 11. Since
then Stages 12–26, Steps 0–9 of 3 December, the rounds after the reviews of #55–#58 and #59–#63,
and the four pull requests answering the read-only audit of 82a1779 (#67–#70) are done. The
counts are in `docs/PaperMap.md` (Summary): 102 counted rows (72 Lean, 30 Agda; 39 as stated,
63 restricted), 4 second rows, 43 specified, 2 out of reach. Ledger groups of the counted rows:
(a) 72, (b1) 8, (b2) 2, (c) 12, (d) 10. Step 10 has not started.

**Scope boundary (recorded in the last round before release).** The repository's scope is
P1–P3. Its boundary is the two-level run of card 214 (#83): the U(1) pass, then the promotion to
SU(2). On the data P1–P3 produce that promotion is passive (the promotion datum is contractible,
no second pass is seeded), as P1 says ("A promotion may also be silent, when the classifier that
enters has cells that are equivalences on the data reached [P5 §4]") and, per the author, as P5's
Prop silent states. Non-passive data are referred by P1 to [P5] (§4.2, Prop 6.1). They are not a
gap of this repository and are not planned here; P4–P5 were dropped at the Stage 26 review.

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
| c. O_{n+1} − O_n ∈ F^{n+1} for a non-linear δ; the linear closed form; the leading coefficient from ℓ₂ alone | P2 Thm "pass-filtration" | done (cards 47, 48); the k ≥ 3 bracket terms since Step 10a (b) (card 178) |
| d. The action of (ℕ, +, 0); the automaton out of Bord^dir_1 in Type | P2 Cor "valuation", P3 Cor 5.6 | done (card 49) |
| e. Convergence (i)–(v); linear case i^{(n)} → i_δ | P2 Prop "convergence" = P1 Prop 2.5 | done (card 50) |
| f. "Pass n finishes edge n"; the forward K | P2 §6.7 | done with K(0) = 0; the forward K is strictly forward only with Ā fixed (card 51) |
| g. ι_int, π_int, K_int, the pushforward; the iteration content of Thm SR-is-HPL | P2 Cors 6.x, Thm "SR-is-HPL" | done (card 52); geometric reading out of reach |
| h. The tensor-power SDR (telescoping), K ↦ K∂K | P2 §6.6 | done unsymmetrized (card 53) |

Not formalized from Stage 5, and left for later or out of reach:

- **The symmetrization to Sym^m and the completed cofree coalgebra Ŝ(A[1])**, with L∞-structures
  as square-zero coderivations, and the HPL applied on Ŝ(A[1]) (P2 §6.6). This needs the
  symmetric coalgebra, Koszul-signed symmetrizers π_m, ι_m in characteristic 0, and coderivations.
  None of these is in Mathlib. (Step 6 of 3 December: the symmetrizers, Sym^m, Π_m and the HPL on
  Ŝ(A[1]) are done, card 190; coderivations on the tensor coalgebra, card 191.)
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
  needed (card 64). *Since Step 10a (c):* done in degree 0 for every locally constant
  prefactorization algebra (cards 181, 182), with the Weiss condition in place of the nerve
  theorem.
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
| 5. Ω²K(ℤ,2) ≅ ℤ, refl ↦ 0, −n cancels n | P3 Prop 2.6 | done (card 84); "no term from the tower data" is Lean card 1 |
| 6. The class equation [σ] = Σ(charge) = [η]_O; σ ∙ σ⁻¹-composite = refl | P3 Thm 3.5 at U(1) | done (card 85) |
| 7. Φ : ℤ ≅ π₂(K(ℤ,2)), 2-loops, Φ(−n) = −Φ(n) | P3 Thm 4.1 at U(1) | done (card 86) |
| 8. The Eilenberg–MacLane part for any abelian E | P3 Thm 4.6 | done (card 87) |
| 9. G a connected H-space: free = based classes, [S^k, G] ≅ π_k(G), Φ_G | P3 Thm 4.6 | done (card 88); π_k(G) ≅ E a hypothesis |

Out of reach from Stage 8:

- **The shape modality.** (Stage 13 adds it synthetically, from axioms: cards 104–108.) It is needed for eq. u1-shape (Ω^∞Π Ê_ω ≃ B(Π U(1)) ≃ K(ℤ,2),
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
  take [η]_O := (ε ∘ Σg)*ι as a definition. At U(1), card 201 (round of 9 December) proves that
  this definition is the value on the state of the intrinsic cell's class (card 124's e₁), and
  states η̄ · σ⁻¹ = refl on the cell's 2-loop.
- **The Postnikov-stage map G → K(E, k)** for a (k−1)-connected G, and the group structure on
  [S^k, G] (the pointwise H-space product versus the π_k group law, Eckmann–Hilton). Card 88 takes
  π_k(G) ≅ E as a hypothesis and proves the charge bijection. Stage 9 does the group structure at
  k = 1 and removes the hypothesis by taking E := π_k(G) (cards 92, 93). Stage 10 constructs the
  Postnikov map (card 98) and does the group structure for every k (card 100). The round of 9
  December makes Thm 4.6's identification explicit through the Postnikov map (card 203,
  `ηO-is-charge`, as a bijection), and proves Lem 3.1's delooping and the class id_E with P1's E
  for every k ≥ 1 (card 202). After the paper pass of 9 December (item 2, card 207) χ is a group
  homomorphism, so the charge identification πₖG ≅ E and Thm 4.6's Φ are group isos, every k ≥ 1.

## Stage 9: closing the remaining in-reach items. Complete (cards 89–94)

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

- ~~The Postnikov map G → K(π_k G, k)~~ (the EM recognition theorem): done in Stage 10 (cards 95–98).
- ~~The charge group at k ≥ 2~~: done in Stage 10 (card 100).
- **The general-degree cubical cup and Leibniz rule**, which P2 does not use.
- **The full BCH series and a logarithm on Banach algebras.**
- Everything in the table below.

## Stage 10: Eilenberg–MacLane recognition and the charge group for every k. Complete (cards 95–100)

Both items are done, with no blocker. Each milestone was committed when it checked.

| Item | Paper statement and row | Result |
|---|---|---|
| 1a. EM recognition at n = 1 | behind P1 eq. (halting) at k = 0 (any group); row "P1 eq. (halting)" | done (Agda card 95): a pointed connected 1-type with π₁ ≅ G is K(G,1), any G |
| 1b. EM recognition for every n | behind P1 eq. (halting) for k ≥ 1; row "P1 eq. (halting)" | done (Agda card 96): a pointed (n−1)-connected n-truncated X with π_n ≅ G (abelian for n ≥ 2) is K(G,n) |
| 1c. The halting form | P1 eq. (halting), "𝐁^{k+1}E ≃ τ_{≤k+1} Π Ê_ω", shape as a parameter; rows "P1 eq. (halting)" (new) and "P3 Lem 3.1" | done (Agda card 97): adds a row (restricted: X stands for Π Ê_ω). Card 83's halting hypothesis becomes "the corner is k-connected with π_{k+1} ≅ E" |
| 1c. The Postnikov map | P3 Thm 4.6, "the map G → K(E, k) that the Postnikov stage supplies"; row "P3 Thm 4.6, G a connected H-space" | done (Agda card 98): G → τ_{≤k} G ≃∙ K(π_k G, k) for (k−1)-connected G; completes card 93 |
| 1c. At U(1) | P1 eq. (u1-shape), "Π U(1) ≃ K(ℤ,1)", "K(ℤ,2)"; row "P1 Lem large-gauge-charge (homotopy form)" | done (Agda card 99): S¹ ≃∙ K(ℤ,1); coHomK 2 ≃∙ K(ℤ,2) (cards 80–86 and 83/87 use the same space); τ_{≤2} S² ≃∙ K(ℤ,2) |
| 2. The charge group for every k | P3 Thm 4.6, "both are isomorphisms of groups … so Φ is one too"; row "P3 Thm 4.6, G a connected H-space" | done (Agda card 100): Eckmann–Hilton at level k for an H-space; [S^k, G] with the pointwise product is a group ≅ π_k(G), and Φ_G is a group isomorphism for every k; completes card 92 |

No paper findings: every statement held as written, under the models already in use (cards 83, 88).

## Stage 11: three partial upgrades from the final list. Complete (cards 101–103)

| Item | Paper statement and row | Result |
|---|---|---|
| 1. The hom-sets of Bord^dir_1 | P3 Prop bord-free (Prop 5.4), proof: "a general morphism is therefore a permutation of the factors composed with a tuple of powers of f"; row "P3 Prop 5.4" | done (Lean card 101): ℕ ≀ Sₙ := (Fin n → ℕ) × Perm (Fin n) with the twisted product; End(x^{⊗n}) ≃* ℕ ≀ Sₙ; through Stage 1's freeness, each endomorphism is uniquely (f^{a₀} ⊗ ⋯ ⊗ f^{a_{n−1}}) ≫ P σ. Leaves the out-of-reach list; the row stays "as stated" |
| 2. J(C_N) at the U(1) level | P1 §3.3, after Thm coreflection: "J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)", "π₀Becoming_ω(C_N) = H²(S¹; ℤ) = 0", "J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ) ≅ (ℋ¹⊗𝔲(1))/ℤ ≅ U(1)"; two new rows | done (Lean card 102), restricted: H¹(C_N; ℝ) ≅ ℝ and H¹(C_N; ℤ) ≅ ℤ by the total holonomy, J(C_N) ≅ ℝ/ℤ ≅ U(1), H¹(C_N; ℝ) ≅ ℋ¹ (cards 17–18), H²(C_N; ℤ) = 0. The identifications with J(X) = im(left corner) and π₀Becoming stay out of reach |
| 3. The X = S² case | P1 §3.3: "At X = S², … J(S²) = 0"; new row | done (Agda card 103), restricted: H¹(S²; G) = 0 for every abelian G; J(S²) = 0 with ℝ and ℤ as parameters; the charge is H²(S²; ℤ) ≅ ℤ by Lem two-Z (card 81) |

No paper findings.

## Final list: P1–P3 statements out of reach after Stage 11

These are the 15 statements counted as out of reach in [`PaperMap.md`](PaperMap.md) (P1 4, P2 7,
P3 4), each with the theory that is missing. The missing theory is in neither Mathlib nor
agda/cubical v0.9. Stage 11 removed three P1 items (J(C_N), π₀Becoming(C_N) = 0, the X = S² case:
cards 102, 103) and one P3 item (the wreath product: card 101).

| Paper | Statement | Missing theory |
|---|---|---|
| P1 | eq. u1-shape as spectra: Π Ê_ω ≃ Σ²Hℤ, and with BU(1)_conn | spectra; [My]'s form classifiers (target (c)). The unstable ʃU(1) ≃ S¹ and ʃBU(1) ≃∙ K(ℤ,2) are done synthetically from the axioms (Stage 13, cards 106, 108); U(1) ≃ K(ℤ,1) for the homotopy type S¹ is card 99; the halting form with the shape as a parameter is card 97 |
| P1 | Thm 5.1 (the Atiyah algebroid connection) | Lie algebroids, Lie differentiation of smooth groupoids, BRST complexes |
| P2 | Thm "Lurie" (E₁-algebras = locally constant factorization algebras on ℝ) | ∞-operads, factorization algebras |
| P2 | Thm "Cubical Dold–Kan" | cubical sets with connections and their Dold–Kan correspondence (Brown–Higgins) |
| P2 | Main Theorem (iii) (the regulator after rationalization) | rational homotopy theory, the rational model 𝓜(Π Ê), the shape modality |
| P2 | the HPL on the cofree coalgebra Ŝ(A[1]) (§6.6) | completed symmetric coalgebras and coderivations (done in a restricted form, Step 6 of 3 December, cards 190, 191; the ℓ_k as coderivations of Sym remain) |
| P2 | the brackets ℓ_k for k ≥ 3 and the L∞-structure extending ℓ₁ (§6.6) | L∞-algebras and the homotopy transfer theorem |
| P2 | the quantum BV pushforward | the quantum BV formalism (BV Laplacian, effective action, Feynman expansion) |
| P2 | the equivalence of the master equation with Q_BV² = 0 | super vector spaces with graded odd-symplectic structure |
| P3 | the directed HoTT comparison (§6) | directed type theory, Rezk completeness |
| P3 | "the Cobordism Hypothesis does not determine Z_CTQFT" | the cobordism hypothesis (fully extended (∞,n)-TQFTs) |

Parts of restricted rows that remain out of reach (not counted separately):

| Paper | Part | Missing theory |
|---|---|---|
| P1 | J(X) := im(π₀𝓔_ω(X, left corner) → π₀Being_ω(X)) equals Hⁿ(X; ℝ)/Hⁿ(X; ℤ) for n ≥ 2 (n = 1 is card 118, Stage 16) | the Deligne objects B^n_∇U(1) (deferred) |
| P1 | π₀Becoming_ω(C_N) = H²(S¹; ℤ) and π₀Becoming_ω(S²) = ℤ (cards 102, 103 compute the cohomology) | Becoming as a subcategory of Stab(𝓔_ω) (stable ∞-categories) |
| P1 | J(X) for general X, and the comparison of real and integral cohomology of manifolds | singular or de Rham cohomology of manifolds in Mathlib |

## Stage 12: a synthetic cohesive layer. Survey approved

The plan is [`CohesivePlan.md`](CohesivePlan.md). Every item is now filled from Shulman 2018
(arXiv:1509.07584v3) and Myers 2021 (arXiv:2106.15390v2). The plan covers:
- the decisions: a Kock–Lawvere line R, ʃ := R-nullification, real cohesion for R;
- the axiom record, with SynthDiff∞Grpd as a common model of every field;
- the targets, with their source proofs;
- the comparison of P1's seven hexagon entries with Myers, where none differs;
- P1's two uses of de Rham's theorem (§3.1.2, §3.2.1). The survey listed them as findings F1, F2.
  The Stage 13 review ruled that they are not paper findings, since P1 states them in the model.
  They enter as a cited hypothesis, because synthetically they rest on Myers' open
  Conjecture 3.3.8 (CohesivePlan §5).

Targets (a) and (b) follow as Stage 13.

## Stage 13: targets (a) and (b) of the cohesive plan. Done (cards 104–108; re-bases of 80–82, 85, 86, 91, 99, 103)

| Target | Result |
|---|---|
| bridge | done (card 106): [Sh] Thm 9.2 for any free ℤ-action on a set (`CoeqSet.agda`), Cor 9.4 (R/ℤ is a set, from char 0), and R/ℤ ≃ U(1), the quotient group of card 107 (`CircleU1.agda`) |
| (a1) ʃU(1) ≃ S¹ | done (Agda card 106), from the axioms ([Sh] Thm 9.17), for the quotient group U(1) through the bridge |
| (a2) ʃBU(1) ≃∙ K(ℤ,2) | done (Agda card 108), for the same U(1), synthetically: descent of the fibres of BR → BU(1) and EM recognition (card 96); cards 104, 105, 107 hold the axioms and lemmas. Restricted: unstable (not spectra), BU(1) not BU(1)_conn (target (c)), from the stated axioms |
| cited hypothesis | de Rham's theorem for closed manifolds, `Cohesion/Cited.agda` (Phase E), with [My] Conj 3.3.8 as the reason; P1 §3.1.2 and §3.2.1 depend on it |
| (b) re-basing cards 80–82, 85, 86, 91, 99, 103 on ʃU(1) | done: card 80 through the cover R → U(1) itself (`ShapeCover.agda`), now as stated from the axioms; the others restated with ʃU(1) and ʃBU(1) (`Rebase.agda`), keeping their other restrictions |

## Stage 14: phase (c), Myers' modal fracture hexagon. Done (cards 109–114)

| Item | Result |
|---|---|
| c1 | Myers' Assumption 1, form classifiers, as a cited hypothesis (card 109); [My] Lemma 3.1.5 proved |
| c2 | [My] Thm 2.4.2 for crisp higher groups: diagonals, squares, top and bottom sequences at the inner positions, ʃg ≃ ♭BG∞ (card 110) |
| c3 | BU(1)_conn := fib(Bd : BU(1) → BΛ¹); BU(1)_conn → BU(1) is a ʃ-equivalence; ʃBU(1)_conn ≃∙ K(ℤ,2), removing card 108's second restriction (card 111). The comparison with [My] Def 3.2.1 (needs Thm 3.1.6, n = 2) is not formalized |
| c4 | no section of q (P1 §3.3.2): generally for crisp sections, and at U(1) for all (card 112); Stage 6's class-sequence exactness on pointed sets (card 113); J(X) as the image of the left corner (card 114). **Flagged:** J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ) is not given by the synthetic hexagon |
| assessment | deriving Assumption 1 from the KL line and real cohesion needs tiny infinitesimals (not addable in Agda 2.8 under `--safe`) and a principle of constancy; CohesivePlan §7 |

**Open research item: deriving Myers' Assumption 1 (deferred by the author, Stage 14 review).**
The form classifiers stay a cited hypothesis (card 109). The assessment (CohesivePlan §7):
- [My] Rem 3.1.2 constructs them "from the axioms of synthetic diffential geometry with tiny
  infinitesimals and a principle of constancy", as forthcoming work.
- **Tininess of 𝔻** (the amazing right adjoint √) is missing. It cannot be a module parameter,
  since its rules are judgemental. Agda's `--cohesion` has no ♯ to internalize it, and
  `--flat-split` is not `--safe`.
- **The principle of constancy** is missing. It could be added as a crisp axiom (model: the
  Cahiers topos).
- With our U(1) = R/ℤ, d : U(1) → Λ¹ needs no exponential.
- **Partial route** (about 3–4 days): constancy as an axiom, and Λ¹_cl := R/♭R. This gives the
  degree-1 closed-form sequence without the hypothesis. It does not free card 111, which needs
  Λ¹ itself.
- **Full derivation:** research-level, needing a type theory with a tiny interval or ♯ in a safe
  mode.

## Stage 15: phase (c), continued: the delooped hexagon. Done (cards 115–117)

| Item | Result |
|---|---|
| c5.1 | [My] Thm 2.4.2, last sentence, one step at a time: the hexagon of ΩBG is the loop space of the hexagon of BG, corner by corner and map by map; ʃ commutes with Ω on crisp connected types (`Deloop.agda`). Mapping a test type X in gives exact sequences of groups, abelian in degree ≥ 1 or when the target is a loop space (`FibreGroups.agda`, `ClassGroups.agda`). Card 115 |
| c5.2 | At U(1): the tower Y k = fib(K(U(1),k) → K(Λ¹,k)) with Y 1 ≃ BU(1)_conn and ΩY(k+2) ≃ Y(k+1); B(BU(1)_conn) := Ω²Y₄. Card 113's sequences are exact sequences of abelian groups, Be ≃ Being(X), and `U1-hexagon X : Stage6Hexagon` for every X. This is a cross-system correspondence with Lean cards 54–60, not a formal discharge. Card 116 |
| c5.3 | J(X) at n = 1: ΩBU(1)_conn ≃ ♭U(1) is proved. Three steps remain (G∞ ≃ BR_conn, ♭G∞ ≃ B♭R, ker j = im H¹(X; ℤ)); de Rham is not among them. Card 117 |

**Flags for the author.**
- "Abelian when G is 2-fold deloopable." With B²G, all six class sets are groups. Four corners
  (G, ʃG, G∞, ♭G∞) are then abelian; g and ʃg use B³G (card 115, item 4). At U(1) every
  delooping exists.
- "B²U(1)_conn using Λ²." That is [My]'s B²_∇U(1), and it is not a delooping of BU(1)_conn:
  ΩB²_∇U(1) = ♭BU(1) ([My] p. 33). The delooping used is fib(B²d), with Λ¹ only. The n = 2 object
  B²_∇U(1), as P1's Ê for n = 2, would be a separate instance (card 116, item 2).

## Stage 16: J(X) at n = 1, Stage 6's remaining hypotheses, and phase (d). Done (cards 118–126)

| Item | Result |
|---|---|
| decisions | Roadmap Deferred section; axiom ♭𝔻 ≃ 1 (card 104; P1 §2.2's sentences quoted, since the brief's wording "over ordinary Cartesian spaces it collapses to the point" is not in P1) |
| 1 | J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) at n = 1, for every X: G∞ ≃ BR_conn, ♭G∞ ≃ K(♭ℝ,1), ker j = im H¹(X; ℤ); compared with Lean card 102 at C_N (card 118) |
| 2 | R is not shown to be a ℚ-algebra by the other axioms, so "R is a ℚ-algebra" is added (card 104); J(X) is divisible (card 119); A_eq at U(1) (card 120). Both are cross-system correspondences with Lean cards 55 and 62 |
| 3 (phase (d)) | in the survey's order: slices as contexts (121), Λ and inputs (122), promotion and cells (123), intrinsic cell and E at U(1) (124), halting on ʃ and reg^inter (125), P3 Cor 4.8 and Constructive Sufficiency (126) |
| review 1 (audit) | every formal statement of cards 121–126 classed (a) content, (b) specification, (c) restatement. Content: card 124. Specified only: cards 121, 122, 123, 125, 126. P1 Def reg-inter, P3 Cor 4.8 and Constructive Sufficiency, and P1's base-change and promotion-datum sentences left the formalized count (PaperMap: P1 40, P3 19, total 107; five specified) |
| review 2 | E ≃ ℤ with id_{π₁G} ↦ 1 (card 124; `EMMaps.agda` classifies pointed self-maps of K(ℤ,2) by ℤ). A crisp pointed equivalence BU(1)_conn ≃ Ω³Y₄ carries the hexagon's left half, and card 118's J(X) is the image of card 116's homomorphism j_* in Be(X) (`HexagonLink.agda`) |
| review 3 | card 125: P1's exact sentence and a candidate rewording, awaiting the author |

**Flag for the author (possible paper change).** P1 Def reg-inter: "It is an assignment between
levels rather than a morphism in a single topos". Formally, reg^inter is a morphism over the
product context into pointed types (card 125). Nothing else is changed.

**Not formalized in Stage 16.**
- ~~That J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) is a homomorphism for Be(X)'s structure~~: done in Stage 17
  (card 130), by an H-map lemma rather than a map of deloopings.
- The H²(ΠBG; π₁G) form of E, and E's group structure (card 124).
- n ≥ 2 for J (Deligne objects, deferred).

## Survey after Stage 16: phases E and F, and the fidelity audit (no code). In review

| Item | Result |
|---|---|
| fidelity audit | every card 0–126 classed (a) content, (b) specification, (c) restatement ([`Audit.md`](Audit.md)); PaperMap has a Class column. Only (a) is counted: P1 31, P2 40, P3 14, total 85; 27 specified |
| remaining work | 25 of the 69 theorem-like environments of P1–P3 have no content card, or content for part only (Audit.md, "The remaining work") |
| phase E | cite nothing new: Lurie, cubical Dold–Kan and homotopy transfer would give restatements only. Content forms proposed: master equation ⇔ Q² = 0, 1-categorical Lurie, ℓ₃ at C_N ([`SurveyEF.md`](SurveyEF.md) §1) |
| phase F | a generated static page from the cards, with `agda --html` links and name checks for Lean and Agda (SurveyEF.md §2) |

## Stage 17: the remaining work. Done (cards 127–133), in review

| Item | Result |
|---|---|
| (a) | P3 Cor "The computed return path": row and card 127 (σ⁻¹ has class Φ(−n); Φ(n)·Φ(−n) = 1 by η̄ · σ⁻¹ = refl) |
| (b) | P1 Lem coefficient-truncated at n = 1 (card 128): ♭BU(1)_conn ≃ K(♭U(1),1), π_{≥2} = 0, π₂(reg^intra) = 0. P3 Cor Φ vs regulator (card 129): Φ does not factor through reg^intra |
| (c) | J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) as groups with Be(X)'s structure (card 130), via `EMMaps.H-map` |
| (d) | P3 Cor "Resolution of the Witness Claim" at U(1) (card 131); P3 Cor 4.8 and Constructive Sufficiency at U(1) (rows, cards 131, 127); P2 Cor "Causal time is the valuation" (card 132); P2 Cor "The interaction vertices" through ℓ₃ from the lattice gauge generator (card 133) |

**Not done, and why** (status of all 25 in docs/Audit.md):
- **Master equation ⇔ Q_BV² = 0:** needs Grassmann ghosts. In the even model, card 42's
  `master_equation` holds for every S (audit correction).
- **1-categorical Lurie:** its stated target, "B_ω ≅ k[G^δ]", is not in P2 (flagged for the
  author).
- **Specification only:** P1 Props mu-eta and stability-mechanism.
- **Nothing to prove:** the true-by-definition statements (P2 Prop curvature vanishing, P3 Prop
  5.3(iii), Cor 5.5(ii), eq. (automaton)).
- **Out of reach, unchanged:** P1 Thm 5.1 and its corollaries, the compactness lemma, and the
  homotopy-level CFA props.

## Stage 18: the blueprint site, and the Lurie decision. Done (PR #27)

| Item | Result |
|---|---|
| sign-offs | cards 127–133 ticked on the author's behalf |
| deferred | Grassmann-odd ghosts and P2's master equation ⇔ Q_BV² = 0 (below) |
| Lurie | the 1-categorical form for the discrete CFA is a restatement of cards 65–68 (`E1_discrete` is `rfl`); skipped. P2 Prop prop:directed-LE stays (c) |
| phase F | `scripts/blueprint.py` writes `site/index.html` (a row per P1–P3 statement, with class, category, cards and linked formal names); `--check` resolves every Lean and Agda name and is part of `scripts/check.sh` |
| PaperMap | an out-of-reach table naming the missing theory for each statement with no formal form |

## Stage 19: the last P1–P3 stage. Done (cards 134–136; PR #28)

| Item | Result |
|---|---|
| 1 (1 day) | P1 Prop "Stability is a property of the seeding mechanism" at U(1), card 134 (`Cohesion/Stability.agda`). For passes indexed by any D, the intrinsic cell's classes form D → ℤ and the shape cell's class is constant 1 (`shape-class-constant`); the relational half varies (`datum-trivial-at`, `datum-empty-at`) |
| 2 (half a day) | P1 Lem compactness (iii), card 135 (`Cohesion/VectorFactor.agda`): ʃRᵐ ≃ 1, the projection's cell is invertible, no class (`no-class`), no charge (`no-charge`). (i) and (ii) stay out of reach |
| 3 (2 days, Lean) | P2's gauge generator as the Bernoulli series in ad_A, card 136 (`HDA/BernoulliVertex.lean`): `gauge_generator_bernoulli` at every nilpotency order; `genB_eq_gen`, `dexpB_eq_dexp` agree with card 133 through ℓ₃. **Blocked:** the L∞ relations on C_N, which are trivial with even ghosts and need the deferred Grassmann-odd ghosts |
| release | [`release-notes-v1.2.md`](release-notes-v1.2.md), Stages 12–19, for the author to publish |

With Stage 19, P1–P3 is closed: every statement is counted content, specified, or out of reach
with its missing theory named (PaperMap).

## Stage 20: survey of Grassmann-odd ghosts and of upstreaming (no code). Done (PR #29)

[`SurveyStage20.md`](SurveyStage20.md).

| Part | Result |
|---|---|
| A, Deferred item 11 | What Mathlib has (exterior algebra, ℤ/2 grading, interior products, graded tensor products, power-series derivatives and substitution) and lacks (super function algebras, superderivations, the antibracket, L∞ algebras, a multivariate chain rule). Milestones M1–M6, about 6–7.5 weeks, ending with P2's master equation ⇔ Q_BV² = 0 and the L∞ relations on C_N as content; M3 (replacing card 42) is a stop point. Flag: P2's reduced ghosts Ω⁰_red ⊗ 𝔤 are not closed under the bracket for non-abelian 𝔤 |
| B, Deferred item 7 | Targets, style and review requirements for EM recognition, the H-map lemma, Myers Thm 2.4.2, Shulman Thm 9.2/9.17 and the HPL, with each library's current AI policy quoted and linked. Nothing submitted |

## Stage 21: Grassmann-odd ghosts, M1–M6. Done (cards 137–141; PR #30)

Decisions (Stage 20 review): ghosts based at v₀ (P2's forward-propagator convention); go through M5;
upstreaming on hold.

| Milestone | Result |
|---|---|
| M1 | super functions `Λ ⊗ P` (`Super/Grassmann.lean`, `Super/Functions.lean`), card 137 |
| M2 | the antibracket and `Q_S² = ½ Q_{(S,S)}` (`Super/Antibracket.lean`), card 138 |
| M3 | P2 Prop "Q_BV is Hamiltonian" with odd ghosts; `{S,S} = 0 ⇔ Q_BV² = 0` (`BV/AbelianMaster.lean`), card 139, replacing card 42's restatement |
| M4 | the derivative of exp at all orders (`HDA/DexpDerivation.lean`); the lattice gauge algebra closes for gl_n with based ghosts (`BV/LatticeClosure.lean`, `BV/LatticeMaster.lean`), card 140 |
| M5 | the lattice master action: master equation and `Q_S² = 0` order by order in ϰ (`BV/MasterLinear.lean`, `BV/LatticeLinfty.lean`); the homotopy Jacobi identity on P2's inputs (`HDA/HomotopyJacobi.lean`), card 141 |
| M6 | cards, PaperMap (P2: 44 counted, 5 out of reach), Audit, blueprint |

**Paper finding (card 141), resolved in the 2 December text, which uses ghosts based at v₀,
c(v₀) = 0:** P2 §sec:sdr-lift, in the earlier text, "whose restriction to the field
sector Ω⁰_red ⊗ 𝔤 ⊕ Ω¹ ⊗ 𝔤 …": for non-abelian 𝔤 the reduced ghosts are not closed under the
bracket.

**Not done:** the converse "Q_S² = 0 ⇒ (S,S) = 0" for a general even S (it is proved for the
quadratic and the antifield-linear actions used here); the BV Laplacian (optional M7, not needed);
the unshuffle form of the L∞ relations at every arity (P2's D² = 0 form is proved).

## Stage 22: survey of P3 §6 in Rzk (Deferred item 5, no code). Done (PR #31)

[`SurveyStage22.md`](SurveyStage22.md).
- The 30 statements of P3 §6 are classified: 11 derived, 4 definitions, 8 known, 15
  metatheoretic. All derived claims except Rem 6.3 (completeness of the causal syntax) are
  already formalized.
- Rzk 0.11.4 needs GHC ≥ 9.8; `downloads.haskell.org` is blocked. Rzk 0.9.2 builds but does not
  check sHoTT.
- Plan R0–R3: about 1 week.
- Flagged: Rem 6.1, "The inverse 2-cell is not given for free, which would require dHoTT or a
  change of axioms."

## Stage 23: P3 Rem 6.3 in Cubical Agda. Done (card 142; PR #32)

Decisions (Stage 22 review): no Rzk for now; item (5) stays deferred as "Rzk, once ≥ 0.10 can be
built", with no network changes.
- **Rem 6.3 in Cubical Agda** (card 142, `CausalCompleteness.agda`). The one-object category of a
  monoid is univalent iff the unit is its only invertible element. So B(ℕ,+,0) is univalent and
  B(ℤ/2) is not. The arithmetic link is Lean card 2.
- **Paper finding** (card 127): Rem 6.1, "The inverse 2-cell is not given for
  free, which would require dHoTT or a change of axioms". A candidate rewording is recorded on the
  card. No class changes. *Resolved:* the text of 2 December adopts the rewording.

## Stage 24: survey of Deferred items (1)+(4) and (8) (no code). Done (PR #33)

[`SurveyStage24.md`](SurveyStage24.md). Rows moved per candidate:
- (1a) partial Assumption 1: 0 rows (3–4 days);
- (4a) §3.1.2 at the U(1) level, H²(S¹; ♭ℝ) = 0: 1 row (2 days);
- (8a) P1 Cors BRST, ghost and Russian on a local patch: 3 rows (2–3 weeks);
- (8b) Thm 5.1 restricted to its patching computation: 1 row (1–1.5 weeks);
- (1b), (4b) (Myers' open Conjecture 3.3.8) and Thm 5.1 as stated: research or out of reach.

Recommended order: (4a), (8a), (8b).

## Stage 25: P1 §3.1.2 at U(1), and P1 §5 on a local patch. Done

Decisions (Stage 24 review): the order (4a), (8a), (8b); (1a) stays deferred, last. (8a) is content only
if the BRST laws are derived from the Chevalley–Eilenberg differential of the local Atiyah algebroid,
with Stage 21's odd ghosts. (8b) is a cited-dependent row (Atiyah 1957), not counted.
- **(4a) Done** (card 143, `CircleClasses.agda`, `DeRhamU1.agda`). At a circle test object, the
  classes into Π♭_dR Ê_ω for Ê_ω = BU(1)_conn are trivial, with no de Rham hypothesis. The general
  lemma: a discrete, connected Z with connected loop space has trivial classes at every X with
  ʃX ≃ S¹. The §3.1.2 row is split: its U(1) clause is counted (restricted), and its closed-manifold
  clause stays cited.
- **(8a) Done** (cards 144–146, `Atiyah/Local.lean`, `Atiyah/BRST.lean`). The local Atiyah algebroid
  is a Lie algebroid with abelian isotropy acting on connections by δ_f b = −df. The CE differential
  of the isotropy (polynomial gauge modes) acting on the connection data, with Stage 21's odd ghosts:
  d̂ = d + s, d̂² = s² = 0; ϖ the Maurer–Cartan form, ghost number; s b = dϖ and s ϖ = 0 computed
  from d̂, hence (d + s)(b − ϖ) = db, horizontal. Class (a): the laws are theorems, not inputs.
  Observation (not a finding): in the CE complex of one fixed bundle with one fixed connection both
  sides of s b = dϖ vanish; the cards take P1 §5.2's reading (the action on the connection data).
- **(8b) Done** (card 147, `Atiyah/Patching.lean`). Compatibility of local representatives v + f_i ∂_θ
  with the gluing ⇔ f_i − f_j = i_v d ln g_ij; the compatible families are exactly L_{g_ij}, closed
  under the Atiyah bracket. Cited-dependent (Atiyah 1957, recorded in `Cited.agda`), not counted.
- Counts: P1 38 counted, 13 specified, 1 out of reach (Lem compactness (i)–(ii)); totals 102 counted,
  24 specified, 8 out of reach. No P1 §5 sentence was found false as written.

## Stage 26: survey (no library code). Done (PR #35)

[`SurveyStage26.md`](SurveyStage26.md). After the author's two corrections, the target is every
statement of P1–P3 formally stated, and every author's statement proved as written. Theorems of
others enter as cited hypotheses, stated in the definitions they use.
- Reclassification: P2 Thm Lurie and Thm Cubical Dold–Kan become cited theorems; P3 Prop 5.3(iii)'s
  Cobordism-Hypothesis sentence is proved as stated (card 148).
- The exact remaining list (§2), the HCT inventory (§3), the cited theorems (§4), the stable and
  non-abelian layers (§5), and a build order (§6): L-T (tower), L-S (spectra), L-G (general G),
  L-L (Lie algebroids), Lean algebra, cubical sets with connections, rational, E₁/lcFA models;
  then the external (∞,1)-layer.
- Decisions: see `SurveyStage26.md` §7. P4–P5 (Deferred item 6) are dropped.

## Build order (SurveyStage26 §6; Stage 26 review)

Order: 0 audit; 1 cleanup; 2 the tower (L-T); 3 spectra (L-S); 4 general G (L-G); 5 Lie algebroids
(L-L); 6 Lean algebra; 7 cubical sets with connections; 8 rational; 9 E₁/lcFA models; 10 the
external (∞,1)-layer, after the author has coordinated with InfinityCosmos. One stage per step.

- **Step 0. Done** (remark audit, `RemarkAudit.md`). 61 remarks classified: 43 with an author's
  claim (30 covered, 13 pending), 18 only D/C/I/M. 8 definitions without a row added as pending
  (Def FA found in addition). P1 §3.2.1 interpretive and P3 §6 metatheoretic (not targets); the
  Principle of Boundary Realization is a framework axiom (specified).
- **Step 1. Done** (cleanup, no new layer).
  - Counted: P3 Rem compactification-halting (card 150); P1 Rem flat-vs-charge (card 151);
    P2 Rems on ∂_□ of a square and C²(HDA) (card 152); P1 Rem no-strict-adjunction (card 153);
    ghost number for P2 Prop "Q_BV is Hamiltonian" (card 139); P1 §3.1.2's U(1) clause completed
    with the surjectivity of q and Π♭_dR Ê_ω ≃∙ K(♭ℝ,2) (card 143).
  - Specified (definitions): P3 Def inhabited (card 149); P2 Def complex-B (card 154).
  - Moved: the Stage 6 port to Agda (C) and §3.1.2's closed-manifold clause to Step 3 (both need
    the stable hexagon's instance, so porting now would be done twice); the SDR in Mathlib's
    `HomologicalComplex` to Step 6 (Lean algebra); P3 Cor 5.5(iv) as orientation reversal of
    geometric bordisms to Step 10 (it needs a geometric bordism model; its combinatorial content is
    card 8 and, by P3's own proof, it reduces to (iii), card 3).
- **Step 2. Done** (the tower internally, L-T; Agda, generic).
  - Proved: P1 §2.3.1 "It is an equivalence precisely when c_ω is" for every map of classifiers
    (card 156; the row stays restricted at "precisely when π₁(G)=0", which is Step 4).
  - Specified (definitions): P1 Def mech-obs-gen (card 155); P3 Def forward-arrow (card 159).
  - Restated internally: P1 Prop mu-eta (card 157, with a non-invertible relational cell as
    non-vacuity); the Lean rows of cards 10–14 (card 158): slices as families, pullback coherence
    on the nose, the obstruction of Rem 2.1.1 computed as the failure of a cell.
  - Left for Step 4 (general G): "precisely when π₁(G)=0" and E ≅ Hom(π₁G, π₁G); Prop
    stability-mechanism beyond U(1). Internally π₁ of a smooth group is the shape's (ʃG), not the
    truncation of G, so this needs the cited shape hypothesis.
- **Step 3. Done** (spectra, L-S).
  - Proved: P1 eq. (u1-shape) as stated, ΠÊ_ω ≃ Σ²Hℤ as spectra (card 163; each level deloops the
    previous one by card 96's construction).
  - Specified: P1 Def being-becoming (card 162); its abelian groups proved generically (card 160).
  - New layer: Ω-spectra, shifts, Hℤ (card 160); ♭ and ʃ levelwise (card 161); the hexagon at
    every level of Ê_U(1) (card 163).
  - Moved item done: P1 §3.1.2's closed-manifold clause, conditional on `DeRham` and [My] §3.3's
    identification (card 164, cited-dependent).
  - Moved on:
    - the Stage 6 port to Agda, and Rem no-curvature-detection → Step 4. The class-level hexagon
      is then ported once and instantiated for general G. Synthesis maps exist only pointwise
      without choice, so the port states them as data.
    - Rem left-corner-real → Step 5 (higher Deligne objects from Λⁿ).
    - Spectrification (fiber = cofiber) stays optional (survey §5.A, S5).
- **Step 4. Done** (general G, L-G).
  - Proved:
    - P1 §2.3.1 "precisely when π₁(G)=0" for every crisp G (π₁ = π₁(ʃG); cards 165, 166);
    - Rem classifying-objects-status;
    - Rem shape-corner-identification, with BG for BG_conn.
    - Instances: U(1) is not silent; the additive line is silent.
  - Cited (decision 2): "the shape of a closed manifold is its homotopy type", with the spheres as
    instance (card 167). A G with the 3-sphere as manifold enters silently. The card records that
    the hypothesis implies S³ deloops, which is open in plain HoTT.
  - The Stage 6 port (card 168): unit, residual and split idempotent in Agda over the hexagon
    record; Rem no-curvature-detection specified (c).
  - Left (no step change; they need the crisp quaternion group and the general E):
    - SU(2) and SO(3) as crisp groups;
    - P3 Thm 3.5, 4.1, 4.6 and Cor 4.8 at a second level;
    - E ≅ Hom(π₁G, π₁G);
    - Prop stability-mechanism beyond U(1).

    They stay restricted rows at U(1). They are listed again with Step 10's remaining items.
  - **Step 10a (a). Done.** SU(2) (unit quaternions) and SO(3) = SU(2)/±1 as crisp groups
    (cards 175, 176). From the cited shape hypothesis (with the instance SO(3) ≅ ℝP³): SU(2)
    silent, SO(3) not; at SU(2) the halting form τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4) and P3 Thm 4.6's Φ
    (k = 3). Without hypothesis: H²(ΠBG; π₂ΠBG) ≅ Hom(π₂ΠBG, π₂ΠBG) with the obstruction class
    ↦ id, π₂ΠBG ≅ π₁ΠG, for every crisp G with connected shape (card 177). P3 Thm 3.5 and 4.1 are
    U(1)-specific in the paper; Thm 4.6 is their second-level form. Left: E = π₀ hofib ≅ H² beyond
    U(1); π₁(SO(3)) ≅ ℤ/2; Prop stability-mechanism beyond U(1).
- **Step 5. Done** (Lie algebroids, L-L; Lean).
  - Proved: P1 Thm 5.1 on the chart model (card 169).
    - Atiyah's local description is a theorem: an infinitesimal automorphism (a U(1)-invariant
      vector field, i.e. a derivation commuting with ∂_θ) is exactly v + f ∂_θ, uniquely.
    - Families respecting the gluing are exactly L_{g_ij}.
    - The row moves from cited-dependent to counted (restricted: polynomial charts, U(1)).
  - Not reached:
    - Lie differentiation of the automorphism groupoid through 𝔻 in the synthetic layer (survey's
      L-L route);
    - global forms of the corollaries BRST, ghost and Russian (gluing the local complexes);
    - Rem left-corner-real (higher Deligne objects from Λⁿ).

    They are listed with Step 10's remaining items.
- **Step 6. Partly done** (Lean algebra).
  - Done: P2 Def SDR on Mathlib's `HomologicalComplex`, with a Mathlib `Homotopy`, and
    SDR ⇒ homotopy equivalence (card 170; moved from Step 1).
  - Not reached in Step 6 (survey estimate 8–10 weeks):
    - all-orders ℓ_k on the HDA;
    - BCH in a Banach algebra;
    - Ŝ(A[1]) and its coderivations (the sdr-lift row);
    - the BV Laplacian and Berezin integration (the quantum BV pushforward, Cattaneo cited);
    - pass-filtration terms k ≥ 3;
    - transfer of the SDR instances to the Mathlib form.
  - **Step 10a (b)** (the remainder):
    - Done: the pass-filtration terms k ≥ 3, i.e. P2's δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) for
      multilinear brackets of every arity, with Thm pass-filtration and its second sentence for it
      (card 178); the symmetrization step of the lift to Ŝ(A[1]) in general (card 179); the BV
      Laplacian on the odd model, Δ² = 0, the BV relation, Berezin integration and ∫ΔF = 0
      (card 180, supporting).
    - Not targets: the full BCH series (P2 uses BCH only in Prop prop:bch, through O(A³), card 94)
      and all-orders ℓ_k on the HDA beyond the lattice master action (cards 136, 140, 141). Neither
      is a separate P2 statement.
    - Not reached: the S_m action with Koszul signs on the tensor powers, Ŝ = Π_m Sym^m and
      coderivations (so the HPL on Ŝ(A[1]) stays out of reach); the BV pushforward along a
      gauge-fixing Lagrangian (cited); transfer of the SDR instances to the Mathlib form.
- **Step 7. Done (statements)** (cubical sets with connections, L-C).
  - Stated:
    - cubical sets with connections, as presheaves on the box category with connections (the
      subcategory of {0,1}^m → {0,1}^n generated by cofaces, codegeneracies and coconnections);
    - P2's cubical completion HDA^Γ, as the left adjoint of the forgetful functor, with the
      adjunction constructed;
    - P2 Thm Cubical Dold–Kan (cited, Brown–Higgins 2003). Card 171.
  - Not reached:
    - cards 69–71's `Precubical` as a presheaf;
    - the normalized complex;
    - the Dold–Kan proof (optional);
    - the presentation of the site by the identities (Grandis–Mauri Thm 5.2 (c)). Since the
      review of Steps 1–9 the concrete site is checked against Grandis–Mauri (attached by the
      author): it is their Thm 5.2 (a) (card 171).
- **Step 8. Done** (rational).
  - Stated: P2 Main Theorem (iii) at U(1) (card 172). Proved in Step 8: the homotopy-group part.
  - Proved after the review of Steps 1–9 (decision 1): the null-homotopy, from the injectivity of
    ℚ among crisp discrete abelian groups (`QInjective`), with the null criterion of card 174.
  - Decisions of 3 December: `QInjective` is removed and no choice is used. The null-homotopy is
    proved for the restriction to every finitely generated group, by explicit division in ℚ
    (`FGExtension.agda`, card 172); the torus ℤ² is the case with content. The case of all of
    ♭U(1) (Baer) is not a target. Likewise P1 Thm 3.3(i) is proved for finitely generated
    π₀Becoming(X) by explicit division in J(X), with the non-additive Synthesis map explicit
    (card 183).
- **Step 9. Partly done** (E₁/lcFA models).
  - Specified: P2 Def preFA and Def lcFA, on the causal interval site, in k-modules (card 173).
    The discrete model k[G] is a locally constant prefactorization algebra.
  - Not reached in Step 9: Def FA (Čech complexes of chain complexes), Rem concat-is-product, and
    Lurie's theorem at the homotopy-category level.
  - **Step 10a (c)** (the remainder):
    - Specified: P2 Def FA on the causal interval site in k-modules, with the Čech complex as
      Mathlib's alternating face map complex and the axiom as `QuasiIso` (card 181). It holds for
      covers containing V (an extra degeneracy), so for every finite causal cover.
    - Proved: every locally constant prefactorization algebra is a factorization algebra, for every
      causal cover (card 182). The Weiss condition replaces the nerve theorem. So the discrete
      model F(I) = k[G] is one, and Prop CFA-ltg holds in degree 0. P2 Rem concat-is-product is
      pending again until Step 10 (decision of 3 December).
    - Not reached (the (∞,1)-layer, Step 10): P2's F(I) = C_•(ΩΓ(♭Ê|_I); k) and Lurie's theorem.

- **Step 1 of 3 December. Done** (quote sync to the text of 2 December).
  - Quotes synced in PaperMap (P1 Def reg-inter, §2.4.4, Thm 3.3(i), 3.5(2), C_N with N ≥ 2;
    P2 based ghosts, antifield formula, causality, Bernoulli, K̂², Prop 6.31(v); P3 Lem 3.1,
    Thm 3.5 Steps 2 and 2′, Cor 3.6, Thm 4.6 (k = 0), Cor 4.8, Thm 4.9, Cor 5.6, Rem 6.1).
  - New: P2 Prop 6.31(v), Maurer–Cartan clause, both directions (card 184); the perturbed
    retract without K̂² = 0, a counterexample to P2's K̂² sentence for p_δ i_δ = id (card 185);
    P3 Φ(n) = f₁ⁿ, Thm 4.6 at k = 0, "k ≥ 1 forces abelian" (card 186); P1 Thm 3.5(2) as a
    bijection of sets (card 57); the transpose of the forward propagator (card 41); card 125's
    extraction with π₀ ≅ Hom(E, E). P1 Lem dcart is cited (Layer 2, card 187).
  - Paper findings: P2's K̂² sentence (card 185); P1 §2.4.4's "intrinsic class" display and P3
    Lem 3.1 use π₀hofib where the new text's E is meant (they agree for cyclic E); P1 Thm 3.3(i)
    still reads "free". P3 Rem 6.1's finding (card 127) is resolved.

- **Step 2 of 3 December. Done** (E beyond U(1); π₁(SO(3)) ≅ ℤ/2).
  - Card 188 (`ExtractEGeneral.agda`, generic in Null S): for q : BG̃ → BG with ʃBG̃
    2-connected and ʃBG 1-connected, the fiber of Πq is connected with π₁ ≅ π₂ΠBG (the new E,
    k = 1); at a discrete K(A,2), π₀hofib ≅ H²(ΠBG; A) ≅ Hom(π₂ΠBG, A), class ↦ id. U(1)
    instance with no hypothesis.
  - Card 189: π₁(ℝP³) ≅ ℤ/2 (plain HoTT, monodromy of the double cover S³ → ℝP³); with the
    cited shape, π₁(ʃSO(3)) ≅ ℤ/2 and E ≅ ℤ/2 at SO(3).
  - Left: the π₀hofib form at SO(3) (K(ℤ/2,2) discrete); k ≥ 2 comparisons.

- **Step 6 of 3 December. Done** (Koszul-signed S_m action, Ŝ(A[1]), coderivations).
  - Card 190 (`TensorPow`, `Koszul`, `SymHat`): the S_m action with Koszul signs on A^{⊗m} as a
    group homomorphism; ∂_m, i^{⊗m}, p^{⊗m} equivariant; the SDR on A^{⊗m}, Sym^m and Π_m Sym^m;
    the filtered HPL on Ŝ(A[1]) for an abstract δ.
  - Card 191 (`CoalgHomotopy`): ∂_m a coderivation and K_m a coalgebra homotopy of the tensor
    coalgebra; K∂K = K − K²∂ and the coalgebra-homotopy defect of K∂K; P2's K̂ on Sym² is not a
    one-sided coalgebra homotopy (ℚ example).
  - Left: the ℓ_k as coderivations of Sym, D² = 0 ⇔ L∞; the symmetrized coalgebra-homotopy
    condition.

- **Step 7 of 3 December. Done** (cubical identities against a printed source).
  - Card 192 (`CubicalIdentities.lean`): every relation of Grandis–Mauri (5), (16) for the
    concrete maps; P2's precubical identity; every presheaf on `BoxP` is a `Precubical`.
  - Finding about the source: Grandis–Mauri (16), case j = i − 1, α ≠ β, is misprinted
    (δ^α_i ε_i should be δ^α_{i−1} ε_{i−1}).
  - Left: `Precubical` → presheaf (needs the canonical factorization, their Lemma 4.1); their
    Thm 5.2 (c).

- **Item 1 after Step 7 of 3 December. Done** (the axiom ledger, generated by the build).
  - `scripts/ledger.py` and `scripts/Ledger.lean` (generated); `docs/Ledger.md`,
    `site/ledger.html`; README summary and "The Agda–Lean seam"; a ledger line in every card;
    `scripts/check.sh` runs `ledger.py --check`.
  - Groups of the 113 counted rows: (a) 80, (b) 11, (c) 13, (d) 9 (then; for the current groups
    see the status paragraph at the top).

- **Item 2 after Step 7 of 3 December. Done** (the P3 page, `site/p3.html`).
  - Every numbered P3 statement (41; this line first said 42, a miscount) with its rows, status, ledger group, cards, a plain line and
    the text of 2 December; `blueprint.py --check` fails if a statement or a P3 row is unassigned.
  - Open: Defs 2.1 and 2.3 have no PaperMap row (not classified). Done in item 4 after the
    review of #55–#58 (cards 194, 195, specified).

- **Item 3 after Step 7 of 3 December. Done** (Step 6's open question).
  - Card 193 (`SymCoproduct`): block permutations and deconcatenation; the coproduct on Sym
    (deconcatenation of symmetric tensors lands in Sym^p ⊗ Sym^q); P2's K̂ fails the symmetrized
    coalgebra-homotopy condition on Sym³ (ℚ example, 1/3 against 1/2).
  - Computed, not formalized (`scripts/experiments/hpl_coalgebra.py`): i_δ and p_δ are
    coalgebra maps and ∂_B^δ a coderivation in the examples tried, through arity 4.
  - Answer to the question: P2's L∞-morphism claim needs more than the Cattaneo–Mnev citation,
    namely an argument that the HPL with this K̂ yields coalgebra maps, or a source that proves it.
  - Left: a proof of that (a candidate mechanism: K̂ = ∫₀¹ H_t dt, H_t the coderivation of K
    along Ŝ((1−t) + t·ip)). Done on paper in the next item.

- **Item 1 after the review of #55–#58. Done on paper; formalized since #64 in the item below** (P2's L∞-morphism
  claim): [`HPLCoalgebra.md`](HPLCoalgebra.md). K̂ = D_K/N; i_δ, p_δ coalgebra maps and ∂_B^δ a
  coderivation in all arities; Berglund (AGT 2014) Thm 1.5 covers P2's construction exactly; the
  replacement K̂ ↦ K̂∂K̂ is never necessary. Lean proof in the item below.
- **Item 2 after the review of #59–#63. Done, restricted** (card 198, `HPL/NumberOp.lean`,
  `HPL/CoalgTransfer.lean`): K̂ = D_K/N, K̂² = 0, K̂∂K̂ = K̂ on Sym^m for P2's K̂, every arity;
  Props A–C (i_δ, p_δ coalgebra maps, ∂_B^δ a coderivation) for an abstract coalgebra with a
  number operator, every arity, its hypotheses proved componentwise for P2's data. Left: the
  assembly into one coalgebra on Π_m Sym^m and δ from the ℓ_k.
- **Item 4 after the review of #55–#58. Done** (P3 Defs 2.1, 2.3): Agda cards 194
  (`IdentityType.agda`) and 195 (`ChargeOfLevel.agda`), both (b) definitions, specified. Every
  numbered P3 statement now has a PaperMap row or a remark-audit status.
- **Item 3 after the review of #55–#58. Done** (the nine (d) rows): four move to (c) (P2 Main
  Thm (iii) at U(1), P3 Cor phi-vs-reg, the intrinsic cell, Rem classifying-objects-status); five
  stay (d) with the hypothesis essential (`Audit.md`). Groups: (a) 80, (b) 11, (c) 17, (d) 5.
  Open: no section without exactness at ♭U(1); the U(1) clause and J(X) without ♭Λ¹ = ∗.
- **Item 3 after the review of #59–#63. Done** (the ♭Λ¹ = ∗ counterexample): Agda card 199
  (`FlatLambdaNecessary.agda`). Given d₀ ∘ ε = 0, the conclusions of `ΓÊ≃B♭U` (r126), of card
  118's step (B) (r120, r122) and the holonomy reading of `flat-output-classes` (r131) each imply
  ♭Λ¹ = ∗; the form data Λᵏ = ℝ, d₀ = d = 0 refute the first two. The four rows stay (d), now
  with the hypothesis proved essential. Open: the U(1) clause and J(X) by a route avoiding
  step (B).
- **Item 2 after the review of #55–#58. Done** (constructivity on the Agda side): Agda cards 196
  (`WindingConstructive.agda`, w(θ) by unique choice) and 197 (`HexagonSynthesis.agda`,
  `Z2Cyclic.agda`, and `fincyc-splits` with mere division in `FGExtension.agda`). Ledger column
  *constructive (Agda)*: six rows claim constructivity, all certified in Agda. Groups by letter:
  (a) 80, (b) 13, (c) 17, (d) 5 (the two rows are now a+b). Not done: the
  general (Baer) case of P1 Thm 3.3 (i), not a target (decisions of 3 December); w(θ) for
  real-valued lifts (the cubical library has no ℝ).
- **Item 5 after the review of #55–#58. Drafted** (not published):
  [`ReleaseNote.md`](ReleaseNote.md), one consolidated release note for the author's review:
  counts, the ledger summary, the P3 page, and the four findings sent back to the papers.

**Remaining after Steps 0–9 (for Step 10 and later).**
- External (∞,1)-layer (decision 3): ∞-operads, chains on loop spaces (the homotopy-level F(I)),
  Lurie's theorem, factorization homology. (Def FA and the local-to-global axiom in degree 0 are
  done, cards 181, 182, Step 10a (c).)
- Spectral theory: the operator form of P1's continuum limit (strong resolvent convergence,
  §4.3; the eigenvalue limit of §4.8 is card 20), the Hodge spectrum of S¹, Lem compactness (i),
  (ii).
- Lean algebra (from Step 6; Step 10a (b) did the pass-filtration terms k ≥ 3, the symmetrization
  step and the BV Laplacian with Berezin integration, cards 178–180; the full BCH series and
  all-orders ℓ_k on the HDA are not P2 statements):
  - the arity-k coderivations of the ℓ_k on Sym, and D² = 0 ⇔ the L∞ relations (Step 6 of
    3 December did the S_m action, Ŝ(A[1]) and the tensor coalgebra, cards 190, 191; item 3
    after Step 7 the coproduct on Sym and the symmetrized condition, which fails, card 193);
    the assembly of card 198's componentwise coalgebra data into one coalgebra on Π_m Sym^m
    (Props A–C are proved in Lean for that abstract structure, card 198); card 208 (item 3 after the paper pass of 9 December) built the coderivation of each
    ℓ_k on the tensor coalgebra (deconcatenation), δ on the ϰ-graded object, P2's coefficientwise
    finiteness, and Props A–C without nilpotence hypotheses on the ϰ-truncated object. What remains
    is in card 208, Differences 4: a completed tensor product, the assembly, `NumberOp` over a
    ℚ-algebra, and the Sym/unshuffle restriction;
  - the BV pushforward along a gauge-fixing Lagrangian (cited, Cattaneo 2026);
  - SDR instances in Mathlib form.
- General G (from Step 4; Step 10a (a) did SU(2), SO(3), P3 Thm 4.6 / Cor 4.8 at SU(2), and
  H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) for every G, cards 175–177):
  - the π₀hofib form at SO(3) (discreteness of K(ℤ/2,2)); the general comparison for k ≥ 2 and
    relative cohomology H^{k+1}(ΠD, ΠD'; E) (Step 2 of 3 December did k = 1, card 188);
  - Prop stability-mechanism beyond U(1).
- Lie algebroids (from Step 5): Lie differentiation through 𝔻; global BRST/ghost/Russian.
- Higher Deligne objects: Rem left-corner-real.
- Cubical (from Step 7): `Precubical` as a presheaf (the converse of `toPrecubical`, card 192); normalization; the identities' presentation
  (Grandis–Mauri Thm 5.2 (c); the concrete site is checked against their Thm 5.2 (a)).
- Spectrification (fiber = cofiber), optional.
- Decisions for the author:
  - P1 Def reg-inter (flagged since Stage 16, card 125): settled in the audit of 82a1779 as a
    difference of presentation (the formalization is internal, P1 describes the external
    picture), not a paper error;
  - the lattice master action finding (card 141): resolved in the 2 December text.
- Deferred in the audit of 82a1779: [η]_O (defined from g) linked to the tower cell (cards 124,
  159; done at U(1) in the round of 9 December, card 201); card 198's `CoalgNumber` on Sym with the unshuffle coproduct (attempted in the round of 9 December and stalled: card 198, Differences 5); card 197's `Hexagon` record
  connected to the shared hexagon of cards 116 and 168 (done in the round of 9 December, card 204,
  which also re-bases `Defect`, `ReturnPath` and `ChargeConcat` on ʃBU(1)_conn).

## Deferred work: order (Stage 20 brief)

The author's order for the Deferred list. The numbers are the author's; items 2, 3, 9 and 10 are
recorded by number only, as in the brief.

1. (11) Grassmann-odd ghosts (Stage 20 survey, Part A). **Done in Stage 21.**
2. (5) Rzk for P3 §6, once Rzk ≥ 0.10 can be built (Stage 22 survey; Rem 6.3 done in Cubical Agda, card 142).
3. (1) + (4): Assumption 1, the partial route, and the cited hypotheses. (4a) done in Stage 25;
   (1a) deferred, last (Stage 24 review); (1b) and (4b) are research items.
4. (8) P1 Thm 5.1. **Done in Stage 25** in restricted form ((8a) counted; (8b) cited-dependent);
   Thm 5.1 as stated (8c) stays out of reach.
5. (6) P4–P5. **Dropped** (Stage 26 review).
6. (2, 3, 9, 10), when nearby.

Upstreaming (7) is surveyed in Stage 20, Part B. Whether to submit is the author's decision.

## Deferred (author decisions)

These are not out of reach; the author has deferred them.

| Item | Decided | Note |
|---|---|---|
| Deriving Myers' Assumption 1 (form classifiers) from the KL line and real cohesion | Stage 14 review | stays the cited hypothesis of card 109; assessment in CohesivePlan §7 and the Stage 14 section above |
| [My]'s B²_∇U(1) (the Deligne complex U(1) → Λ¹ → Λ²) as a separate instance | Stage 15 review | not needed for P1's U(1) level: it is not a delooping of BU(1)_conn ([My] p. 33, "ΩB^k_∇U(1) = ♭B^{k−1}U(1)"), and the delooping used is fib(B²d) (card 116, item 2). It would be the hexagon for P1's Ê at n = 2 |
| ♯, and P1's slice stability condition ♯∅ ≃ ∅ (§2.3.1) | Stage 15 review | the layer has no ♯: Agda's `--cohesion` lacks it and `--flat-split` is not `--safe` (CohesivePlan §1.1, §7, §8) |
| ~~Grassmann-odd ghosts in Lean, and P2's master equation ⇔ Q_BV² = 0~~ (done in Stage 21, cards 137–141) | Stage 17 review | card 42's `master_equation` is vacuous in the even (real-vector) model and is classed (c); `hamiltonian_SBV` stays (a) |

**Recorded corrections (Stage 15 review, accepted).**
- "Abelian when G is 2-fold deloopable" holds in part. With B²G all six class sets are groups,
  and the corners G, ʃG, G∞ and ♭G∞ are abelian. For g and ʃg the argument uses B³G. At U(1)
  every delooping exists, so card 116 is unaffected (card 115, item 4).
- De Rham is not needed for J(X) = H¹(X; ♭ℝ)/H¹(X; ℤ). It is needed only for smooth
  representatives (card 117, correcting card 114, item 3).

## Out of reach

Mathlib lacks the theory for these, and so does the cubical library for those marked "(in Cubical
Agda)". They are listed here and not attempted. Where Stage 8 proves the homotopy content in
Cubical Agda, the row says so.

This is the table of Stage 11. Several items have moved since, and the current out-of-reach rows
are the two of the PaperMap (P1 Lem compactness-failure (i), (ii); P2's quantum BV pushforward).
P1 Lem dcart and its Assumption left the list at the re-sync of 9 December: the 9 December text
replaces them by cited facts (card 187). In particular: the shape modality and
cohesion are a synthetic layer (Stages 12–16, `--cohesion`); U(1) is the synthetic R/ℤ; the
Atiyah algebroid is proved on charts and P1 Thm 5.1 and the BRST corollaries are counted
restricted (Stage 25, Step 5); P3 Rem 6.3 is counted in its 1-categorical form (card 142); P3
Cor 4.8 is counted restricted at U(1) (r112) and specified at every level (card 126); the
Beck–Chevalley cells are specified internally (cards 123, 124, 159), and [η]_O is linked to the
U(1) cell (card 201).

| Item | Paper | Missing |
|---|---|---|
| The shape modality Π and cohesion | P1 throughout, P3 | cohesive ∞-toposes |
| Eilenberg–MacLane spaces as homotopy types K(ℤ, n) | P1 §2.4.4, §4.1; P3 §4 | EM spaces as ∞-groupoids or homotopy types. In Cubical Agda the library has them; Stage 8 uses them (cards 81–87), and Stage 10 proves their recognition theorem (cards 95–96). |
| The suspension identification | P1 Lem two-Z | stable homotopy, suspension isomorphisms. Done in Cubical Agda (Stage 8, card 81), with the shape corner modelled by K(ℤ,2); the direct H²(S²) ≅ π₂ and its sign against the route through ℤ: card 206 (round of 9 December); since the re-sync of 9 December card 206's `two-Z-direct` (also on ʃBU(1)) is the lemma's formalization and card 81's route is auxiliary. |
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
| P3 Cor 4.8 (Structural Verification of the Tower) | P3 §4.3 | the tower of slice ∞-toposes, and a hexagon at each level. The halting condition with the shape as a parameter is done (Stage 10, card 97). Card 126 specifies the structural form (Stage 16 audit: specification and restatement only, not counted). |
| [η] as the Beck–Chevalley 2-cell of the tower | P3 Prop 2.5, Thm 3.5, Lem 3.1 | ∞-toposes, base change, Beck–Chevalley cells |
