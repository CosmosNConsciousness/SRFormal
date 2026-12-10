# SRFormal v1.1: P1–P3, with the Cubical Agda layer

> **Superseded draft, kept as a record.** The tag `v1.1` this note was written for was never
> created. The release now being prepared is v1.0, described in
> [`ReleaseNote.md`](ReleaseNote.md); do not paste this note into a release.

Draft release notes for v1.1, for the author to publish. Paste everything below the line into a
GitHub release with tag `v1.1` on `main` and the title "SRFormal v1.1: P1–P3, with the Cubical
Agda layer". The links point to the `v1.1` tag. v1.1 covers Stages 8–11, the work since v1.0.

---

## What is new since v1.0

**A homotopy layer in Cubical Agda** (`agda/`, Agda 2.8.0 with agda/cubical v0.9). Every Agda
result is checked with `--cubical --safe --guardedness`, which forbids postulates, unsafe pragmas
and holes. Run `agda/install.sh` to install Agda and `agda/build.sh` to check everything. U(1) is
modelled by its homotopy type S¹ ≃ K(ℤ,1), and the shape corner by K(ℤ,2), or K(E, k+1) in
general.

- **Stage 8, the homotopy content at U(1)** (cards 80–88):
  - ΩS¹ ≃ ℤ by encode–decode;
  - Lem two-Z: the suspension isomorphism H̃¹(S¹) ≅ H̃²(S²), sending charge n to n, and
    π₂(K(ℤ,2)) ≅ ℤ;
  - Lem large-gauge-charge in homotopy form;
  - P3 Lem 3.1, the iterated delooping E ≅ π_{k+1}(K(E,k+1));
  - P3 Prop 2.5, the second-order identity type Ω²K(ℤ,2) ≅ ℤ;
  - Thm 3.5, the class equation and bidirectional stability at U(1);
  - Thm 4.1, Charge-as-Witness at U(1);
  - Thm 4.6, its Eilenberg–MacLane part and its H-space form.
- **Stage 9, closing the remaining in-reach items** (cards 89–94):
  - Lem 3.1 at k = 0 for any group;
  - π₁(C_N) ≅ ℤ, through |C_N| ≃ S¹;
  - the charge group at k = 1;
  - E := π_k(G);
  - in Lean, the r-fold product of pass graphs and the BCH remainder in a Banach algebra.
- **Stage 10, Eilenberg–MacLane recognition** (cards 95–100). The library lacks this theorem, so
  it is proved here: a pointed (n−1)-connected n-truncated type with π_n ≅ G is K(G, n). It gives:
  - P1 eq. (halting), with the shape as a parameter: τ_{≤k+1} X ≃ K(E, k+1) for k-connected X
    with π_{k+1} X ≅ E;
  - the Postnikov map G → K(π_k G, k);
  - S¹ ≃ K(ℤ,1).

  Also in this stage, for a connected H-space G and every k, the charge [S^k, G] is a group
  isomorphic to π_k(G), and Φ_G is a group isomorphism.
- **Stage 11, three partial upgrades** (cards 101–103):
  - in Lean, End(x^{⊗n}) ≅ ℕ ≀ Sₙ in Bord^dir_1, with each endomorphism a tuple of powers of f
    followed by a permutation, through freeness;
  - in Lean, J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ) ≅ ℝ/ℤ ≅ U(1), with H¹(C_N; ℝ) ≅ ℋ¹ and
    H²(C_N; ℤ) = 0;
  - in Agda, H¹(S²; G) = 0 for every abelian G, so J(S²) = 0.

No paper statement was found false as written in Stages 8–11.

## The counts

| Paper | v1.0: formalized / as stated / restricted / out of reach | v1.1: formalized (Lean, Agda) / as stated / restricted / out of reach |
|---|---|---|
| P1 — Spectral Realization | 27 / 15 / 12 / 7 | 34 (29, 5) / 15 / 19 / 4 |
| P2 — Causal Factorization Algebras | 46 / 23 / 23 / 7 | 48 (47, 1) / 25 / 23 / 7 |
| P3 — Causal Topological Quantum Field Theory | 13 / 10 / 3 / 7 | 19 (13, 6) / 10 / 9 / 4 |
| **Total** | 86 / 48 / 38 / 21 | 101 (89, 12) / 50 / 51 / 15 |

- The Lean results are still free of `sorry`, and each depends only on `propext`,
  `Classical.choice` and `Quot.sound`. `scripts/Axioms.lean` checks all **556** of them (509 in
  v1.0).
- In Agda, 12 rows are checked with `--cubical --safe --guardedness`. "Restricted" means an extra
  hypothesis, a special case, or a homotopy-type model of a smooth object. Each card says which.
- See the [PaperMap](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.1/docs/PaperMap.md) for every row, and
  [the Agda layer](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.1/docs/PaperMap.md#p1-and-p3--the-homotopy-layer-in-cubical-agda-stage-8) for
  the Agda rows.

## What remains out of reach

These are the 15 statements counted as out of reach in [`PaperMap.md`](PaperMap.md) (P1 4, P2 7,
P3 4), each with the theory that is missing. The missing theory is in neither Mathlib nor
agda/cubical v0.9. Stage 11 removed three P1 items (J(C_N), π₀Becoming(C_N) = 0, the X = S² case:
cards 102, 103) and one P3 item (the wreath product: card 101).

| Paper | Statement | Missing theory |
|---|---|---|
| P1 | eq. u1-shape: Ω^∞Π Ê_ω ≃ K(ℤ,2), Π Ê_ω ≃ Σ²Hℤ | the shape modality (cohesive ∞-toposes) and spectra. U(1) ≃ K(ℤ,1) for the homotopy type S¹ is done (card 99); the halting form with the shape as a parameter is card 97 |
| P1 | Thm 5.1 (the Atiyah algebroid connection) | Lie algebroids, Lie differentiation of smooth groupoids, BRST complexes |
| P1 | the exactness of the class sequences from the fracture squares | the differential cohomology hexagon in a cohesive ∞-topos (stable ∞-categories, fracture squares); used as a hypothesis (`Hexagon`, Stage 6) |
| P1 | the non-existence of a section h as a morphism (§3.3.2) | mapping spaces in the hexagon, Γ♭_dR Ê ≃ 0 (cohesive ∞-toposes) |
| P2 | Thm "Lurie" (E₁-algebras = locally constant factorization algebras on ℝ) | ∞-operads, factorization algebras |
| P2 | Thm "Cubical Dold–Kan" | cubical sets with connections and their Dold–Kan correspondence (Brown–Higgins) |
| P2 | Main Theorem (iii) (the regulator after rationalization) | rational homotopy theory, the rational model 𝓜(Π Ê), the shape modality |
| P2 | the HPL on the cofree coalgebra Ŝ(A[1]) (§6.6) | completed symmetric coalgebras and coderivations |
| P2 | the brackets ℓ_k for k ≥ 3 and the L∞-structure extending ℓ₁ (§6.6) | L∞-algebras and the homotopy transfer theorem |
| P2 | the quantum BV pushforward | the quantum BV formalism (BV Laplacian, effective action, Feynman expansion) |
| P2 | the equivalence of the master equation with Q_BV² = 0 | super vector spaces with graded odd-symplectic structure |
| P3 | Cor "Constructive Sufficiency" | the ∞-topos reading of Bidirectional Stability (identity types of ∞-toposes); its U(1) homotopy content is card 85 |
| P3 | Cor "Structural Verification of the Tower" (Cor 4.8) | the tower of slice ∞-toposes; the halting condition at each level is card 97 with the shape as a parameter, and the per-level content is card 87 |
| P3 | the directed HoTT comparison (§6) | directed type theory, Rezk completeness |
| P3 | "the Cobordism Hypothesis does not determine Z_CTQFT" | the cobordism hypothesis (fully extended (∞,n)-TQFTs) |

Parts of restricted rows that remain out of reach (not counted separately):

| Paper | Part | Missing theory |
|---|---|---|
| P1 | J(X) := im(π₀𝓔_ω(X, left corner) → π₀Being_ω(X)) equals Hⁿ(X; ℝ)/Hⁿ(X; ℤ) (cards 102, 103 compute the right-hand side at C_N and S²) | the differential-cohomology hexagon in a cohesive ∞-topos |
| P1 | π₀Becoming_ω(C_N) = H²(S¹; ℤ) and π₀Becoming_ω(S²) = ℤ (cards 102, 103 compute the cohomology) | Becoming as a subcategory of Stab(𝓔_ω) (stable ∞-categories) |
| P1 | J(X) for general X, and the comparison of real and integral cohomology of manifolds | singular or de Rham cohomology of manifolds in Mathlib |

See [`docs/Roadmap.md`](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.1/docs/Roadmap.md) for the per-stage notes.

## Building

- Lean: `lake exe cache get`, then `lake build`; the axiom check is
  `lake env lean scripts/Axioms.lean`.
- Agda: `agda/install.sh` (once), then `agda/build.sh`.
