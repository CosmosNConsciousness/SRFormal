# SRFormal — the homotopy layer in Cubical Agda (Stage 8)

This directory holds the homotopy-theoretic statements of P1 and P3 that Mathlib cannot reach:
- loop spaces of the circle, Eilenberg–MacLane spaces and their deloopings;
- the suspension isomorphism;
- identity types read as 2-loops.

They are proved in Cubical Agda on top of the agda/cubical library. The Lean development in the
rest of the repository is unaffected.

## Versions

| Component | Version | Notes |
|---|---|---|
| Agda | 2.8.0 | The version cubical v0.9's CI uses. Built from Hackage with GHC 9.4.7. |
| agda/cubical | v0.9 (tag) | Fetched by `build.sh` into `agda/.deps/cubical` (git-ignored). |

## The guarantee: `--cubical --safe --guardedness`

Every file starts with `{-# OPTIONS --cubical --safe --guardedness #-}`, and
`srformal.agda-lib` sets the same flags.
- **`--safe` is the analogue of the Lean axiom check.** It rejects `postulate`, unsafe pragmas
  (`TERMINATING`, `NO_POSITIVITY_CHECK`, …) and every other unsafe option, in the file and in
  everything it imports. agda/cubical v0.9 is itself compiled with `--safe`.
- **Holes are errors** in batch mode, so a file that checks has no unfinished goals.
- **`--guardedness`** is required because cubical v0.9 is compiled with it. It is a safe option:
  it permits guarded coinduction, checked by Agda.

`build.sh` also greps for `postulate` and for unsafe pragmas, as a second line of defence.

`CycleGraph.agda` and `Cohesion/LiftU1.agda` also pass `-WnoUnsupportedIndexedMatch`, as agda/cubical itself does. That
silences a warning that indexed pattern matches on `Fin` do not compute along transports. The
option is a warning setting, not an unsafe option.

The generated ledger ([`docs/Ledger.md`](../docs/Ledger.md), "Agda files") lists every file's
OPTIONS, pragmas, postulates and `--rewriting`, and whether `build.sh` reaches it; it also lists
the axiom parameters in the full type of every counted Agda result, as Agda reports it.

## Building

```bash
export PATH=/path/to/agda-2.8.0/bin:$PATH
agda/build.sh
```

With no arguments the script checks every file under `agda/SRFormal`. With arguments it checks
the files given, relative to `agda/`, e.g. `agda/build.sh SRFormal/Feasibility.agda`. The first
run fetches cubical and checks the library modules that are imported. Later runs reuse the
interface files.

## Installing Agda 2.8.0: `agda/install.sh`

Agda is **not** part of the cloud environment's setup script. Run the installer only in a session
that needs Agda:

```bash
sudo agda/install.sh
```

```bash
export PATH=/opt/agda/bin:$PATH
```

It takes an optional install directory, defaulting to `/opt/agda/bin`. It does nothing if Agda
2.8.0 is already there. It performs the steps that worked in this repository's sessions:
1. GHC 9.4.7 and cabal-install 3.8.1 from apt (Ubuntu 24.04), with zlib and ncurses headers.
2. Two fixes to `~/.cabal/config` for Ubuntu's cabal 3.8.1:
   - the Hackage URL becomes `https://` (the default is `http://`, which the session proxy does
     not serve);
   - `root-keys` is set to the six key IDs that https://hackage.haskell.org/root.json lists, with
     `key-threshold: 3`. The built-in list predates Hackage's key rotation, so cabal otherwise
     rejects the signed index. Newer cabal releases do not need this.
3. `cabal update`, then `cabal install Agda-2.8.0`. This takes about 20 minutes on 4 cores
   (1243 s in this environment).

## Statement cards

Agda results get statement cards in `agda/cards/`, numbered from **80** on, continuing the Lean
cards 00–79. Cards 80–89, 91–93, 95–100 and 103 are Agda cards (90, 94, 101 and 102 are Lean, in the top-level `cards/`). The format is that of the Lean cards (see `cards/TEMPLATE.md`):
- the paper statement in plain language;
- the Agda statements;
- the library results used;
- "Differences from the paper";
- the sign-off line.

"Checked with `--cubical --safe --guardedness`" takes the place of the axiom line.

## Contents

| File | Content | Card |
|---|---|---|
| `SRFormal/All.agda` | Imports every module; `build.sh` checks it | — |
| `SRFormal/Feasibility.agda` | The feasibility check: the library's ΩS¹ ≃ ℤ | — |
| `SRFormal/Circle.agda` | P1 §4.1: ΩS¹ ≃ ℤ by encode–decode, decode n = loopⁿ | 80 |
| `SRFormal/Suspension.agda` | P1 Lem two-Z: the suspension isomorphism, its naturality, charge n ↦ n, π₂(K(ℤ,2)) ≅ ℤ | 81 |
| `SRFormal/TwoZDirect.agda` | H²(S²) ≅ π₂(K(ℤ,2)) directly (K₂ an H-space, Eckmann–Hilton); it is card 81's route through ℤ composed with −ₕ; `two-Z-direct`, P1 Lem two-Z by the paper's chain (re-sync of 9 December; on ʃBU(1) in `Cohesion/Rebase.agda`) | 206 |
| `SRFormal/LargeGauge.agda` | P1 Lem large-gauge-charge, homotopy form: π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹) ≅ ℤ | 82 |
| `SRFormal/Delooping.agda` | P3 Lem 3.1: E ≅ π_{k+1}(K(E,k+1)), generic over loop spectra | 83 |
| `SRFormal/Witness.agda` | Generic lemmas on a group isomorphism G ≅ π_{k+1}(A) (classes, loops, inverses, cancellation) | 84–87 |
| `SRFormal/Defect.agda` | P3 Prop 2.6: Ω²K(ℤ,2) ≅ ℤ, refl ↦ 0, −n cancels n | 84 |
| `SRFormal/Bidirectional.agda` | P3 Thm 3.5 at U(1): the class equation, σ⁻¹, η̄ · σ⁻¹ = refl | 85 |
| `SRFormal/ChargeWitness.agda` | P3 Thm 4.1 at U(1): Φ : ℤ ≅ π₂(K(ℤ,2)), 2-loops, Φ(−n) = −Φ(n) | 86 |
| `SRFormal/ChargeConcat.agda` | P3: Φ(n) = f₁ⁿ, the class determines the term; Thm 4.6 at k = 0 for any group; k ≥ 1 forces the group abelian | 186 |
| `SRFormal/ChargeWitnessGeneral.agda` | P3 Thm 4.6, EM part: any abelian E, every k | 87 |
| `SRFormal/ChargeWitnessHSpace.agda` | P3 Thm 4.6, G a connected H-space: free = based, [S^k, G] ≅ π_k(G), Φ_G | 88 |
| `SRFormal/DeloopingNonAbelian.agda` | P3 Lem 3.1 at k = 0: E ≅ π₁(B E) for any group E | 89 |
| `SRFormal/EMMapsAll.agda` | pointed maps K(A,n) →∙ K(B,n) ≅ Hom(A,B) for every n ≥ 1; Hᵏ(X; A) ≅ Hom(E, A) given τ_{≤k}X ≃ K(E,k); the fundamental class ↦ id_E | 202 |
| `SRFormal/ExtractEAll.agda` | P3 Lem 3.1 for every k ≥ 1: P1's E is abelian, τ_{≤k+1}ʃBG ≃∙ K(E,k+1), π₀ hofib ≅ Hom(E, A), the class is id_E | 202 |
| `SRFormal/ChargeGeneral.agda` | P3 Thm 4.6 for every k ≥ 1: [η]_O through the Postnikov map is the charge; χ : π'_k G ≃ E | 203 |
| `SRFormal/ChargeGeneralHom.agda` | P3 Thm 4.6 for every k ≥ 1: χ is a group hom (K(E,k) a connected H-space, Eckmann–Hilton), so πₖG ≅ E and Φ : πₖG ≅ π_{k+1}K(E,k+1) are group isos | 207 |
| `SRFormal/CycleGraph.agda` | The realization of C_N is the circle; π₁(C_N) ≅ ℤ; π₀(\|C_N\| → S¹) ≅ ℤ | 91 |
| `SRFormal/ChargeGroup.agda` | Eckmann–Hilton for H-spaces; the charge group at k = 1; E := π_k(G) | 92, 93 |
| `SRFormal/EMRecognition.agda` | Eilenberg–MacLane recognition: K(G,1) for any G, K(G,n) for abelian G and every n | 95, 96 |
| `SRFormal/EMCorollaries.agda` | P1 eq. (halting) with the shape as a parameter; the Postnikov map; S¹ ≃∙ K(ℤ,1), coHomK 2 ≃∙ K(ℤ,2), τ≤2 S² ≃∙ K(ℤ,2) | 97–99 |
| `SRFormal/ChargeGroupAll.agda` | Eckmann–Hilton at level k; the charge group [S^k, G] for every k; Φ_G a group isomorphism | 100 |
| `SRFormal/SphereJ.agda` | P1, the X = S² case: H¹(S²; G) = 0 for every abelian G, J(S²) = 0, the charge in H²(S²) ≅ ℤ | 103 |
| `SRFormal/AllCohesion.agda` | Imports the cohesive layer (with `--cohesion`, which is infective); `build.sh` checks it | — |
| `SRFormal/Cohesion/Flat.agda`, `Axioms.agda` | ♭; the axioms (crisp induction, the Kock–Lawvere line, real cohesion) | 104 |
| `SRFormal/Cohesion/FlatPath.agda`, `FlatConn.agda`, `Discrete.agda` | (u♭ = v♭) ≃ ♭(u = v); connected crisp types with discrete loops are discrete; ♭S¹ ≃ S¹ | 105 |
| `SRFormal/Cohesion/CoeqSet.agda` | [Sh] Thm 9.2: the coequalizer of a free ℤ-action on a set is a set | 106 |
| `SRFormal/Cohesion/ShapeCircle.agda` | ʃ(R/ℤ) ≃ S¹, R/ℤ the coequalizer | 106 |
| `SRFormal/Cohesion/CircleU1.agda` | R/ℤ is a set ([Sh] Cor 9.4) and ≃ U(1); ʃU(1) ≃ S¹ and ʃBU(1) ≃∙ K(ℤ,2) for that one U(1) | 106, 108 |
| `SRFormal/Cohesion/NullLemmas.agda`, `U1Group.agda`, `U1Fibre.agda` | nullification lemmas; U(1) = R/ℤ, ker ≅ ℤ; the fibre of BR → BU(1) is Bℤ | 107 |
| `SRFormal/Cohesion/ShapeBU1.agda` | ʃBU(1) ≃∙ K(ℤ,2) | 108 |
| `SRFormal/Cohesion/ShapeCover.agda` | π₁(ʃU(1)) ≅ ℤ through the cover R → U(1): descent of its fibres, total space ʃR ≃ 1, encode a group isomorphism | 80 (re-base) |
| `SRFormal/Cohesion/Rebase.agda` | cards 81, 82, 85, 86, 91, 99, 103 restated with ʃU(1) and ʃBU(1) in place of S¹ and K(ℤ,2) | 81, 82, 85, 86, 91, 99, 103 (re-base) |
| `SRFormal/Cohesion/RebaseConn.agda` | cards 84, 127, 131, 186 (Defect, ReturnPath, ChargeConcat) restated on ʃBU(1)_conn, through the form classifiers (card 111) | 204 |
| `SRFormal/Cohesion/HexagonU1Bridge.agda` | card 197's Synthesis (`gaugeFixed-exists`) on card 116's U(1) hexagon | 204 |
| `SRFormal/Cohesion/Cited.agda` | cited hypotheses (Phase E): de Rham's theorem for closed manifolds, and [My] Conj 3.3.8 implying it; [My] Assumption 1, the form classifiers | 109 |
| `SRFormal/Cohesion/Forms.agda` | [My] Lemma 3.1.5: the form classifiers are ʃ-contractible | 109 |
| `SRFormal/Cohesion/FlatFib.agda`, `GoodFib.agda`, `Hexagon.agda` | ♭ preserves fibres; ♭♭ ≃ ♭; good fibrations; [My] Thm 2.4.2, the modal fracture hexagon; ♭g = ∗; no crisp section of q | 110, 112 |
| `SRFormal/Cohesion/BU1Conn.agda` | BU(1)_conn := fib(Bd); BU(1)_conn → BU(1) is a ʃ-equivalence; ʃBU(1)_conn ≃∙ K(ℤ,2) | 111, 108 |
| `SRFormal/Cohesion/HexagonU1.agda` | the hexagon at U(1); g is a set; q has no section | 112 |
| `SRFormal/Cohesion/ClassSequences.agda` | Stage 6's four exactness conditions on π₀(X → −); J(X) as the image of the left corner | 113, 114 |
| `SRFormal/Cohesion/FibreGroups.agda` | class groups Cl X n A = π_{n+1}(X → A); exactness from fibre sequences; sphere-map classes; Ω of a fibre; loop-class bijection, naturality, commutativity (no `--cohesion`) | 115 |
| `SRFormal/Cohesion/ClassGroups.agda` | Stage 6's four conditions for the class groups, every degree; an instance of `Stage6Hexagon` | 115 |
| `SRFormal/Cohesion/Deloop.agda` | ʃ commutes with Ω on crisp connected types; the hexagon of ΩBG is Ω of the hexagon of BG, with the maps | 115 |
| `SRFormal/Cohesion/HexagonRecord.agda` | `Stage6Hexagon`, an Agda mirror of Stage 6's Lean `Hexagon` (no `--cohesion`) | 115, 116 |
| `SRFormal/Cohesion/DeloopU1.agda` | the tower Y k = fib(K(U(1),k) → K(Λ¹,k)); ΩY(k+2) ≃ Y(k+1); Y 1 ≃ BU(1)_conn; Ω³Y₄ ≃ BU(1)_conn | 116 |
| `SRFormal/Cohesion/ClassesU1.agda` | card 113's sequences at U(1) as exact sequences of abelian groups; `U1-hexagon X : Stage6Hexagon`; Be ≃ Being(X) | 116 |
| `SRFormal/Cohesion/FlatHolonomyU1.agda` | ΩBU(1)_conn ≃ ker d ≃ ♭U(1), the first step toward J(X) = H¹(X; ℝ)/H¹(X; ℤ) | 117 |
| `SRFormal/Cohesion/FlatEM.agda` | ♭ of crisp abelian groups; [My] Lemma 2.1.4, K(♭A,1) ≃ ♭K(A,1), natural; ♭ of projections with ♭-contractible fibre | 118 |
| `SRFormal/Cohesion/FlatHolonomyJ.agda` | G∞ ≃ BR_conn, ♭G∞ ≃ K(♭ℝ,1), (−)♭ an embedding on BU(1)_conn, ker j = im H¹(X; ℤ), J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ); module `Divisibility`: J(X) divisible | 118, 119 |
| `SRFormal/Cohesion/CoeffChange.agda` | sums of homomorphisms and the change of coefficients on H¹ (no `--cohesion`) | 119 |
| `SRFormal/Cohesion/AeqU1.agda` | Stage 6's A_eq at U(1) (generic part in `ClassSequences.agda`) | 120 |
| `SRFormal/Cohesion/TowerContexts.agda` | slices as contexts: families, Σ ⊣ q* ⊣ Π, slice-product, telescope, μ (no `--cohesion`) | 121 |
| `SRFormal/Cohesion/TowerInput.agda` | Λ n = 𝔻ⁿ strong monoidal, inputs out of 𝔻, ʃ𝔻 ≃ 1, crisp infinitesimals vanish | 122 |
| `SRFormal/Cohesion/TowerCells.agda` | base-change cells as restriction maps, Yoneda, promotion datum, `TowerSpec` (no `--cohesion`) | 123 |
| `SRFormal/Cohesion/ExtractE.agda` | the intrinsic cell at U(1) is not invertible; the extracted E is ℤ, with id ↦ 1 | 124 |
| `SRFormal/Cohesion/CellObstruction.agda` | [η]_O is the value of the cell's class on the state; Bidirectional Stability and r112's witness on the cell, in ʃBU(1) | 201 |
| `SRFormal/Cohesion/SU2General.agda` | cards 202, 203 at SU(2): H⁴(ʃBSU(2); A) ≅ Hom(ℤ, A), fundamental class ↦ id, [η]_O = charge at k = 3 (under 𝒞) | 202, 203 |
| `SRFormal/EMMaps.agda` | pointed self-maps of K(ℤ,2) are classified by ℤ; pointed maps out of K(G,1) into a 1-type are homomorphisms and H-maps (no `--cohesion`) | 124, 130 |
| `SRFormal/Cohesion/HexagonLink.agda` | BU(1)_conn ≃ Ω³Y₄ crisp and pointed, carrying the hexagon's left half; card 118's J(X) is the image of card 116's j_* | 116, 118 |
| `SRFormal/CausalCompleteness.agda` | P3 Rem 6.3: the one-object category of (ℕ,+,0) is univalent; B(ℤ/2) is not (no `--cohesion`) | 142 |
| `SRFormal/ReturnPath.agda` | the computed return path at U(1); the witness resolution (no `--cohesion`) | 127, 131 |
| `SRFormal/Cohesion/CoefficientTruncated.agda` | ♭BU(1)_conn ≃ K(♭U(1),1) (uses ♭Λ¹ = ∗); re-exports RegIntraU1 | 128 |
| `SRFormal/Cohesion/RegIntraU1.agda` | reg^intra at U(1) without the form resolution: ♭BU(1)_conn 1-truncated, π_{≥2} = 0, π₂(reg^intra) = 0; Φ does not factor through reg | 128, 129, 172 |
| `SRFormal/Cohesion/FlatLambdaNecessary.agda` | ♭Λ¹ = ∗ is necessary: given d₀ ∘ ε = 0, ♭BU(1)_conn ≃ K(H,1), ♭BR_conn ≃ K(H,1), or one class of constant loops, implies ♭Λ¹ = ∗; the form data Λᵏ = ℝ, d₀ = d = 0 (not a model of `LongExact`) show this is not automatic | 199 |
| `SRFormal/Cohesion/LineNotDiscrete.agda` | char 0 and R♭ exclude a discrete line; with R a ℚ-algebra, ♭U(1) is not a point | 200 |
| `SRFormal/Cohesion/JGroup.agda` | J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) as groups with Be(X)'s structure | 130 |
| `SRFormal/Cohesion/Stability.agda` | P1 Prop "Stability is a property of the seeding mechanism" at U(1): the intrinsic cell's class is constant across passes; the relational part varies | 134 |
| `SRFormal/Cohesion/VectorFactor.agda` | P1 Lem compactness (iii): ʃRᵐ ≃ 1; vector factors carry no class and no charge | 135 |
| `SRFormal/Cohesion/TowerRegulator.agda` | halting on ʃBU(1); the inter-node regulator; the U(1) level | 125, 126 |
| `SRFormal/Cohesion/CircleClasses.agda` | classes at a circle test object (ʃX ≃ S¹) into a discrete, simply connected Z are trivial; the corner ʃg of every crisp hexagon is connected; S¹ → S¹ shows the loop hypothesis is needed | 143 |
| `SRFormal/Cohesion/DeRhamU1.agda` | P1 §3.1.2 at U(1): π₀(X → Π♭_dR Ê_ω) = 0 at the circle (S¹, R/ℤ), no de Rham hypothesis; Ω(Π♭_dR Ê_ω) ≃ K(♭ℝ,1); the corner is not contractible | 143 |
| `SRFormal/Cohesion/TowerVerification.agda` | P3 Cor 4.8 structurally; Constructive Sufficiency (no `--cohesion`) | 126 |
| `SRFormal/Inhabited.agda` | P3 Def inhabited: ∥a ≡ b∥₁; loop types inhabited; inhabitation does not fix the class (no `--cohesion`) | 149 |
| `SRFormal/IdentityType.agda` | P3 Def identity-type: the path object A^I → A × A, {a} ×^h_A {b} ≃ (a ≡ b), its fiber over (a, b) ≃ (a ≡ b); identity types of a set are propositions (no `--cohesion`) | 194 |
| `SRFormal/ChargeOfLevel.agda` | P3 Def spec: Spec = π₀ of the sections of Ad P; [X, G] for trivial Ad P; H¹ at G = K(ℤ,1); ≅ ℤ at U(1) on S¹ (card 82) (no `--cohesion`) | 195 |
| `SRFormal/Cohesion/DiamondClasses.agda` | P3 Rem compactification-halting: Map(R×R, K(ℤ,2)) ≃ K(ℤ,2) | 150 |
| `SRFormal/EM1Classes.agda` | ∥S¹ → K(A,1)∥₂ ≅ A (no `--cohesion`) | 151 |
| `SRFormal/Cohesion/FlatOutputU1.agda` | P1 Rem flat-vs-charge at U(1): the flat output's classes ≅ ♭U(1) | 151 |
| `SRFormal/Cohesion/DeRhamU1Lift.agda` | P1 §3.1.2 at U(1): q surjective on classes; Π♭_dR Ê_ω ≃∙ K(♭ℝ,2) | 143 |
| `SRFormal/Cohesion/TowerMechanisms.agda` | P1 Def mech-obs-gen: the cell as the unit, on sections restriction; the intrinsic cell is invertible exactly when q is an equivalence; Prop mu-eta; non-invertible cells of both mechanisms (no `--cohesion`) | 155–157 |
| `SRFormal/Cohesion/TowerInternal.agda` | P1 §2's tower internally: runs, inForce, μrun, tower map, strict base change, computed obstruction; P3 Def forward-arrow (no `--cohesion`) | 158, 159 |
| `SRFormal/Spectra.agda` | Ω-spectra, toSpectrum, shifts, H A, Σ²Hℤ, SpEquiv; classes form an abelian group (no `--cohesion`) | 160 |
| `SRFormal/Cohesion/StableLayer.agda` | ♭ and ʃ on spectra, levelwise; P1 Def being-becoming | 161, 162 |
| `SRFormal/Cohesion/EhatU1.agda` | Ê_U(1) as a spectrum; ΠÊ ≃ Σ²Hℤ as spectra; the hexagon at every level | 163 |
| `SRFormal/Cohesion/GaugeFixingLift.agda` | P1 §3.1.2's closed-manifold clause, conditional on de Rham | 164 |
| `SRFormal/UniversalCover.agda` | universal covers through a shape map; equivalence iff π₁ trivial (no `--cohesion`) | 165 |
| `SRFormal/Cohesion/GeneralG.agda` | the intrinsic cell for every crisp G; Rems classifying-objects-status and shape-corner; instances; closed-manifold corollaries | 166, 167 |
| `SRFormal/Cohesion/Stage6Port.agda` | Stage 6's class-level theorems over the Agda hexagon record (no `--cohesion`) | 168 |
| `SRFormal/Cohesion/RationalRegulator.agda` | P2 Main Theorem (iii) at U(1), stated; zero on homotopy groups | 172 |
| `SRFormal/NullCriterion.agda` | a null-homotopy criterion for maps out of K(A,1): the fibre group, its centrality, extension along the kernel (no `--cohesion`) | 174 |
| `SRFormal/FGExtension.agda` | extension along a finite direct sum of cyclic groups by division, explicit (`Div`) or mere (`MDiv`) (the finitely generated case of Baer's theorem, no choice); the splitting `fincyc-splits`; division in ℚ; ℤ² (no `--cohesion`) | 172, 197 |
| `SRFormal/WindingConstructive.agda` | P3 Thm 4.9 at U(1): the winding w(θ) of a lift in rational turns, extracted by unique choice from a mere witness; n on θ⁽ⁿ⁾ by `refl` (no `--cohesion`) | 196 |
| `SRFormal/HexagonSynthesis.agda` | P1 Thm 3.3 (i), finitely generated case, without choice: the class-level hexagon of abelian groups, additive Synthesis maps for h additive, the explicit Synthesis map and the additive lift; a torsion example (π₀Becoming = ℤ/2) (no `--cohesion`) | 197 |
| `SRFormal/HexagonBridge.agda` | card 197's `Hexagon` record and the shared `Stage6Hexagon` of cards 116/168 are interconvertible, with the same groups and maps | 204 |
| `SRFormal/Z2Cyclic.agda` | ℤ/2 is cyclic (generator 1, order 2), by division with remainder by 2 (no `--cohesion`) | 197 |
| `SRFormal/Cohesion/RationalRegulatorProof.agda` | P2 Main Theorem (iii) at U(1) on finitely generated groups: the rationalized regulator restricted along any ψ : A' → ♭U(1) is null; the torus example | 172 |
| `SRFormal/Quaternions.agda` | the Hamilton product on R⁴ and the group SU(2) on the unit 3-sphere, for every commutative ring (`--cohesion` only because Cited's spheres are imported) | 175 |
| `SRFormal/Cohesion/SU2Level.agda` | BSU(2); SU(2) silent; τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4); P3 Thm 4.6's Φ at SU(2) (cited shape hypothesis) | 175 |
| `SRFormal/SO3.agda` | SO(3) = SU(2)/±1 as a group; the double cover is a homomorphism | 176 |
| `SRFormal/RP3.agda` | RP 3 is connected with π₁ ≠ 0 at every point (no `--cohesion`) | 176 |
| `SRFormal/Cohesion/SO3Level.agda` | BSO(3); SO(3) not silent; E's second isomorphism at SO(3) (cited instance SO(3) ≅ ℝP³) | 176 |
| `SRFormal/ExtractEGeneral.agda` | Beyond U(1): fiber of Πq connected with π₁ ≅ π₂ΠBG; π₀hofib ≅ H²(ΠBG; A) ≅ Hom(π₂ΠBG, A) at a discrete K(A,2), class ↦ id (generic in Null S, no `--cohesion`) | 188 |
| `SRFormal/RP3Pi1.agda` | π₁(ℝP³) ≅ ℤ/2 at every base point (monodromy of S³ → ℝP³; no `--cohesion`) | 189 |
| `SRFormal/EMMapsGeneral.agda` | (K(A,2) →∙ K(B,2)) ≅ Hom(A,B) with id ↦ id; H²(X;A) ≅ Hom(π₂X, A) for 1-connected X, fundamental class ↦ id (no `--cohesion`) | 177 |
| `SRFormal/Cohesion/EGeneral.agda` | ΠBG 1-connected, π₂ΠBG ≅ π₁ΠG, H²(ΠBG; π₂ΠBG) ≅ Hom with the obstruction ↦ id, for every crisp G with connected shape | 177 |
| `SURVEY.md` | Which statements of P1 and P3 the library makes provable (the accepted survey) | — |
| `cards/` | Agda cards 80–89, 91–93, 95–100, 103–131, 134, 135, 142, 143, 149–151, 155–168, 172, 174–177, 194–197, and the template (cards 90, 94, 101, 102 are Lean, in `cards/`) | — |
| `install.sh`, `build.sh` | Install Agda 2.8.0; check everything | — |

A note on elaboration. The delooping isomorphisms (`πK`, `ΩK`, `πEM`, `ΩEM`), χ₂ and the
abbreviations [σ], η̄ and σ are `opaque`. Comparing a stated type with a proof's type is then
syntactic, and nothing is evaluated on concrete 2-loops. The abbreviations are unfolded only in the
lemmas that need them (`unfolding`). Every lemma has its type written out and checked.
