# SRFormal

A Lean 4 / Mathlib formalization, with a Cubical Agda layer for the homotopy theory, of the first
three papers of the *Spectral Realization* series:
P1 (*Spectral Realization*), P2 (*Causal Factorization Algebras*) and P3 (*Causal Topological
Quantum Field Theory*). The sources are in [`papers/`](papers), in their versions of 21 November
2026. Every formalized statement has a statement card: Lean cards 00–79 in [`cards/`](cards), and
Cubical Agda cards 80–89, 91–93, 95–100, 103–131, 134, 135, 142, 143 and 149–151 in [`agda/cards/`](agda/cards)
(cards 90, 94, 101, 102, 132, 133, 136–141, 144–148, 152–154, 169–171 and 173 are Lean, in `cards/`).
Each card gives the paper statement in plain language, the Lean or Agda statement, and every
difference between them. [`docs/PaperMap.md`](docs/PaperMap.md) maps each paper statement to its
Lean or Agda names and its card, and opens with a count per paper.

## Foundations

The Lean part uses Lean 4 and Mathlib with the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The Agda homotopy layer (cards 80–103) uses Cubical Agda with
`--cubical --safe --guardedness`; univalence is a theorem there, and nothing is assumed.

The synthetic cohesive layer (Stage 13, cards 104–108, [`agda/SRFormal/Cohesion/`](agda/SRFormal/Cohesion))
adds axioms. It follows Shulman's real-cohesive HoTT ([Sh] = arXiv:1509.07584v3) with Myers'
smooth reals ([My] = arXiv:2106.15390v2).

**How the axioms enter.** Each axiom is a *type* defined in `Cohesion/Axioms.agda`. A module that
uses it takes an inhabitant as a module parameter (crisp, `@♭`, where the axiom mentions ♭), or,
for the ring axioms, reads it as a field of the record `LineAxioms`. Nothing is postulated. Every
module is checked with `--safe` (and `--cohesion`). So every result holds in any model of the
axioms it takes as parameters. Agda 2.8 rejects record fields whose type mentions ♭, so those
axioms are parameters, not fields (card 104).

| Axiom | Source | How it enters | Used by |
|---|---|---|---|
| Crisp ♭-induction | [Sh] Lemma 5.1 | type `♭Crisp`; crisp module parameter | cards 110, 112–116 ([Sh] Thm 6.18, ♭♭A ≃ ♭A) |
| Crisp Id-induction | [Sh] Thm 5.6 | type `J♭Crisp`; crisp module parameter | cards 105–108, 110–117 |
| Crisp truncation-induction | [Sh] Thm 5.8 | type `∥∥Crisp`; crisp module parameter | cards 105, 108, 110–117 |
| Crisp S¹-induction | [Sh] Thm 5.7 and the remark after it | type `S¹Crisp`; crisp module parameter | cards 105, 106, 108, 111, 112, 116, 117 |
| The line R | P1 eq. (formal-disk); [My] Assumption 1 | a commutative ring `Rring`; crisp module parameter | cards 104–108 |
| R has characteristic 0 | [My] Assumption 1; used as in [Sh] Cor 9.4 | field `char0` of `LineAxioms`; cards 106–108 take its type as a crisp module parameter | cards 106–108 |
| Kock–Lawvere for 𝔻 = {d : R \| d² = 0} | Kock, *SDG*, Part I §1; P1 eq. (formal-disk) | field `KL` of `LineAxioms` | part of the layer; not used by cards 105–108 |
| Real cohesion (R♭): a crisp type is discrete iff it is R-null | [Sh] §8 Axiom R♭; [My] Axiom ℝ♭ | types `R♭→`, `R♭←`; crisp module parameters | `R♭→`: cards 106, 108, 110–117; `R♭←`: cards 108, 110–117 |
| The only crisp infinitesimal is 0: ♭𝔻 ≃ 1 | P1 §2.2 ("a map from an ordinary Cartesian space into D factors uniquely through its point"); model: global points of 𝔻 in the Cahiers topos are {0} | type `♭𝔻≃1`; crisp module parameter | Stage 16 |
| R is a ℚ-algebra | standard in SDG; model: C^∞(ℝ) ⊇ ℚ | type `ℚAlgebra`; crisp module parameter | Stage 16 (card 119) |
| Unity of Opposites | [My] Axiom 2 | not an axiom: it follows from R♭ once ʃ is R-nullification (card 104; `UoO` in `Hexagon.agda`) | derived, used by card 110 |

The shape ʃ is *defined* as nullification at R (the library's `Null`), not assumed. Stage 13 (b)
re-bases the U(1) cards of Stages 8–11 on ʃU(1) and ʃBU(1). Those cards modelled U(1) by S¹ and
the shape corner by K(ℤ,2); the re-based statements are about the shapes themselves, which are
proved from these axioms to be S¹ ≃ K(ℤ,1) and K(ℤ,2).

**The common model.** Every axiom holds in the ∞-Cahiers (∞-Dubuc) topos of formal smooth
∞-groupoids, SynthDiff∞Grpd (Schreiber, *Differential cohomology in a cohesive ∞-topos*,
Def. 4.5.7 and Rem. 4.5.6, as cited in [My] p. 28). [`docs/CohesivePlan.md`](docs/CohesivePlan.md) §2
gives the source and the model for each axiom.

**The open point.** Soundness of crisp type theory with univalent universes in ∞-toposes is
conjectural (Shulman Rem 7.5, Myers Rem 1.5.4). So "holds in SynthDiff∞Grpd" is the intended
reading, not yet a theorem about the semantics.

**Cited hypotheses.** Results that hold in the model but that the synthetic theory does not
prove are types in `Cohesion/Cited.agda`, never assumed globally. The first is de Rham's theorem
for closed manifolds. P1 §3.1.2 and §3.2.1 rest on it. It is a hypothesis because its synthetic
form is Myers' open Conjecture 3.3.8: "Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ)
vanishes for all k."
The second is Myers' Assumption 1, the form classifiers Λᵏ with the resolution
0 → ♭U(1) → U(1) → Λ¹ → Λ² → ⋯ (card 109). It is a hypothesis because Myers defers its
construction to future work (Rem 3.1.2); docs/CohesivePlan.md §7 assesses deriving it. Cards 111
and 112 depend on it.
The Agda layer uses no choice, and Baer's theorem is not a parameter. P2 Main Theorem (iii) is
proved on finitely generated groups by explicit division in ℚ (card 172, `FGExtension.agda`), and
P1 Thm 3.3(i) for finitely generated π₀Becoming(X) by explicit division in J(X) (card 183). The
fully general cases (Baer) are not targets.
The shape of a closed manifold is its homotopy type (`ClosedManifoldShape`, card 167; Schreiber
§4.4, Shulman §8–9), with the spheres and, since Step 10a, SO(3) ≅ ℝP³ as instances (Bröcker–tom
Dieck I (6.18); the type `RP 3` of Buchholtz–Rijke). Cards 175 and 176 (the SU(2) and SO(3)
levels) depend on it and are not counted.

## What is formalized

**P1 — Spectral Realization.**
- *The syntax of the generation step* (§2), in an abstract monoidal setting with a category V and
  an object D standing for the base topos and the formal disk: the generative functor Λ, the step
  input, runs and their indices, the classifiers, the tower maps, the tower of slices, and the
  lax evaluation.
- *The U(1) level on the pass graph C_N* (§4): the incidence matrix and Laplacians, the spectrum
  4 sin²(πk/N) and its continuum limit, the DEC action, the background field and its holonomy,
  winding and large gauge transformations, and π₁(U(1)) ≅ ℤ.
- *Spectral Realization on classes* (§3.3), with exactness taken as hypotheses: Analysis retracts
  Synthesis, the residual, the split idempotent and the gauge-fixed sector, the additivity defect,
  and the U(1) instance. Also Prop 2.5, the convergence of the intra-node chain, through its twin
  in P2.
- *The flat holonomy on its cohomology side*: at C_N, H¹(C_N; ℝ) ≅ ℝ, H¹(C_N; ℤ) ≅ ℤ,
  J(C_N) = H¹(ℝ)/H¹(ℤ) ≅ ℝ/ℤ ≅ U(1), H¹(C_N; ℝ) ≅ ℋ¹ and H²(C_N; ℤ) = 0; at S², in Cubical
  Agda, H¹(S²; G) = 0 for every abelian G, so J(S²) = 0.
- *The homotopy layer at U(1)*, in Cubical Agda (§4.1, Lem two-Z, Lem large-gauge-charge), with
  U(1) modelled by its homotopy type S¹:
  - ΩS¹ ≃ ℤ by encode–decode;
  - the suspension isomorphism H̃¹(S¹; ℤ) ≅ H̃²(S²; ℤ) with its naturality, sending charge n to n;
  - π₂(K(ℤ,2)) ≅ ℤ;
  - π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹; ℤ) ≅ ℤ with the winding reading;
  - S¹ ≃∙ K(ℤ,1), derived by Eilenberg–MacLane recognition.
- *The halting condition, eq. (halting), with the shape as a parameter*, in Cubical Agda: for a
  pointed k-connected X with π_{k+1} X ≅ E, τ_{≤k+1} X ≃∙ K(E, k+1). It rests on the
  Eilenberg–MacLane recognition theorem, proved for every n: a pointed (n−1)-connected
  n-truncated type with π_n ≅ G is K(G, n).

See the PaperMap tables
[P1 §2](docs/PaperMap.md#p1--the-generative-functor-runs-classifiers-and-the-tower),
[P1 §4](docs/PaperMap.md#p1-4--the-u1-level-on-the-pass-graph-c_n-stage-3),
[P1 §3.3](docs/PaperMap.md#p1-33-and-p3-lem-roundtrip--spectral-realization-on-classes-stage-6) and
[the Agda layer](docs/PaperMap.md#p1-and-p3--the-homotopy-layer-in-cubical-agda-stage-8).

**P2 — Causal Factorization Algebras.**
- *Hodge theory and large gauge on C_N* (§6.2–6.3), including the exact sequence
  0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1. In Cubical Agda, the realization of C_N is the circle, so
  π₁(C_N) ≅ ℤ, as Cor 6.14's flat moduli Hom(π₁(C_N), U(1)) uses.
- *The DEC-level BV complex on any finite directed graph* (§2, §6.1–6.6): strong deformation
  retracts, Green's operators, the antifield-doubled complex and its cohomology, the Hodge and
  forward SDRs, and the master action.
- *The Homological Perturbation Lemma*, proved here because Mathlib lacks it, and *the pass chain*
  (§2.3, §6.6–6.8): the interaction filtration, the n-th pass at filtration degree n, convergence,
  causality, the HPL dictionary, and the tensor-power lift.
- *The combinatorics of §3–§5*:
  - the causal domain and no spacelike separation;
  - the causal factorization algebra in its discrete model k[G] (unit, associativity, local
    constancy, commutativity exactly for abelian G);
  - precubical sets and the product 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r of r pass graphs, with its n-cubes described for
    every r, and cubical chains with ∂² = 0;
  - the brackets ℓ₁, ℓ₂ and Thm "The brackets" (i)–(iii);
  - the plaquette holonomy to second order, with its flatness, curvature and abelian corollaries;
    and, in a Banach algebra, with an O(t³) remainder along the scaling A ↦ tA.

A table maps the parts of the Main Theorem to the cards that prove them. See the PaperMap tables
[§6.2–6.3](docs/PaperMap.md#p2-6263--hodge-theory-and-large-gauge-on-c_n-stage-3),
[§2 and §6.1–6.6](docs/PaperMap.md#p2-2-and-6166--the-sdr-and-the-dec-level-bv-complex-stage-4),
[§2.3 and §6.6–6.8](docs/PaperMap.md#p2-23-and-6668-p1-prop-25--the-hpl-and-the-pass-chain-stage-5),
[§3–§5](docs/PaperMap.md#p2-35--the-causal-factorization-algebra-hdas-and-brackets-stage-7) and
[the Main Theorem](docs/PaperMap.md#p2-main-theorem-thmmain-where-its-parts-are-formalized).

**P3 — Causal Topological Quantum Field Theory.**
- *The directed bordism category Bord^dir_1* (§5). It is symmetric monoidal, End(x) ≅ (ℕ, +, 0),
  the causal step f is not invertible, x has no duals, and there are no closed causal curves.
- It is not closed under orientation reversal (Cor 5.5(iv)). The Lean states the combinatorial
  content: a dagger exists, but every dagger fixes f, so none reverses the causal step.
- It is the free symmetric monoidal category on one object with one endomorphism. Evaluation at
  (x, f) is an equivalence of categories. Its hom-sets are wreath products:
  End(x^{⊗n}) ≅ ℕ ≀ Sₙ, each endomorphism being a tuple of powers of f followed by a permutation.
- *Also from P3*: the Synthesis–Analysis roundtrip on classes, and the computational content of
  Thm 4.9 at U(1) (a computable winding number).
- *The identity-type theorems of §2–§4*, in Cubical Agda, with the shape corner modelled by
  K(ℤ,2), or K(E, k+1) in general:
  - Lem 3.1: E ≅ π_{k+1}(K(E, k+1)) for abelian E, by iterated delooping, and E ≅ π₁(B E) at
    k = 0 for any group;
  - Prop 2.5: Id_{Id(A,A)}(refl, refl) is a group ≅ ℤ, refl has class 0, and −n cancels n;
  - Thm 3.5 at U(1): the class equation [σ] = Σ(charge) = [η]_O, and the return 2-path σ⁻¹ whose
    composite with the obstruction is refl;
  - Thm 4.1 at U(1): Φ : ℤ ≅ π₂(K(ℤ,2)), with each Φ(n) a 2-loop;
  - Thm 4.6: its Eilenberg–MacLane part for any abelian E, and its H-space form. Free and based
    classes agree for a connected H-space G, so the charge [S^k, G] is π_k(G); π_k(G) is abelian,
    so E := π_k(G) needs no hypothesis; the Postnikov map G → K(π_k G, k) is constructed; and
    for every k the charge is a group under pointwise multiplication, with Φ_G a group
    isomorphism.

See the PaperMap tables [P3 §5](docs/PaperMap.md#p3--causal-topological-quantum-field-theory-5),
[the roundtrip](docs/PaperMap.md#p1-33-and-p3-lem-roundtrip--spectral-realization-on-classes-stage-6),
[Thm 4.9](docs/PaperMap.md#p3-thm-49-at-u1-stage-3) and
[the Agda layer](docs/PaperMap.md#p1-and-p3--the-homotopy-layer-in-cubical-agda-stage-8).

**The axiom guarantee.** Every Lean result builds with **no `sorry`** and no new axioms. Each one
depends only on the standard axioms **`propext`, `Classical.choice` and `Quot.sound`**.
`scripts/Axioms.lean` checks this for all **847** results (`lake env lean scripts/Axioms.lean`).

**All checks at once:** `scripts/check.sh` runs the Lean build and axiom check, the Agda build (`agda/build.sh`), and the blueprint check. **Blueprint site:** [`site/index.html`](site/index.html) is generated by `scripts/blueprint.py` from `docs/PaperMap.md` and the cards: one row per P1–P3 statement with its class, category (counted, specified, out of reach), cards (status, sign-off) and formal names linked to their declarations. `--check` fails if a name is not declared in the file the PaperMap gives, a card is missing, a row has no class, or the site is stale.
Every Agda result (cards 80–89, 91–93, 95–100, 103–131, 134, 135, 142, 143, in [`agda/`](agda)) is checked with
**`--cubical --safe --guardedness`**, which rejects postulates, unsafe pragmas and holes
(`agda/build.sh`). Cards 104–130, 134, 135 and 143 (except 121, 123, 126, 127) add `--cohesion` and take the axioms of Foundations as module
parameters.

## What is not formalized

Some statements need theory that neither Mathlib nor the cubical library has, for example:
- cohesive ∞-toposes themselves (the shape modality is formalized only synthetically, from the
  axioms listed under Foundations, in Stage 13);
- U(1) as a Lie group, and smooth gauge groups;
- Lurie's theorem on factorization algebras and E₁-algebras;
- cubical Dold–Kan and the nerve theorem;
- the Baker–Campbell–Hausdorff series;
- the ∞-topos readings of P3's identity-type theorems (the Beck–Chevalley 2-cell of the tower,
  the compactified causal diamond).

Eilenberg–MacLane spaces, the HoTT encode–decode proof and the second-order identity types are
not in Mathlib, but the cubical library has them. Stage 8 proves the corresponding statements in
Cubical Agda, with the smooth objects modelled by their homotopy types. The library lacks the
Eilenberg–MacLane recognition theorem, so Stage 10 proves it.

These are listed in [`docs/Roadmap.md`](docs/Roadmap.md) under "Out of reach", and per stage.
Where a statement is proved only with an extra hypothesis or in a restricted form, its card says
so under "Differences from the paper". The PaperMap counts these per paper.

**The higher category theory is not formalized.** The following are not formalized:
- ∞-toposes (𝓔_dSt, its slices, 𝒱);
- the cohesive and differential-cohesive modalities;
- stable ∞-categories, and the hexagon as a diagram of homotopy pullbacks;
- Λ as a map of ∞-operads;
- mates and Beck–Chevalley cells;
- homotopy fibres and Postnikov towers in ∞-toposes (the first Postnikov stage of a pointed type
  is done in Cubical Agda, card 98);
- E₁-algebras and factorization algebras in the ∞-sense.

The Lean works with the 1-categorical skeleton: ordinary monoidal categories and `Over`-slices.
It also works with classes (π₀), and takes the exact sequences of the fracture squares as
hypotheses. The ∞-level inputs rest on the published theory that the papers cite.

## Building

- Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml` / `lake-manifest.json`).
- `lake exe cache get` downloads prebuilt Mathlib. Then run `lake build`.
- Axiom check: `lake env lean scripts/Axioms.lean`.

## Stages

Stages 1–19, the phase (d) survey and the survey of phases E and F with its fidelity audit ([`docs/Audit.md`](docs/Audit.md), [`docs/SurveyEF.md`](docs/SurveyEF.md)) are complete; P1–P3 is closed. Stages 20–22 are done; Stage 23 (P3 Rem 6.3 in Cubical Agda) is in review. Each stage is one pull request (Stage 13 has two: (a) and (b)).

1. **Stage 1 (with 1b):** Bord^dir_1, freeness, syntax, closed curves, dagger, the generative functor (P3 §5, P1 §2). Cards 00–12.
2. **Stage 2:** the tower and the lax evaluation (P1 §2.2–2.4, P4 Thm 8.1). Cards 13–15.
3. **Stage 3:** U(1) on the pass graph C_N (P1 §4, P2 §6.2–6.3, P3 Thm 4.9 at U(1)). Cards 16–31.
4. **Stage 4:** the free BV complex and its SDRs (P2 §6.1–6.6). Cards 32–43.
5. **Stage 5:** the HPL and the pass chain (P2 §2.3, §6.6–6.8, P1 Prop 2.5). Cards 44–53.
6. **Stage 6:** Spectral Realization on classes (P1 §3.3, P3 Lem roundtrip). Cards 54–62.
7. **Stage 7:** the causal factorization algebra and the HDA (P2 §3–§5). Cards 63–79.
8. **Stage 8:** the homotopy layer in Cubical Agda (P1 §4.1, Lem two-Z, Lem large-gauge-charge;
   P3 Lem 3.1, Prop 2.5, Thm 3.5, Thm 4.1, Thm 4.6). Cards 80–88, in `agda/`.
9. **Stage 9:** closing pass — Lem 3.1 at k = 0, the r-fold product of pass graphs, π₁(C_N) ≅ ℤ,
   the charge group at k = 1, E := π_k(G), and the BCH remainder in a Banach algebra. Cards 89–94.
10. **Stage 10:** Eilenberg–MacLane recognition in Cubical Agda, with the halting form, the
    Postnikov map and the U(1) corollaries; the charge group for every k. Cards 95–100.
11. **Stage 11:** End(x^{⊗n}) ≅ ℕ ≀ Sₙ (Lean), J(C_N) ≅ U(1) on its cohomology side (Lean), and
    H¹(S²; G) = 0, J(S²) = 0 (Agda). Cards 101–103.
12. **Stage 12:** the plan for a synthetic cohesive layer ([`docs/CohesivePlan.md`](docs/CohesivePlan.md)).
13. **Stage 13:** the synthetic cohesive layer (see Foundations): ♭ and the axioms; [Sh] Thm 9.2,
    the coequalizer R/ℤ is the quotient group U(1); ʃU(1) ≃ S¹; ʃBU(1) ≃∙ K(ℤ,2) for the same
    U(1); de Rham's theorem as a cited hypothesis. Cards 104–108, in `agda/`. Part (b) re-bases
    cards 80–82, 85, 86, 91, 99 and 103 on ʃU(1) and ʃBU(1). Card 80 now goes through the cover
    R → U(1) itself and is proved as stated, from the axioms.
14. **Stage 14:** Myers' modal fracture hexagon (Thm 2.4.2) for crisp higher groups. Also Myers'
    form classifiers as a cited hypothesis; BU(1)_conn → BU(1) a ʃ-equivalence; at U(1), no
    section of q; the class sequences and J(X) on pointed sets. Cards 109–114, in `agda/`.
15. **Stage 15:** the delooped hexagon. The hexagon continues one delooping at a time ([My]
    Thm 2.4.2, last sentence), and the class sequences are exact sequences of groups. At U(1), the
    tower Y k = fib(K(U(1),k) → K(Λ¹,k)) deloops BU(1)_conn, and card 113's class sequences are
    exact sequences of abelian groups with Be = Being(X). This gives an Agda instance of Stage 6's
    `Hexagon` for every test type X, a cross-system correspondence with Lean cards 54–60. Also
    the first step toward J(X) = H¹(X; ℝ)/H¹(X; ℤ), with the remaining steps listed. Cards
    115–117, in `agda/`.
16. **Stage 16:** J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) at n = 1 for every X; Stage 6's remaining hypotheses
    at U(1): J divisible (with R a ℚ-algebra) and A_eq; two new axioms, ♭𝔻 ≃ 1 and "R is a
    ℚ-algebra". Then phase (d), the tower stated internally: slices as contexts, Λ and the inputs
    out of 𝔻, promotion and base-change cells, the intrinsic cell and E at U(1), halting on ʃ,
    the inter-node regulator (flagged as a possible paper change), P3 Cor 4.8 and Constructive
    Sufficiency. Cards 118–126, in `agda/`. The review added a fidelity audit (content,
    specification, restatement): cards 121, 122, 123, 125 and 126 are specifications only, and
    their paper statements are listed as "specified", not counted. It also proved E ≅ ℤ at U(1)
    (card 124) and linked cards 116 and 118 through one BU(1)_conn.
17. **Stage 17:** the remaining-work list. New content cards 127–133:
    - the computed return path;
    - the 1-truncated coefficient object at n = 1;
    - Φ against the regulator;
    - J(X) as groups with Be(X)'s structure;
    - the witness resolution, P3 Cor 4.8 and Constructive Sufficiency at U(1);
    - the exact valuation of each pass;
    - the cubic vertex ℓ₃ on C_N from the lattice gauge generator.
18. **Stage 18:** the blueprint site (phase F) with name checks for Lean and Agda, added to the
    checks. The 1-categorical Lurie form for the discrete CFA was judged a restatement of cards
    65–68 and skipped. The PaperMap now lists every P1–P3 statement with no formal form, with its
    missing theory.

    Audit correction: card 42's master equation is vacuous in the even model.
19. **Stage 19:** the last P1–P3 stage. New content cards 134–136:
    - P1 Prop "Stability is a property of the seeding mechanism" at U(1): the intrinsic cell's
      class is constant across passes, and the relational part varies (card 134);
    - P1 Lem "Failure modes of the compactness condition" (iii): ʃRᵐ ≃ 1, no class, no charge
      (card 135);
    - P2's gauge generator from the full Bernoulli series, agreeing with card 133 through ℓ₃
      (card 136). The L∞ relations need Grassmann-odd ghosts (deferred).

    Release notes for v1.2: [`docs/release-notes-v1.2.md`](docs/release-notes-v1.2.md).
20. **Stage 20:** survey of Grassmann-odd ghosts and of upstreaming (no code).
21. **Stage 21:** Grassmann-odd ghosts. New content cards 137–141:
    - super functions with odd ghosts and antifields, and the BV antibracket;
    - P2 Prop "Q_BV is Hamiltonian" in the odd model, with {S,S} = 0 ⇔ Q_BV² = 0, replacing card
      42's restatement;
    - the closure of the lattice gauge algebra for gl_n with based ghosts, and the derivative of exp
      at all orders;
    - the master equation and the L∞ relations of the lattice master action, order by order in ϰ,
      and the homotopy Jacobi identity on P2's inputs.

    Paper finding, awaiting the author: P2's reduced ghosts Ω⁰_red ⊗ 𝔤 are not closed under the
    bracket for non-abelian 𝔤 (card 141).
22. **Stage 22:** survey of P3 §6 in Rzk (no code). Rzk stays deferred.
23. **Stage 23:** P3 Rem 6.3 in Cubical Agda (card 142). The causal syntax is complete: B(ℕ,+,0)
    is univalent, B(ℤ/2) is not. Paper finding on card 127 (P3 Rem 6.1).
24. **Stage 24:** survey of Deferred items (1)+(4) and (8) (no code).
25. **Stage 25:** P1 §3.1.2's U(1) clause without the de Rham hypothesis (Agda card 143). P1 §5
    on a local patch (Lean, `SRFormal/Atiyah/`): the local Atiyah algebroid and its CE differential
    with odd ghosts, d̂ = d + s, the ghost as Maurer–Cartan form, and the Russian formula with the
    BRST laws s b = dϖ, s ϖ = 0 computed from d̂ (cards 144–146, counted). Thm 5.1's patching
    computation f_i − f_j = i_v d ln g_ij (card 147, cited-dependent on Atiyah 1957, not counted).
26. **Stage 26:** survey (no library code): the exact remaining list, the HCT inventory and the
    build order (`docs/SurveyStage26.md`). Cited theorems reclassified; P3 Prop 5.3(iii)'s
    Cobordism-Hypothesis sentence proved (card 148).
27. **Step 0:** the 61 remarks of P1–P3 audited (`docs/RemarkAudit.md`); 8 definitions and 13
    remark claims recorded as pending rows; interpretive and metatheoretic sentences marked as
    not targets.
28. **Step 1:** cleanup without a new layer: cards 149–154 and updates to cards 139, 143 (P1–P3
    remark claims, two definitions, the ghost-number grading, the U(1) corner as K(♭ℝ,2)).
29. **Step 2:** the tower internally (L-T): cards 155–159 (P1 Def mech-obs-gen; the intrinsic
    cell is invertible exactly when the covering is an equivalence; Prop mu-eta with a
    non-invertible relational cell; the tower of §2 with slices as families; P3 Def forward-arrow).
30. **Step 3:** spectra (L-S): cards 160–164 (Ω-spectra and Hℤ; ♭ and ʃ on spectra; P1 Def
    being-becoming; ΠÊ ≃ Σ²Hℤ as spectra at U(1); the closed-manifold clause conditional on de Rham).
31. **Step 4:** general G (L-G): cards 165–168 (universal covers through the shape; the intrinsic
    cell is invertible exactly when π₁(ʃG) = 0, for every crisp G; the cited shape of closed
    manifolds; Stage 6's class-level theorems in Agda).
32. **Step 5:** Lie algebroids (L-L): card 169 (Atiyah's local description proved on the chart
    model; P1 Thm 5.1 counted in restricted form).
33. **Step 6 (partly):** card 170 (P2 Def SDR on Mathlib's homological complexes); the rest of the
    Lean algebra is recorded as remaining in the Roadmap.
34. **Step 7:** card 171 (cubical sets with connections; P2's cubical completion HDA^Γ as a left
    adjoint; P2 Thm Cubical Dold–Kan stated, cited).
35. **Step 8:** card 172 (P2 Main Theorem (iii) at U(1): stated in Step 8; the null-homotopy on
    finitely generated groups proved by explicit division in ℚ since the decisions of 3 December;
    the general case, which needs Baer's theorem, is not a target) and card 174 (the null criterion
    it uses).
36. **Step 9 (partly):** card 173 (P2 Defs preFA and lcFA on the causal interval site; the discrete
    model is a locally constant prefactorization algebra).
37. **Step 10a (a):** cards 175 (SU(2) as unit quaternions; silent; τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4) and P3
    Thm 4.6 at SU(2), cited-dependent), 176 (SO(3) = SU(2)/±1; ℝP³ not simply connected; SO(3) not
    silent, cited-dependent) and 177 (H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) with id the obstruction, for
    every crisp G with connected shape; no hypothesis).
38. **Step 10a (b):** cards 178 (P2's δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) from multilinear brackets of
    every arity; Thm pass-filtration and "built from ℓ₂ alone" for it), 179 (the symmetrization
    step of the lift to Ŝ(A[1]): conjugation by retractions and averaging over a finite group) and
    180 (the BV Laplacian on the odd model: Δ² = 0, the BV relation, Berezin integration, ∫ΔF = 0;
    supporting).
39. **Step 10a (c):** cards 181 (P2 Def FA on the causal interval site in k-modules: the Čech
    complex and the local-to-global axiom; it holds for every finite causal cover) and 182 (every
    locally constant prefactorization algebra is a factorization algebra, so the discrete model
    is: Prop CFA-ltg in degree 0; P2 Rem concat-is-product returned to pending until Step 10 by
    the decisions of 3 December).
40. **Decisions of 3 December (the 2 December paper pass):** card 183 (P1 Thm 3.3(i) for finitely
    generated π₀Becoming(X): additive Synthesis maps by explicit division in J(X); the
    non-additive Synthesis map made explicit, an additive lift on the generators corrected in
    curvature by a Hodge section of d) and card 172 reproved without choice
    (`FGExtension.agda`: the finitely generated case of Baer's theorem by explicit division in ℚ).
    `QInjective` removed.
41. **Step 1 of 3 December (quote sync to the text of 2 December):** cards 184 (P2 Prop 6.31(v):
    the limit of the pass chain solves Maurer–Cartan exactly when a solves the transferred
    equation, both directions), 185 (the perturbed retract without K̂² = 0: a counterexample to
    P2's K̂² sentence for p_δ i_δ = id), 186 (P3 Φ(n) = f₁ⁿ; Thm 4.6 at k = 0; k ≥ 1 forces the
    group abelian) and 187 (P1 Lem dcart, cited). Cards 41, 57, 125 extended; card 127's finding
    resolved.
42. **Step 2 of 3 December (E beyond U(1); π₁(SO(3)) ≅ ℤ/2):** cards 188 (for a comparison
    with ʃBG̃ 2-connected and ʃBG 1-connected, E = π₁(fiber of Πq) ≅ π₂ΠBG, and at a discrete
    K(A,2), π₀hofib ≅ H²(ΠBG; A) ≅ Hom(π₂ΠBG, A) with the class ↦ id; U(1) instance) and 189
    (π₁(ℝP³) ≅ ℤ/2; with the cited shape, π₁(ʃSO(3)) ≅ ℤ/2 and E ≅ ℤ/2 at SO(3)).
43. **Step 6 of 3 December (Ŝ(A[1]) and coderivations):** cards 190 (the Koszul-signed S_m
    action on A^{⊗m}, the SDR on A^{⊗m}, Sym^m and Π_m Sym^m, and the filtered HPL on Ŝ(A[1]))
    and 191 (∂_m a coderivation and K_m a coalgebra homotopy of the tensor coalgebra;
    K∂K = K − K²∂; P2's symmetrized K̂ is not a one-sided coalgebra homotopy on Sym²).
44. **Step 7 of 3 December (cubical identities against a printed source):** card 192 (every
    relation of Grandis–Mauri (5), (16) for the concrete faces, degeneracies and connections; P2's
    precubical identity as (5) dualized; presheaves on `BoxP` as `Precubical`s; one printed case
    of (16) is a misprint in the source, refuted and corrected).

The files of each stage:

### Stage 1: the directed bordism category Bord^dir_1 (P3 §5)

| File | Content |
|---|---|
| `SRFormal/Bord/Basic.lean`, `Monoidal.lean` | Definition 5.1 (skeletal), symmetric monoidal structure |
| `SRFormal/Bord/Theorems.lean` | Theorems 1, 2, 3, 5 |
| `SRFormal/Free/*.lean` | Theorem 4 (freeness): existence, uniqueness, and the equivalence `StrongSymFun C ≌ EndoPair C` |
| `SRFormal/Bord/Wreath.lean` | Stage 11: End(x^{⊗n}) ≅ ℕ ≀ Sₙ, the decomposition through freeness (card 101) |

### Stage 1b, part A: syntax, closed curves, dagger

| File | Content |
|---|---|
| `SRFormal/Bord/Syntax.lean` | The syntax category 𝒟 and the monoidal equivalence 𝒟 ≃ End(x) (P3 Prop 5.3(i)) |
| `SRFormal/Bord/ClosedCurves.lean` | No closed causal curves (P3 Cor 5.5(ii)) |
| `SRFormal/Bord/Dagger.lean` | The dagger exists, and every dagger fixes f (the combinatorial content of P3 Cor 5.5(iv)) |

### Stage 1b, part B: the generative functor and its input

| File | Content |
|---|---|
| `SRFormal/Free/TensorPow.lean` | Tensor powers `X^{⊗n}` and their comparison maps in any monoidal category |
| `SRFormal/Generative/Lambda.lean` | B1: Λ : 𝒟 ⥤ V, strong monoidal, unique given Λ(1) ≅ D |
| `SRFormal/Generative/Step.lean` | B2: step specifications and their Yoneda reading |
| `SRFormal/Generative/Runs.lean` | B3: runs, indices (composition ↦ concatenation), lengths (composition ↦ ⊗ in 𝒟) |
| `SRFormal/Generative/Classifier.lean` | B4: classifier of a word, laxator is an iso, active classifier, compatible steps, validity |

### Stage 2: the tower and the lax evaluation

| File | Content |
|---|---|
| `SRFormal/Tower/TowerMaps.lean` | C1: tower maps `active l ⟶ active k`, the strict functor `ℕᵒᵖ ⥤ V`, and the tower map as product projection |
| `SRFormal/Tower/Slices.lean` | C2: slices `Over (active k)`, composition ⊣ pullback, composition isos and their coherence (composition side), iterated slice |
| `SRFormal/Tower/LaxEvaluation.lean` | C3: external product, associativity/unit isos, the monoidal total category (pentagon, triangle), not essentially surjective in `Type` |

### Stage 3: U(1) on the pass graph C_N (P1 §4, P2 §6.2–6.3)

| File | Content |
|---|---|
| `SRFormal/U1/PassGraph.lean` | Incidence matrix d, Δ₀ = dᵀd = 2I − Adj, Δ₁ = d dᵀ |
| `SRFormal/U1/Hodge.lean` | ker d, ker dᵀ, b₀ = b₁ = 1, Hodge decomposition, harmonic projection |
| `SRFormal/U1/Spectrum.lean` | Fourier modes ψ_k, eigenvalues 4 sin²(πk/N), orthonormality, full spectrum, continuum limit |
| `SRFormal/U1/Action.lean` | DEC action, vanishing cross term, S[A⁽ⁿ⁾] = 2π²n²/N |
| `SRFormal/U1/Gauge.lean` | Background field, holonomy, lifted gauge group and winding, P2 Props 6.10–6.12, Thm 6.13, Cor 6.14, pairing (i) |
| `SRFormal/U1/Constructive.lean` | Computable winding with `#eval` examples (P3 Thm 4.9 at U(1)) |
| `SRFormal/U1/Circle.lean` | π₁(U(1)) ≅ ℤ by the winding number (Mathlib), in encode–decode form |
| `SRFormal/U1/FlatHolonomy.lean` | Stage 11: H¹(C_N; ℝ) ≅ ℝ, H¹(C_N; ℤ) ≅ ℤ, J(C_N) ≅ ℝ/ℤ ≅ U(1), H¹(ℝ) ≅ ℋ¹, H² = 0 (card 102) |

### Stage 4: the free BV complex and its SDRs (P2 §6.1–6.6)

| File | Content |
|---|---|
| `SRFormal/SDR/Basic.lean` | The SDR structure (SDR1–SDR3) and gradings |
| `SRFormal/SDR/Green.lean` | Green's operators for any T : X → Y and their commutation with T |
| `SRFormal/SDR/TwoTerm.lean` | Two-term retracts: the un-doubled and doubled SDRs, gradings, cohomology, Q^GF, the Hamiltonian, linearity |
| `SRFormal/SDR/Graph.lean` | Finite directed graphs: d, d*, Δ, ℋ, Ω⁰_red, G₀, G₁, curvature, the Hodge retract, C_N |
| `SRFormal/SDR/Forward.lean` | The forward propagator on C_N: SDRs, causality, the background field |

### Stage 5: the HPL and the pass chain (P2 §2.3, §6.6–6.8, P1 Prop 2.5)

| File | Content |
|---|---|
| `SRFormal/HPL/Lemma.lean` | The HPL with (id + δK)⁻¹; the nilpotent series form |
| `SRFormal/HPL/Filtration.lean` | V⟦κ⟧ as sequences, F^m, κ, the filtered HPL and its series |
| `SRFormal/HPL/PassChain.lean` | T_a, O_n, increments, convergence (i)–(v), the pass action, the linear chain |
| `SRFormal/HPL/Ell2.lean` | The leading coefficient of each pass from ℓ₂ alone |
| `SRFormal/HPL/AllOrders.lean` | δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) for brackets of every arity; the pass filtration for it (Step 10a) |
| `SRFormal/HPL/Automaton.lean` | The automaton Bord^dir_1 ⥤ Type with Z(f) = T_a |
| `SRFormal/HPL/Causality.lean` | Pass n finishes edge n; the forward propagator |
| `SRFormal/HPL/Dictionary.lean` | ι_int, π_int, the pushforward, the iteration content of SR = HPL |
| `SRFormal/HPL/Tensor.lean` | K ↦ K∂K; tensor products and tensor powers of signed SDRs |
| `SRFormal/HPL/SymLift.lean` | The symmetrization step: conjugating an SDR by retractions; averaging over a finite group (Step 10a) |
| `SRFormal/HPL/MaurerCartan.lean` | The limit of the pass chain and the Maurer–Cartan equation, both directions (Step 1 of 3 December) |
| `SRFormal/HPL/NoKK.lean` | The perturbed retract without K² = 0: p_δ i_δ = 1 + p𝒜K²𝒜i and a counterexample (Step 1 of 3 December) |
| `SRFormal/HPL/HEData.lean` | The perturbation lemma without (SDR1), side conditions or K² = 0: chain maps, (∂_B^δ)² = 0, (SDR2) (wording check after Step 7 of 3 December) |
| `SRFormal/HPL/TensorPow.lean` | The m-fold tensor power: ∂_m, K_m, the SDR on A^{⊗m} by telescoping (Step 6 of 3 December) |
| `SRFormal/HPL/Koszul.lean` | Koszul signs and the sign-twisted S_m action on A^{⊗m}; equivariance of ∂_m and f^{⊗m} (Step 6 of 3 December) |
| `SRFormal/HPL/SymHat.lean` | The SDR on Sym^m and on Ŝ(A[1]) = Π_m Sym^m; the filtered HPL on it (Step 6 of 3 December) |
| `SRFormal/HDA/CubicalIdentities.lean` | Grandis–Mauri's cocubical relations (5), (16) for the concrete maps; P2's precubical identity; presheaves on `BoxP` as `Precubical` (Step 7 of 3 December) |
| `SRFormal/HPL/CoalgHomotopy.lean` | Coderivations and coalgebra homotopies on the tensor coalgebra; K∂K; P2's K̂ on Sym² (Step 6 of 3 December) |

### Stage 6: Spectral Realization on classes (P1 §3.3, P3 Lem roundtrip)

| File | Content |
|---|---|
| `SRFormal/Classes/Basic.lean` | The class-level hexagon, Synthesis maps, Thms unit, counit, coreflection, the total space, Def_h, the section torsor |
| `SRFormal/Classes/U1.lean` | The U(1) instance at X = C_N |
| `SRFormal/Classes/Roundtrip.lean` | The roundtrip on classes |
| `SRFormal/Classes/Explicit.lean` | P1 Thm 3.3(i), finitely generated case: the splitting on cyclic generators by division in J, additive Synthesis maps, the explicit curvature-corrected Synthesis map, the torsion example (card 183) |

### Stage 7: the causal factorization algebra and the HDA (P2 §3–§5)

| File | Content |
|---|---|
| `SRFormal/CFA/Domain.lean` | The causal domain, no spacelike separation, causal covers, finite causal covers |
| `SRFormal/CFA/Algebra.lean` | F(I) = k[G], ι, ν; unit, associativity, local constancy, commutativity, the E₁ content |
| `SRFormal/CFA/Factorization.lean` | P2 Def FA: the Čech complex on the causal interval site, the local-to-global axiom, finite covers (Step 10a) |
| `SRFormal/CFA/LocalToGlobal.lean` | Locally constant prefactorization algebras are factorization algebras; the discrete model (Step 10a) |
| `SRFormal/HDA/Precubical.lean` | Precubical sets, pass graphs, C_N, the tensor product, cubical chains, ∂² = 0 |
| `SRFormal/HDA/Brackets.lean` | Cochains in degrees 0–2, the Serre-diagonal cup, ℓ₁, ℓ₂, Thm "The brackets" (i)–(iii) |
| `SRFormal/HDA/BCH.lean` | Truncated exp/log, the plaquette formula, flatness, curvature, interaction vertices, abelian sector |
