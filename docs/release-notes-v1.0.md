# SRFormal v1.0: P1–P3

> **Superseded draft, kept as a record.** The tag `v1.0` this note was written for was never
> created. The release now being prepared is v1.0, described in
> [`ReleaseNote.md`](ReleaseNote.md); do not paste this note into a release.

Release notes for v1.0. Paste everything below the line into the GitHub release, which has tag
`v1.0` on `main` and the title "SRFormal v1.0: P1–P3". The text is the README's "What is
formalized" section. Its links point to the `v1.0` tag.

---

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

See the PaperMap tables
[P1 §2](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p1--the-generative-functor-runs-classifiers-and-the-tower),
[P1 §4](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p1-4--the-u1-level-on-the-pass-graph-c_n-stage-3) and
[P1 §3.3](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p1-33-and-p3-lem-roundtrip--spectral-realization-on-classes-stage-6).

**P2 — Causal Factorization Algebras.**
- *Hodge theory and large gauge on C_N* (§6.2–6.3), including the exact sequence
  0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1.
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
  - precubical sets and products of pass graphs, and cubical chains with ∂² = 0;
  - the brackets ℓ₁, ℓ₂ and Thm "The brackets" (i)–(iii);
  - the plaquette holonomy to second order, with its flatness, curvature and abelian corollaries.

A table maps the parts of the Main Theorem to the cards that prove them. See the PaperMap tables
[§6.2–6.3](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p2-6263--hodge-theory-and-large-gauge-on-c_n-stage-3),
[§2 and §6.1–6.6](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p2-2-and-6166--the-sdr-and-the-dec-level-bv-complex-stage-4),
[§2.3 and §6.6–6.8](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p2-23-and-6668-p1-prop-25--the-hpl-and-the-pass-chain-stage-5),
[§3–§5](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p2-35--the-causal-factorization-algebra-hdas-and-brackets-stage-7) and
[the Main Theorem](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p2-main-theorem-thmmain-where-its-parts-are-formalized).

**P3 — Causal Topological Quantum Field Theory.**
- *The directed bordism category Bord^dir_1* (§5). It is symmetric monoidal, End(x) ≅ (ℕ, +, 0),
  the causal step f is not invertible, x has no duals, and there are no closed causal curves.
- It is not closed under orientation reversal (Cor 5.5(iv)). The Lean states the combinatorial
  content: a dagger exists, but every dagger fixes f, so none reverses the causal step.
- It is the free symmetric monoidal category on one object with one endomorphism. Evaluation at
  (x, f) is an equivalence of categories.
- *Also from P3*: the Synthesis–Analysis roundtrip on classes, and the computational content of
  Thm 4.9 at U(1) (a computable winding number).

See the PaperMap tables [P3 §5](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p3--causal-topological-quantum-field-theory-5),
[the roundtrip](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p1-33-and-p3-lem-roundtrip--spectral-realization-on-classes-stage-6) and
[Thm 4.9](https://github.com/CosmosNConsciousness/SRFormal/blob/v1.0/docs/PaperMap.md#p3-thm-49-at-u1-stage-3).

**The axiom guarantee.** Every result builds with **no `sorry`** and no new axioms. Each one
depends only on the standard axioms **`propext`, `Classical.choice` and `Quot.sound`**.
`scripts/Axioms.lean` checks this for all **509** results (`lake env lean scripts/Axioms.lean`).
