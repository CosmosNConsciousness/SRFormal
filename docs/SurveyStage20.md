# Survey, Stage 20: Grassmann-odd ghosts, and upstreaming (no code)

*Stage 20 brief:* "Stage 20, survey only, two parts, then stop for review:
A. Grassmann-odd ghosts (item 11). What Mathlib has (ExteriorAlgebra, graded and super algebras,
graded derivations), what's missing for P2's BV complex on C_N with 𝔤 (odd ghosts and antifields,
the antibracket, the BV Laplacian if needed), and a milestone plan whose end state proves P2's
master equation ⇔ Q_BV² = 0 and the L∞ relations on C_N as content, replacing card 42's
restatement. Estimate per milestone.
B. Upstreaming (item 7), survey only, submit nothing. For each candidate (EM recognition, the H-map
lemma, Myers Thm 2.4.2, Shulman Thm 9.17/9.2, the HPL), name the target library, what it would
take to meet that library's style and review norms, and quote each library's current policy on
AI-assisted contributions with a link. The author decides whether to submit."

Sources checked on 2026-11-26:
- Mathlib: the pinned version in `lake-manifest.json` (`v4.36.0`);
- agda/cubical: `master` at 8f0a71b (2026-11-19);
- agda-unimath: `master` at c0022bf (2026-11-16);
- the policy pages linked in Part B.

Nothing was submitted anywhere.

---

## Part A. Grassmann-odd ghosts (Deferred item 11)

### A1. What P2 states

The targets, quoted from P2.

**§6.6, sec:antibracket, Prop "Q_BV is Hamiltonian".**
- *Statement:* "Consequently $\{S_{BV},S_{BV}\}=0$ (the classical master equation), equivalent to
  Proposition~\ref{prop:nilpotent}."
- *Proof:* "The equivalence of $Q_{BV}^2=0$ with the classical master equation for a quadratic
  $S_{BV}$ generating $Q_{BV}$ is standard BV formalism (see e.g.\ \cite{Cattaneo2026}, \S 2)."

**The pairing.** "$\langle\!\langle -, - \rangle\!\rangle(A,A^\ddagger):=\langle A,A^\ddagger\rangle$,
$\langle\!\langle -, - \rangle\!\rangle(c,c^\ddagger):=-\langle c,c^\ddagger\rangle$, all other
pairings zero; the sign on the ghost pair is the one for which the master action below generates
$Q_{BV}$ exactly."

**The complex**, eq. (bv-complex): "$A_{\mathcal G}^{BV} := \Om^0_{\mathrm{red}}$ ($c$, deg $-1$)
$\oplus\ \Om^1$ ($A$, deg $0$) $\oplus\ \Om^1$ ($A^\ddagger$, deg $1$) $\oplus\
\Om^0_{\mathrm{red}}$ ($c^\ddagger$, deg $2$)".

As coordinate functions, the ghost numbers and parities are:

| Coordinate | Ghost number | Parity |
|---|---|---|
| c | +1 | odd |
| A | 0 | even |
| A‡ | −1 | odd |
| c‡ | −2 | even |

**The L∞ structure (§sec:sdr-lift).**
- "An $L_\infty$-structure on $A$ with brackets $\{\ell_{k}\}$ is exactly a degree $+1$
  coderivation $D$ of $\hat S(A[1])$ with $D^{2}=0$".
- "for $\mathfrak{g}$-valued fields it is the cyclic $L_\infty$-structure of the BV master action of
  lattice gauge theory on the causal base, whose restriction to the field sector
  $\Omega^0_{\mathrm{red}}\otimes\mathfrak{g}\oplus\Omega^1\otimes\mathfrak{g}$ is the restriction
  of the brackets of Theorem~\ref{thm:brackets} along the inclusion of the worldline $C_N$ into the
  HDA".

The author's Stage 16 decision fixes which ℓ_k are meant: the vertices come from the
BCH/Bernoulli series of lattice gauge transformations (cards 133, 136).

**Why card 42 is a restatement now.** In card 42's even model, {S, S} = 0 holds for every S
(Stage 17 audit). With odd c and A‡, {S, S} is not identically zero. A non-vacuity witness, for
instance a ghost term built from a non-Jacobi bracket, gives {S, S} ≠ 0. So the master equation
becomes a real condition.

### A2. What Mathlib has

All of these are in the pinned Mathlib and were checked by reading the files.

| Need | Mathlib | What it gives |
|---|---|---|
| odd generators | `ExteriorAlgebra R M` (`LinearAlgebra/ExteriorAlgebra/Basic.lean`) | `ι_sq_zero` (ι m · ι m = 0), `ι_add_mul_swap` (anticommutation), `ιMulti`, `ιMulti_mul_ιMulti_anticomm` (the sign (−1)^{ij} between homogeneous products), the universal property `lift` |
| grading | `ExteriorAlgebra.gradedAlgebra` (`…/ExteriorAlgebra/Grading.lean`): ℕ-graded; `CliffordAlgebra.gradedAlgebra`: ℤ/2-graded ("superalgebra") | homogeneous pieces `⋀[R]^n M` |
| odd derivations ∂/∂θ | `CliffordAlgebra.contractLeft` (`…/CliffordAlgebra/Contraction.lean`), which at Q = 0 is the interior product on the exterior algebra | `contractLeft_ι_mul`: d⌋(ι a · b) = d(a) b − ι a · (d⌋b), the odd Leibniz rule on generators; `contractLeft_contractLeft`: d⌋d⌋ = 0; `contractLeft_comm`: d⌋d'⌋ = −d'⌋d⌋ |
| super tensor products | `GradedTensorProduct` (`LinearAlgebra/TensorProduct/Graded/Internal.lean`), with the Koszul sign; `ExteriorAlgebra` of a product ≅ graded tensor product (`…/ExteriorAlgebra/Product.lean`) | combining odd sectors |
| even variables | `MvPolynomial` with `pderiv`; `MvPowerSeries` with `MvPowerSeries.pderiv` as a `Derivation` (`RingTheory/MvPowerSeries/Derivative.lean`), and substitution `MvPowerSeries.subst` / `HasSubst` (`…/Substitution.lean`) | functions of A; a coordinate change A ↦ e^A − 1 |
| graded Lie algebras | `GradedLieAlgebra`, `SetLike.GradedBracket` (`Algebra/Lie/Graded.lean`) | a bracket respecting a grading. These are ordinary Lie algebras, not super Lie algebras: there is no Koszul sign in antisymmetry or Jacobi |
| Lie algebras, cochains | `LieAlgebra`, `LieDerivation`, and low-degree cochains `LieAlgebra.d₁₂`, `d₂₃` (`Algebra/Lie/Cochain.lean`) | 𝔤, its Jacobi identity. The full Chevalley–Eilenberg complex is a TODO there |
| repository | cards 133, 136 (the gauge generator as the Bernoulli series in ad_A), card 37 (Q_BV² = 0), card 42 (`hamiltonian_SBV`) | the content to be lifted |

### A3. What is missing

None of the following was found in the pinned Mathlib. I searched for "superderivation", "Lie
superalgebra", "odd derivation", "graded derivation", "Gerstenhaber", "Batalin", "L∞", "strongly
homotopy" and read the relevant files.

1. **A supercommutative function algebra on a finite-dimensional graded space.** Even variables
   (A, c‡) are needed as polynomials or power series, odd ones (c, A‡) as exterior generators,
   with the ℤ ghost-number grading and parity = ghost number mod 2. Mathlib has the pieces (A2)
   but not their assembly, nor the general sign rule x y = (−1)^{|x||y|} y x for homogeneous
   elements of such an assembly.
2. **Superderivations:** linear maps of parity p with D(xy) = (Dx) y + (−1)^{p|x|} x (Dy). Also:
   - their super-commutator, again a superderivation;
   - an even derivation extended to the tensor product, and `contractLeft` as an odd one;
   - an extension lemma: a derivation determined by its values on the coordinates. For power
     series this needs the form D = Σ fᵢ ∂ᵢ, since an abstract derivation of `MvPowerSeries` is
     not determined by the generators without continuity.

   Mathlib's `Derivation` is even only.
3. **The odd Poisson bracket (antibracket)** from a pairing of fields with antifields. It needs:
   - graded antisymmetry;
   - the graded Jacobi identity;
   - the Leibniz rule;
   - Q_S := {S, −} as an odd derivation, and Q_S² = ½ Q_{{S,S}};
   - a Casimir lemma: in characteristic 0, {T, −} = 0 forces T to be constant. With it, for S of
     ghost number 0, {S, S} = 0 ⇔ Q_S² = 0.
4. **A chain rule for `MvPowerSeries.subst`.** Mathlib has the univariate
   `PowerSeries.derivative_subst` only. This is needed to move the master equation between the
   coordinates a = U − 1, where the gauge action is polynomial, and A, where it is the Bernoulli
   series of card 136.
5. **L∞ algebras.** Mathlib has no definition, neither as a coderivation D on Ŝ(A[1]) with D² = 0
   (P2's definition) nor as brackets with unshuffle relations. In finite dimensions, D is dual to
   a degree-1 derivation Q of the completed functions with Q² = 0 and Q(0) = 0. That dual form
   needs only items 1–2.
6. **The BV Laplacian Δ_BV.** *Not needed* for either target. Both are classical: P2 says "The
   statements below concern the classical part". Δ_BV can be defined algebraically, as
   Σ ± ∂²/∂φ∂φ‡, if wanted (optional milestone M7). The quantum BV pushforward stays out of reach,
   because Berezin integration is missing.

### A4. A flag before the non-abelian milestone

**P2 §sec:sdr-lift, the sentence quoted in A1 ("whose restriction to the field sector
$\Omega^0_{\mathrm{red}}\otimes\mathfrak{g}\oplus\Omega^1\otimes\mathfrak{g}$ …").**

For non-abelian 𝔤, the reduced ghosts Ω⁰_red ⊗ 𝔤 are not closed under the ghost bracket. P2
defines Ω⁰_red as "the orthogonal complement of the constants", that is, Σ_v f(v) = 0. On C_N with
N ≥ 3:
- take f = (X, −X, 0, …) and g = (Y, 0, −Y, …), both reduced;
- the pointwise bracket [f, g] = ([X, Y], 0, …, 0) has sum [X, Y] ≠ 0, so it is not reduced.

So the lattice master action, whose ghost term is ½⟨c‡, [c, c]⟩, does not restrict to reduced
ghosts. Projecting [c, c] back onto Ω⁰_red breaks the Jacobi identity in general. The reason is
that constant gauge parameters act non-trivially (by conjugation) when 𝔤 is non-abelian.

Two choices are well-defined:
- **based ghosts** c(v₀) = 0. These are closed under the pointwise bracket, and P2 already uses
  them for the forward propagator: "take the ghosts based at $v_0$, $c(v_0)=0$";
- **all of Ω⁰ ⊗ 𝔤.**

At U(1) the sentence is unaffected. M4 needs the author's choice. I recommend based ghosts, since
they match P2's propagator and card 41.

### A5. Milestone plan

Every milestone ends in class (a) cards with non-vacuity notes, under the usual checks. The ground
field is ℚ, as in cards 133 and 136, or any field of characteristic 0.

| Milestone | Content | Ends with | Estimate |
|---|---|---|---|
| **M1** super functions and superderivations | 𝒪 := R ⊗[ℚ] Λ_ℚ(V_odd), with R = `MvPolynomial` or `MvPowerSeries` in the even coordinates. It needs: the ghost-number grading by weights; the Koszul sign rule for homogeneous elements (from `ιMulti_mul_ιMulti_anticomm`); a `SuperDerivation` structure; ∂/∂x (pderiv ⊗ id) and ∂/∂θ (id ⊗ `contractLeft`); super-commutators; vector fields Σ fᵢ ∂ᵢ and their evaluation on coordinates | the sign rule; [D, D'] is a superderivation; ∂/∂θᵢ ∂/∂θⱼ = −∂/∂θⱼ ∂/∂θᵢ; Q² = ½[Q, Q] is an even derivation for odd Q | 1.5 weeks |
| **M2** antibracket and master equation | {F, G} from a field–antifield pairing (P2's sign on the ghost pair as a parameter). It needs: graded antisymmetry, the graded Jacobi identity, Leibniz, Q_S = {S, −}, Q_S² = ½ Q_{{S,S}}, and the Casimir lemma | **{S, S} = 0 ⇔ Q_S² = 0** for every S of ghost number 0, together with an S where {S, S} ≠ 0 | 1 week |
| **M3** P2's abelian statement on C_N, replacing card 42 | S_BV = ⟨A‡, dc⟩ with odd c and A‡. Check P2's four formulas literally: sc = 0, sA = dc, sA‡ = 0, sc‡ = d*A‡ with P2's sign. Then show Q_S on linear coordinates is Q_BV, and that Q_S² = 0 ⇔ Q_BV² = 0, since an even derivation is determined on generators | P2 Prop prop:hamiltonian's "equivalent to Proposition~\ref{prop:nilpotent}" as content. Card 42's `master_equation` stays in the history as (c) and the new card is counted. If a sign in P2's formulas fails in the odd model, that sentence is flagged and the item stops | 3–4 days |
| **M4** the non-abelian lattice master action on C_N | 𝔤 a matrix Lie algebra (the setting of cards 133 and 136; covers u(n), su(n), so(n)), with ghosts as decided in A4. S = Σ_e ⟨A‡_e, gen_e(A, c)⟩ + ½ Σ_v ⟨c‡_v, [c_v, c_v]⟩. Route: in the coordinates a = U − 1 the action c_s(1 + a) − (1 + a)c_t is polynomial, and {S, S} = 0 follows from associativity and Jacobi. Transport to A by a = e^A − 1 (`subst`, with the multivariate chain rule, A3 item 4) and card 136's `gauge_generator_bernoulli` | {S, S} = 0 for the Bernoulli-series action, with the non-vacuity witness that a wrong cubic coefficient (card 133) breaks it | 2 weeks (of which the chain rule is about 4 days) |
| **M5** the L∞ relations on C_N | The ℓ_k as Taylor coefficients of Q_S at 0, as graded-symmetric multilinear maps on A^BV ⊗ 𝔤. Prove: (i) the relations in P2's own form, D² = 0, stated dually as Q_S² = 0 from M2 and M4; (ii) the explicit low-arity relations ℓ₁² = 0, ℓ₁ a derivation of ℓ₂, and the homotopy Jacobi identity Jac(ℓ₂) = ±(ℓ₁ℓ₃ + ℓ₃(ℓ₁ ⊗ 1 ⊗ 1)) on (A, c, c); (iii) cyclicity of ℓ_k with respect to the pairing; (iv) the field sector equals cards 133 and 136, with P2's normalization δ = Σ ϰ^{k−1} ℓ_k (card 133, difference 3) | the L∞ relations as content. Item (ii) on 1-cochain × 0-cochain × 0-cochain arguments explains P2 Thm "The brackets" (iii), "its value on an edge is $\tfrac14\,\alpha\,(d_\square f)(d_\square g)\otimes[[Y,Z],X]$", as an ℓ₁ℓ₃ term | 1–1.5 weeks |
| **M6** docs | cards, Audit, PaperMap (the two out-of-reach rows "the L∞-relations" and "master equation ⇔ Q_BV² = 0" become counted), blueprint | — | 2 days |
| *M7 (optional)* Δ_BV | the algebraic Δ_BV; Δ² = 0; Δ S for the lattice action. In A-coordinates this is non-zero without the Haar density, which is a real statement | only if the author wants the quantum side started. The quantum BV pushforward stays out of reach | 3–4 days |

**Total:** M1–M6 is about 6–7.5 weeks.
- The Stage 17 estimate of 3–4 weeks covered M1–M3, the abelian master equation. That matches
  the 3–3.5 weeks here.
- M4 and M5 are the non-abelian additions.
- **Stop points:** M3 alone already replaces card 42, and M2–M3 are useful without M4–M5.

**Risks.**
- **Sign conventions.** P2 fixes the ghost-pair sign so that the action "generates $Q_{BV}$
  exactly". M3 tests this in the odd model rather than assuming it.
- **Power series.** M4 needs the A-coordinates as formal power series. This is why it goes
  through the polynomial a-coordinates and a chain rule, not a direct computation.
- **The explicit unshuffle form of the L∞ relations at all arities.** Koszul signs over all
  unshuffles are not proposed; M5 (i) states them in P2's D² = 0 form. If wanted, that form adds
  about 1–2 weeks.

---

## Part B. Upstreaming (Deferred item 7)

Survey only; nothing was submitted.

### B1. AI-assisted contributions: each library's current policy

**Mathlib** (leanprover-community). Source:
<https://leanprover-community.github.io/contribute/index.html#use-of-ai>. This is the "Use of AI"
section of `templates/contribute/index.md` on the `lean4` branch of
`leanprover-community/leanprover-community.github.io`, read on 2026-11-26. Verbatim excerpts:

> "Using an LLM when writing comments on GitHub or Zulip is not allowed: use your own words."

> "Mathlib intentionally has very high standards (on generality, integration with the remaining
> library and maintainability, including code style). As of mid-2026, code written by an AI
> without the supervision of a Lean subject expert fails to meet that bar by a large margin.
> Members of the review team will summarily close without comment any low quality PR produced
> using LLMs, especially if the author has made little effort to directly engage in the community
> in a discussion about its merits before opening the PR."

> "If you use artificial intelligence (such as, by using GitHub's copilot mode, asking an LLM like
> ChatGPT or using an agent like Codex, Claude, Gemini, or even Lean-dedicated agents like
> Aristotle), you must explain this in the PR description. Explain which tool(s) you used and how
> you used it. […] If your PR contains a substantial amount of LLM-generated code, add the
> `LLM-generated` label by adding the comment `LLM-generated`."

> "It is essential that you understand all the content written by an AI. This includes
> understanding any design decisions made for the formalization and being able to justify each
> decision to reviewers without the use of an AI. If you don't, it is likely that the PR actually
> has negative value to the community."

**agda/cubical.** No written policy was found. `CONTRIBUTING.md`
(<https://github.com/agda/cubical/blob/master/CONTRIBUTING.md>, at 8f0a71b) and `README.md` say
nothing on AI or LLM use. The nearest discussion is in the Agda *compiler* repository, not
agda/cubical: agda/agda PR #8456, "Blanket ban on LLM-generated contributions"
(<https://github.com/agda/agda/pull/8456>). It is closed and not merged, and its conversation was
locked on 2026-03-18. As fetched on 2026-11-26:
- the proposal was "I propose that we add a `CONTRIBUTING.md` pointing out that LLM-generated
  contributions are categorically disqualified";
- an Agda team member replied "we are not convinced that a blanket ban on LLM usage is the best
  solution."

No adopted policy text was found.

**agda-unimath.** No adopted policy was found.
- `CONTRIBUTING.md` (<https://github.com/UniMath/agda-unimath/blob/master/CONTRIBUTING.md>, at
  c0022bf) and `docs/` say nothing on AI.
- An open issue by a maintainer proposes one: issue #1959, "Some initial thoughts regarding
  autoformalization policies for agda-unimath"
  (<https://github.com/UniMath/agda-unimath/issues/1959>), opened 2026-05-15. Its proposals, as
  fetched on 2026-11-26:
  - "Any auto-formalization intended for the agda-unimath library must be preapproved by the
    maintainers";
  - "We will be less likely to accept autoformalized code from first-time contributors";
  - "We reserve the right to reject any contributions with undisclosed changes made with
    generative technologies";
  - with the caveat "I emphasize that these are suggestions."

**What this means for SRFormal.** Every candidate below was written by an AI agent.
- **Mathlib:** its policy requires disclosure, the `LLM-generated` label, comments in the
  submitter's own words, and a submitter who can "justify each decision to reviewers without the
  use of an AI". A Mathlib submission therefore needs a Lean-literate co-author who takes
  ownership of the code and the review conversation. Without one, the policy says the PR is
  likely to be closed.
- **The Agda libraries:** neither has a rule yet, but agda-unimath's proposal would require
  preapproval. In both cases, ask the maintainers first (an issue or the library's chat), with
  full disclosure, before opening any PR.

### B2. The candidates

| Candidate (SRFormal source) | Target library | Already upstream? | What it would take | Size |
|---|---|---|---|---|
| **EM recognition**: a pointed (n−1)-connected n-truncated type with π_n ≅ G is K(G, n) (`agda/SRFormal/EMRecognition.agda`, 203 lines, cards 95–96) | **agda/cubical**, `Cubical.Homotopy.EilenbergMacLane` | not found: `EilenbergMacLane/Properties.agda` has connectivity and truncation of EM, not recognition. agda-unimath *defines* EM spaces by this property (`is-eilenberg-mac-lane-space-Group`) and has no uniqueness theorem; there it would be "uniqueness of EM spaces" | CONTRIBUTING.md and NAMING.md: informative names, and the library's `isConnected` in place of the local `Conn`; `private variable` universe levels; maximal universe polymorphism (the file is at `ℓ`, fine); helpers in `where` or `private`; a source reference at the top; lines under 100 characters; `make` on `Cubical/README.agda`; a small self-contained PR. For agda-unimath: a port to `--without-K` and literate `.lagda.md` with 80-character lines and its naming conventions | small (agda/cubical), medium (agda-unimath) |
| **The H-map lemma**: pointed maps K(G,1) → B into a 1-type are homomorphisms and H-maps; pointed self-maps of K(ℤ,2) ≃ ℤ (`agda/SRFormal/EMMaps.agda`, 209 lines, cards 124, 130) | **agda/cubical** | partly: `Cubical/Cohomology/EilenbergMacLane/` classifies some maps between EM spaces (e.g. `RPinf.agda`, `EM∙ ℤ/2 1 →∙ …`), and `→∙EMPath` exists. The overlap must be checked line by line before any PR | as above; reuse the library's `EM` and `→∙` API rather than local `K₁`, `K₂` | small |
| **Myers Thm 2.4.2**, the modal fracture hexagon for crisp higher groups (`Cohesion/Hexagon.agda` 401 lines, with `FlatFib`, `GoodFib`, `Deloop`; cards 110, 115) | **agda-unimath**, `modal-type-theory`, which already has crisp types, ♭, ♯ and the ♭ ⊣ ♯ adjunction under `--cohesion --flat-split`. agda/cubical has no `--cohesion` modules | not found | a port from Cubical to agda-unimath's book-HoTT style (identity types, its `foundation` library), and ʃ as a localization (its `orthogonal-factorization-systems` has localizations at maps and null types). Also its file conventions, `make pre-commit`, naming (kebab-case), and an entry in `CONTRIBUTORS.toml`. Issue #1959 suggests asking for preapproval first | large (3–5 weeks) |
| **Shulman Thm 9.2**: the coequalizer of a free ℤ-action on a set is a set (`Cohesion/CoeqSet.agda`, 150 lines, card 106) | **agda/cubical** (`Cubical.HITs`), or agda-unimath (`group-theory`, which has free concrete group actions and orbits) | not found in either as stated | plain HoTT, no cohesion: rename, generalize the universe, cite [Sh] §9 | small |
| **Shulman Thm 9.17**: ʃ(R/ℤ) ≃ S¹, and ʃBU(1) ≃∙ K(ℤ,2) (`Cohesion/ShapeCircle.agda`, `ShapeCover.agda`, `ShapeBU1.agda`, `CircleU1.agda`; cards 106, 108) | **agda-unimath** (for the same reason as Myers) | not found | as for Myers. The real-cohesion axioms enter as module parameters here; agda-unimath states its modal axioms as postulates in `modal-type-theory` (e.g. `sharp-modality`), so the axiom style must be agreed with the maintainers | medium–large |
| **The HPL** for strong deformation retracts (`SRFormal/HPL/Lemma.lean`, `SRFormal/SDR/Basic.lean`; cards 32, 44) | **Mathlib**, `Mathlib/Algebra/Homology/` | no homological perturbation lemma (card 44's Mathlib check, re-checked) | Restate on `HomologicalComplex` with Mathlib's `Homotopy` and `HomotopyEquiv`, in a preadditive or linear category (or at least `ModuleCat`), not on a single module with linear maps. Mathlib's style guide and naming conventions, module docstrings, `#lint`. A Zulip discussion of fit before the PR (the contribute page asks "whether the material you want to contribute is a good fit"), then small dependent PRs: SDR data, side conditions, the lemma. The AI policy (B1) applies in full | refactor 2–4 weeks; review elapsed time likely longer |

### B3. Recommendation (for the author's decision)

- **If anything goes upstream first:** EM recognition and Shulman Thm 9.2 to agda/cubical. They
  are small, self-contained, need no cohesion, and fit the library's existing directories. Ask
  the maintainers first, with full disclosure that the code was AI-written.
- **The H-map lemma** only after the overlap check against `Cubical.Cohomology.EilenbergMacLane`.
- **Myers and Shulman 9.17** are ports, not submissions. They wait for agda-unimath's AI policy
  (issue #1959) and need a maintainer's preapproval.
- **The HPL** to Mathlib only with a Lean-literate co-author who owns the PR, as Mathlib's policy
  requires.

---

## Summary for review

- **A.** Mathlib has exterior algebras, ℤ/2 gradings, interior products (odd derivations on
  generators), graded tensor products, and power-series derivatives and substitution. It lacks
  supercommutative function algebras, superderivations, the antibracket, L∞ algebras and the
  multivariate chain rule.
- **The plan:**
  - M1 super functions (1.5 weeks);
  - M2 antibracket and master equation ⇔ Q² = 0 (1 week);
  - M3 replace card 42 (3–4 days);
  - M4 the non-abelian lattice master action (2 weeks);
  - M5 the L∞ relations on C_N (1–1.5 weeks);
  - M6 docs (2 days).

  Total 6–7.5 weeks; M3 is a stop point. Δ_BV is not needed.
- **Flag (A4):** P2's reduced ghosts Ω⁰_red ⊗ 𝔤 are not closed under the bracket for non-abelian
  𝔤. M4 needs based ghosts (recommended) or all of Ω⁰ ⊗ 𝔤.
- **B.**
  - Mathlib's policy (quoted) requires disclosure, an `LLM-generated` label, human-written
    comments, and a submitter able to justify every decision without AI.
  - agda/cubical has no written policy.
  - agda-unimath has none adopted; an open maintainer proposal would require preapproval.
  - Candidates, in suggested order: EM recognition and Thm 9.2 (agda/cubical), the H-map lemma
    (after an overlap check), Myers and Thm 9.17 (agda-unimath ports), the HPL (Mathlib, with a
    Lean co-author).
- **Decisions for the author:**
  1. the ghost sector for M4 (A4);
  2. whether M4–M5 follow M3, or stop at M3;
  3. whether to take up any upstreaming, and who would be the human submitter.
