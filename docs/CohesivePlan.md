# Stage 12 survey: a synthetic cohesive layer

**Status: survey only, no proofs.** This is the plan for formalizing P1–P3's own claims inside
cohesive homotopy type theory, so that the shape corner is ʃU(1) itself rather than the model
K(ℤ,2) used in Stages 8–11. Standard results the papers cite will enter as explicit, cited
hypotheses and will not be proved: Lurie's theorem, cubical Dold–Kan, BV/L∞ and the like.

**Read this first: two sources could not be read.** The plan depends on
- Shulman, *Brouwer's fixed-point theorem in real-cohesive homotopy type theory*
  (arXiv:1509.07584, MSCS 2018), and
- Myers, *Modal fracture of higher groups* (arXiv:2106.15390).

Neither could be read from this session. arxiv.org was added to the environment's allowed hosts,
but the web-fetch tool still fails to resolve it, and a direct download was refused by the
session's permissions. Every statement below that needs those papers is marked **[source
pending]**: theorem numbers, axiom names, Myers' Prop 3.3.6 and Conj 3.3.8. None of these items
is filled in from memory. Everything else was checked here:
- the Agda flag tests (§1), which were run;
- the agda-unimath and DCHoTT-Agda sources, which were read on GitHub;
- P1–P3, which are quoted from `papers/`.

---

## 1. System choice

### 1.1 Agda's `--cohesion` and `--flat-split`: test results

The test files are in [`agda/cohesion-test/`](../agda/cohesion-test). Rerun the table with
`agda/cohesion-test/flagtest.sh` (Agda 2.8.0, agda/cubical v0.9).
- `FlatTest.agda` (19 lines) defines `♭` as a data type with a crisp field, its counit `ε`,
  `♭`-induction and `♭`-functoriality.
- `FlatSplit.agda` defines the comultiplication `δ : (@♭ x : ♭ A) → ♭ (♭ A)`, which matches on a
  crisp argument.

| file | flags | result |
|---|---|---|
| `FlatTest.agda` | `--cohesion` | OK |
| `FlatTest.agda` | `--cohesion --safe` | OK |
| `FlatTest.agda` | `--without-K --cohesion --safe` | OK |
| `FlatTest.agda` | `--cubical --cohesion --safe` | OK |
| `FlatTest.agda` | `--cubical --guardedness --cohesion --safe` | OK |
| `FlatSplit.agda` | `--flat-split` | OK |
| `FlatSplit.agda` | `--without-K --flat-split` | OK |
| `FlatSplit.agda` | `--flat-split --safe` | error: [SafeFlagPragma] |
| `FlatSplit.agda` | `--without-K --flat-split --safe` | error: [SafeFlagPragma] |
| `FlatSplit.agda` | `--cubical --flat-split` | OK |
| `FlatSplit.agda` | `--cubical --flat-split --safe` | error: [SafeFlagPragma] |
| `FlatCubical.agda` | `--cubical --cohesion --safe` | OK |
| `FlatSplitCompute.agda` | `--cubical --flat-split` | OK |
| `CrispParam.agda` | `--cubical --cohesion --safe` | OK |
| `FlatSplitLib.agda` (imports `Cubical.Foundations.Prelude`) | `--cubical --guardedness --cohesion --safe` | OK |
| `FlatSplitLib.agda` | `--cubical --guardedness --flat-split` | error: [SafeFlagPragma] |

Findings:

1. **`--cohesion` is compatible with `--safe`, with `--cubical`, and with the agda/cubical
   library.** It enables crisp (`@♭`) variables. That is enough to define `♭` with its counit and
   its induction into families over `♭ A`.
2. **`--flat-split` is not compatible with `--safe`, in any combination.** It also cannot be used
   in a module that imports any `--safe` module. That rules out the whole agda/cubical library
   (its `.agda-lib` sets `--safe`), and even `Agda.Builtin.Cubical.Path` and
   `Agda.Builtin.Equality`. The error is the same each time: "The --safe mode does not allow
   OPTIONS pragmas --without-K and --flat-split". So `--flat-split` cannot coexist with the
   Stage 8–11 code.
3. **Computation under `--cubical`.** `ε` computes on `transp` and on `hcomp` of `♭ A`: it pushes
   them into the field (`FlatCubical.agda`, checked by `refl`). Under `--cubical --flat-split`,
   `δ` also computes on `transp`, and on an `hcomp` with the empty system
   (`FlatSplitCompute.agda`).

   The documented caveat shows up with a non-empty system. There, the reduct of `δ (hcomp …)`
   mentions the hcomp's interval variable in a crisp position, and Agda rejects it with
   `VariableIsOfUnusableCohesion` ("Variable i is declared Squash so it cannot be used here").
   This was observed while writing the test.
4. **Crisp induction without `--flat-split`.** The missing rule is `♭`-elimination with a crisp
   scrutinee, which gives `δ`, `♭`-idempotence and the crisp-LEM uses. It can be taken as a
   **module parameter** with its computation rule as a path. `CrispParam.agda` does this under
   `--cubical --cohesion --safe` and derives `δ` and its β-rule from it.
5. **Reuse.** A `--cubical --safe --guardedness --cohesion` module imports the Stage 8–11 modules
   (`SRFormal.EMRecognition`, `SRFormal.SphereJ`) and the library's nullification HIT
   (`Cubical.HITs.Nullification`); see `agda/cohesion-test/ReuseCards.agda`. The first check
   took 242 s, because the imports are rechecked under the added flag. After that, the
   interface files are cached.

### 1.2 The two alternatives

| | Option A (recommended): cubical + `--cohesion` + parameters | B: modalities as module parameters / axioms (Cherubini style) | C: agda-unimath style |
|---|---|---|---|
| Base | agda/cubical v0.9, `--cubical --safe --guardedness --cohesion` | book HoTT or cubical; no modal rules | `--without-K --exact-split`, library-wide; modal files add `--cohesion --flat-split` |
| ♭ | data type with a crisp field (as in agda-unimath); crisp induction as a module parameter | not expressible as a plain operation on the universe: ♭ is comonadic and needs crisp variables, which is why Shulman's spatial type theory has them **[source pending]** | data type with a crisp field; crisp induction by `--flat-split` |
| ♯, ʃ, ℑ | module parameters (monadic modalities); ʃ can be *defined* as the nullification HIT at the line | DCHoTT-Agda (`Im.agda`): ℑ is introduced in a `postulate` block under `--without-K`, with `ℑ-induction`, `ℑ-compute-induction` and `ℑ-is-lex`, and without rewrite rules. Its README: "This doesn't really require a modal type theory … since the coreduction is a monadic modality." `Shape.agda` is an unfinished attempt at Shulman's ʃ ("present approach does not work…") | ♯ is postulated (`sharp-modality.lagda.md`: "an axiomatized monadic modality that we postulate as a right adjoint to the flat modality"); there is no ʃ file in `src/modal-type-theory/` |
| `--safe` | yes | yes if parameters; no if postulates | no: `--flat-split` and postulates |
| Stage 8–11 cards | reused directly (tested, §1.1 item 5) | reused only if it is built on agda/cubical; DCHoTT-Agda is a separate book-HoTT library | not reusable: separate library, and `--flat-split` cannot import agda/cubical |

**Recommendation: Option A.** It is the only option that keeps both `--safe` (no postulates) and
the Stage 8–11 cards. It takes from agda-unimath the encoding of ♭ as a crisp data type, and from
Cherubini the monadic modalities (ℑ, and ♯ if needed) as axiomatized modalities. Here they are
module parameters rather than postulates. ʃ is not a parameter: it is the nullification HIT at
the line, which the library already has.

The only rule that is lost is crisp induction, and it enters as a parameter. The cost is that
every module stating a cohesive result is parametrized by the axiom record. That is the same
pattern Stages 8–11 used for the loop spectrum in `Delooping.agda`.

---

## 2. Axioms

Each axiom enters as a field of one record `Cohesion` that every synthetic module takes as a
parameter, so `--safe` holds. Citations without numbers are **[source pending]** (see the note
at the top).

| # | Axiom / rule | Content | Source | How it enters |
|---|---|---|---|---|
| A0 | Crisp variables and ♭ | ♭ A for crisp A; counit ε; ♭-induction into families over ♭A | Shulman 2018, spatial type theory **[§ pending]** | Agda's `--cohesion` (rules, not axioms); `FlatTest.agda` |
| A1 | Crisp ♭-induction | ♭-elimination with a crisp scrutinee, with its β-rule | Shulman 2018 **[thm pending]** | module parameter (`CrispParam.agda`), because `--flat-split` breaks `--safe` |
| A2 | The line | a commutative ring object R (P1 eq. formal-disk: "the smooth line object of the Cahiers topos") | P1 §2.1; Shulman uses the Dedekind reals ℝ **[§ pending]** | module parameter (a type with ring structure); see risk R1 |
| A3 | Real cohesion | a crisp type is discrete (ε : ♭A → A an equivalence) iff it is R-null | Shulman 2018 **[axiom name pending]** | module parameter, as a function on crisp types |
| A4 | ʃ | shape = nullification at R | Shulman 2018 **[def. pending]** | *defined*: `Null` (from `Cubical.HITs.Nullification`) at the family `λ _ → R`; no axiom needed |
| A5 | ♯ (if used) | codiscrete modality, right adjoint to ♭ | Shulman 2018; agda-unimath postulates it | module parameter; not needed for targets (a)–(b) |
| A6 | Infinitesimal disk and ℑ | Kock–Lawvere for R, so that 𝔻 = {ε : R \| ε² = 0} is not a point; the coreduction ℑ | Kock 2006 (P1's citation); Cherubini's axioms for ℑ | module parameters; needed only for P1 §2.1 and Thm 5.1, see R1 |
| A7 | Unity of Opposites, or whichever axiom makes Myers' hexagon available | **[source pending]**: name, statement and number to be quoted from Myers 2021 | Myers 2021 | module parameter |
| H | Cited standard results (Lurie's theorem, cubical Dold–Kan, BV/L∞, relative Hurewicz) | as stated in P2 and P1 | the papers' own citations | module parameters, each with its citation in the card; never proved |

---

## 3. Targets, with estimates

The estimates assume Option A and the axiom record of §2, at the pace of Stages 8–11 (about one
substantial card per day for transcribed proofs).

| Target | Source proof | Estimate | Notes |
|---|---|---|---|
| (a1) ʃ(R/ℤ) ≃ S¹ | Shulman 2018 **[thm pending]**: R → R/ℤ is a ℤ-torsor with discrete fibre, and ʃR is contractible | 4–6 days | needs ℤ to be R-null (from A3), ʃ preserving the torsor, and S¹ as the delooping of ℤ (library). The card would also restate card 99 (S¹ ≃∙ K(ℤ,1)) for ʃ(R/ℤ). |
| (a2) ʃ BU(1) ≃ K(ℤ,2), with U(1) := R/ℤ | **[source pending]**; whether Shulman 2018 or Myers 2021 proves it is to be checked | 1–2 weeks | route: ʃ commutes with B for crisp groups **[source pending]**, then (a1), then EM recognition (card 96, already proved). If ʃB = Bʃ is not in the sources, it is the main new lemma. |
| (b) Re-basing Agda cards 80–103 on ʃU(1) | the cards themselves; transport along (a1) and (a2) | 3–5 days after (a) | the cards stay as they are, and one bridge module restates each result for ʃU(1) and ʃBU(1). Cards 80–82, 85, 86, 91, 99 and 103 use S¹ or K(ℤ,2); cards 83, 87, 89, 95–98 are about general K(E,n) and need no change. Cards 101 and 102 are Lean and are not re-based. |
| (c) The modal fracture hexagon for B^k_∇U(1) | Myers 2021 **[thm pending]** | 4–8 weeks | needs synthetic differential forms and connections (B^k_∇U(1)), and the comparison asked for: Myers' Prop 3.3.6 and Conj 3.3.8 **[source pending, not read]**. The P1 side is in the next table. |
| (d1) P1's hexagon statements | P1 §2.4 (Stable Enhancement), from Schreiber 2013 Prop 4.1.17 | 3–6 weeks after (c) | P1 states the hexagon for a spectrum object in Stab(𝓔_ω) (risk R3). Internal spectra exist in the library (`Cubical.Homotopy.Spectrum`, `Prespectrum`), but fibre = cofibre for spectra does not. |
| (d2) Obstruction cells and LES extraction | P1 Def mech-obs-gen and §2.4.4 | 2–3 weeks | the cell η_q : id ⇒ (c_q)_* c_q^* is internal: pullback, then dependent product along q. P1 applies Γ, "which preserves limits, hence homotopy fibers"; internally this is ♭ on crisp data, which needs ♭ lex **[Shulman thm pending]**. The LES of a fibre sequence is in the library. The intrinsic class E ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) needs ʃB = Bʃ, as in (a2). The general comparison uses "the relative Hurewicz theorem and the universal coefficient theorem", which are not in agda/cubical and enter as H. |
| (d3) Halting | P1 eq. (halting) | 2–3 days after (a2) | card 97 already proves it with the shape as a parameter; (d3) instantiates X := ʃÊ. |
| (d4) The inter-node regulator | P1 Def reg-inter | 1 week | P1: "It is an assignment between levels rather than a morphism in a single topos". So it becomes a meta-level function between the level types, not an internal map. |
| (d5) P3 Cor 4.8 | P3 Cor "Structural Verification of the Tower" | 1–2 weeks after (d2)–(d4) | "At every level" is an external ℕ-indexed telescope of contexts (P1: "Successive levels form a type telescope over 𝓔_dSt"). Each level is card 87 + card 97 at X := ʃÊ_ω. |

Total, if the sources hold no surprises: about 3–5 months for (a)–(d). (a) and (b) take about
3 weeks and give the stated goal, the shape corner being ʃU(1) itself, for every Agda card.

### 3.1 The P1 hexagon entries that a synthetic hexagon must supply

Whether Myers' hexagon differs from the classical one at any of these entries cannot be said yet
**[source pending]**. These are the entries P1 relies on, quoted from P1 §2.4 ("Stable
Enhancement"):

| P1 entry | P1 text | Used in |
|---|---|---|
| Interior squares are pullbacks | "its two interior squares are homotopy pullbacks" | Thms unit, counit, coreflection (Stage 6, as hypotheses) |
| Diagonals are fibre sequences | "its two diagonals are homotopy fiber sequences of the Maurer–Cartan form θ and its dual" | eq. (fibq) |
| Outer sequences are long fibre sequences | "its top and bottom outer sequences are long homotopy fiber sequences" | eq. (fibq), Thm counit |
| eq. (fibq) | "fib(q) ≃ Π_dR Ê_ω, fib(reg^intra) ≃ LeftCorner" | Thm counit, Thm coreflection |
| eq. (left-corner) | "LeftCorner := fib(♭Ê_ω → ΠÊ_ω) ≃ Σ⁻¹ Π♭_dR Ê_ω" | J(X), the flat holonomy |
| ♭ ≃ Π♭ | "Cohesion makes Disc fully faithful, so the unit ♭A → Π♭A is an equivalence" | eq. (left-corner); in real cohesion this follows from A3 |
| eq. (cohesiveequivalence) | 𝓔_ω(X, ♭Ê) ≃ ∞Grpd(ΠX, ΓÊ) | Synthesis; internally (X → ♭E) ≃ (ʃX → ♭E) for crisp E, from A3 |

Once Myers 2021 is readable, each row gets a column: "same in Myers / differs (Prop 3.3.6) /
conjectural (Conj 3.3.8)".

---

## 4. Risks

| # | Risk | Exact P1–P3 sentence | Assessment |
|---|---|---|---|
| R1 | **Real cohesion's line is reduced, so P1's generator collapses.** Shulman's ℝ is the Dedekind reals **[source pending for the exact definition]**. For Dedekind reals, ε² = 0 implies ε = 0, so 𝔻 = {ε ∈ ℝ \| ε² = 0} is a point. | P1 eq. (formal-disk): "𝔻 := {ε ∈ R \| ε² = 0}, where R is the smooth line object of the Cahiers topos of formal smooth loci". P1 §tower says the same about a reduced site: "C^∞(U) is reduced, so that set is {0} and 𝔻 becomes the terminal object. The image of the atom of §gen_func collapses to a point, and with it every construction of this paper that rests on ℑ." | **Looks false in plain real cohesion, by P1's own argument.** 𝔻 is not a point there only if the line has nilpotents. So A6 is needed: a Kock–Lawvere line R, ʃ as R-nullification, and Shulman's results transferred from the Dedekind reals to R. Whether real cohesion and a Kock–Lawvere line are consistent together is a modelling question to settle before any code. Targets (a)–(b) are unaffected if ʃ is taken at the Dedekind reals; P1 §2.1, Thm 5.1 and the ℑ-uses are affected. |
| R2 | **No internal adjoint quadruple.** Π ⊣ Disc ⊣ Γ ⊣ coDisc are functors between 𝓔 and ∞Grpd. Internally there are only the modalities ʃ, ♭ and ♯ on crisp types. | P1 §Stable Enhancement: "the adjoint quadruple (Π ⊣ Disc ⊣ Γ ⊣ coDisc) : 𝓔_dSt → ∞Grpd" | Statements in ∞Grpd become statements about crisp, discrete types. Γ becomes ♭ (Disc ∘ Γ = ♭, as P1 itself writes). This is a systematic restatement, not a falsity. |
| R3 | **Stable ∞-categories.** P1 works in "the stable ∞-category … Stab(𝓔_ω) …, where fiber and cofiber sequences coincide". | P1 §Stable Enhancement | HoTT has spectra as sequences of pointed types with Ω-equivalences, but its library has no cofibres of spectra and no fibre = cofibre. Myers works with higher groups **[source pending: whether his hexagon is stable or unstable]**. Heavy if needed. |
| R4 | **External quantifiers.** "It is ∞-connected over ∞Grpd only when ΠA_ω ≃ *"; "these morphisms form a tower of slice ∞-toposes over the discrete causal index". | P1 §tower | Statements about the topos as a whole (connectedness over ∞Grpd, étale geometric morphisms) have no internal counterpart. They stay external, as cited facts. |
| R5 | **∞-operads.** "Let the monoidal functor Λ : 𝒟 → 𝒱 be modeled as a map of ∞-operads over Assoc^⊗". | P1 §2.1 | No synthetic counterpart; enters as H (cited), as do Lurie's theorem and Dold–Kan in P2. |
| R6 | **Colimit-closure of discrete objects.** "a colimit of discrete objects is discrete" | P1 §2.1 | True externally (Disc is a left adjoint). Internally, crisply discrete types are closed under crisp colimits if ♭ preserves them, and whether R-null types are closed under colimits needs a proof **[source pending]**. To check before relying on it. |
| R7 | **Relative Hurewicz and universal coefficients.** "so the relative Hurewicz theorem and the universal coefficient theorem give the second isomorphism" | P1 §2.4.4 | Not in agda/cubical; enters as H, or is a separate multi-week development. |
| R8 | **Thm 5.1 (Lie differentiation, BRST).** | P1 §5 | Needs ℑ and infinitesimal disks (A6) and Lie algebroids; out of reach in this plan as before. |

No statement of P1–P3 was found false as written in its own (∞-topos) setting. R1 is the one
place where the synthetic setting the brief names, Shulman's real cohesion, contradicts a P1
statement. P1 predicts this itself, in the quoted sentence about reduced sites.

---

## 5. What is needed to finish the survey

1. **Read Shulman 2018 and Myers 2021.** Then fill every **[source pending]**:
   - axiom names and numbers;
   - the ʃ(ℝ/ℤ) ≃ S¹ theorem;
   - whether ʃBU(1) ≃ K(ℤ,2) and ʃB = Bʃ are in either paper;
   - Myers' Prop 3.3.6 and Conj 3.3.8, and the comparison column of §3.1.

   Either the PDFs are added to the session (or the repo, under `papers/refs/`), or the web-fetch
   tool and downloads are allowed to reach arxiv.org from this session.
2. **Decide R1:** either ʃ at the Dedekind reals with P1 §2.1 left aside, or a Kock–Lawvere line
   with an axiom relating it to the Dedekind reals.
