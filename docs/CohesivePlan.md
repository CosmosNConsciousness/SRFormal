# Stage 12 survey: a synthetic cohesive layer

**Status: survey approved (PR #18), with the decisions of §0. No proofs here.** This is the plan
for formalizing P1–P3's own claims inside cohesive homotopy type theory, so that the shape corner
is ʃU(1) itself rather than the model K(ℤ,2) used in Stages 8–11. Standard results the papers
cite will enter as explicit, cited hypotheses and will not be proved: Lurie's theorem, cubical
Dold–Kan, BV/L∞ and the like.

**Sources read for this version.** The author supplied both as PDFs. They are kept out of git.
- **[Sh]** M. Shulman, *Brouwer's fixed-point theorem in real-cohesive homotopy type theory*,
  arXiv:1509.07584v3 (25 Apr 2017); Math. Struct. Comp. Sci. 2018.
- **[My]** D. J. Myers, *Modal Fracture of Higher Groups*, arXiv:2106.15390v2 (5 May 2025).

Theorem numbers below refer to these versions. Statements in quotation marks are quoted from them.

---

## 0. Decisions (survey review)

1. **The line.** R is a commutative ring object with the Kock–Lawvere axiom for
   𝔻 = {d : R | d² = 0}, so that P1 §2.1's generator does not collapse. ʃ := nullification at R.
   The real-cohesion axiom is "a crisp type is discrete iff it is R-null", i.e. [Sh] Axiom R♭
   with R in place of the Dedekind reals.
   - **A link to the Dedekind reals is not needed for targets (a) or (b).** [Sh]'s proof of
     ʃ𝕊¹ = S¹ (Thm 9.17) uses only that ʃ is the R-localization, that ʃR is contractible
     (Cor 9.10/9.11), and that S¹ is discrete (Thm 6.21). None of these is specific to the
     Dedekind reals. That the coequalizer R/ℤ is a set ([Sh] Thm 9.2, Cor 9.4) uses only that R
     has characteristic 0. No later target is known to need the link either; if one does, it
     will be added there and named.
2. **Checking the brief's description of [My] Assumption 1: not confirmed as stated.** [My]
   Assumption 1 (§3.1, p. 28) assumes three things, "All assumptions are crisp":
   - "(Smooth reals): … it should more than suffice to take ℝ to be a non-trivial ring of
     characteristic 0 and to define U(1) to be the abelian group {z : ℂ | z z̄ = 1} … Note: the
     smooth reals will not be the Dedekind reals."
   - "(Axiom ℝ♭): Following [47], we use axiom ℝ♭ with ℝ the smooth reals. That is, for a crisp
     type X, the ♭ counit (−)♭ : ♭X → X is an equivalence if and only if X is ℝ-local".
   - "(Form classifiers): … a contractible and infinitesimal resolution of U(1)
     0 → ♭U(1) → U(1) → Λ¹ → Λ² → ⋯".

   SDG with tiny infinitesimals is not assumed. It appears in Remark 3.1.2 as the planned
   justification of the form classifiers: "In forthcoming work, we will show how one can
   construct the form classifiers and their long exact sequence … from the axioms of synthetic
   differential geometry with tiny infinitesimals and a principle of constancy". The same remark
   says the intended model is the Dubuc (Cahiers) topos: "It admits a model in sheaves on
   infinitesimally extended Euclidean spaces, known as the Dubuc topos (or Cahiers topos)…
   The Dubuc topos is cohesive, and is our intended model for this section."

   So decision 1 matches [My]'s setting: a characteristic-0 smooth line, not the Dedekind reals,
   with Axiom ℝ♭. It adds Kock–Lawvere, which [My] intends but does not assume. One difference:
   [My] defines U(1) as the unit complex numbers over R; the targets here use R/ℤ. [My] Rem 3.1.2
   relates the two through exp(2πi−), using the principle of constancy, which is not assumed here.

---

## 1. System choice

[My] Rem 1.5.5: "The proof assistant Agda 2.6 [2] has a compiler flag, “--cohesion” which enables the use of the flat modality … While this paper has not been formalized in Agda, there should be no obstruction to doing so."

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
| ♭ | data type with a crisp field (as in agda-unimath); crisp induction as a module parameter | not expressible as an ordinary operation: [Sh] Thm 4.1 (the "no-go theorem") shows the only coreflective subfibrations are □_U(A) = A × U, so ♭ needs crisp variables ([Sh] §4.2) | data type with a crisp field; crisp induction by `--flat-split` |
| ♯, ʃ, ℑ | module parameters (monadic modalities); ʃ can be *defined* as the nullification HIT at the line | DCHoTT-Agda (`Im.agda`): ℑ is introduced in a `postulate` block under `--without-K`, with `ℑ-induction`, `ℑ-compute-induction` and `ℑ-is-lex`, and without rewrite rules. Its README: "This doesn't really require a modal type theory … since the coreduction is a monadic modality." `Shape.agda` is an unfinished attempt at Shulman's ʃ ("present approach does not work…") | ♯ is postulated (`sharp-modality.lagda.md`: "an axiomatized monadic modality that we postulate as a right adjoint to the flat modality"); there is no ʃ file in `src/modal-type-theory/` |
| `--safe` | yes | yes if parameters; no if postulates | no: `--flat-split` and postulates |
| Stage 8–11 cards | reused directly (tested, §1.1 item 5) | reused only if it is built on agda/cubical; DCHoTT-Agda is a separate book-HoTT library | not reusable: separate library, and `--flat-split` cannot import agda/cubical |

**Recommendation (approved): Option A.** agda/cubical with `--cubical --safe --guardedness --cohesion`:
- ♭ is a crisp data type;
- the crisp induction principles and the axioms are fields of a record parameter;
- ʃ is defined as the library's nullification at R.

This keeps `--safe` and the Stage 8–11 cards. [Sh] derives the crisp induction principles from ♯
(Lemma 5.1, Thms 5.6–5.8). Agda's `--cohesion` has no ♯, so each principle is a field, citing
the result it stands for.

---

## 2. The axiom record and its models

Every synthetic module takes one record `Cohesion` as a parameter, so `--safe` holds and nothing
is postulated. The crisp-variable rules themselves (crisp variables, ♭ formation, introduction,
counit, ♭-induction with a cohesive scrutinee) are Agda's `--cohesion` and are not fields
(`agda/cohesion-test/FlatTest.agda`).

**The common model.** The single model in which every field holds is the ∞-Cahiers (∞-Dubuc)
topos of formal smooth ∞-groupoids, `SynthDiff∞Grpd` (Schreiber, *dcct*, Def. 4.5.7 and
Rem. 4.5.6, as cited by [My] p. 28). [My] names it as the intended model of its §3:
- "This topos, and the similar ∞-Dubuc topos (called the ∞-Cahiers topos in Remark 4.5.6 and
  SynthDiff∞Grpd in Definition 4.5.7 of ibid.), will be our intended model for cohesive
  homotopy type theory in this section" (§3, p. 28);
- "The Dubuc topos is cohesive, and is our intended model for this section" (Rem. 3.1.2).

| Field | Statement | Source | Model where it holds |
|---|---|---|---|
| `R`, `ringR`, `isSetR` | a commutative ring object (a set) | [My] Assumption 1 (smooth reals); P1 eq. (formal-disk) ("the smooth line object of the Cahiers topos") | the line R = y(ℝ) of the Cahiers topos (Dubuc 1979), and so of its ∞-version SynthDiff∞Grpd, whose 0-truncated objects are the sheaves of sets on the same site |
| `char0` | the ring map ℤ → R is injective | [My] Assumption 1 ("characteristic 0"); used as in [Sh] Cor 9.4 | R is a ℚ-algebra in the Cahiers topos |
| `KL` | Kock–Lawvere for 𝔻 = {d : R \| d² = 0}: every f : 𝔻 → R is f(d) = a + b·d for unique a, b : R | Kock, *SDG* (2006), Part I §1; P1 eq. (formal-disk) cites Kock 2006 | the Cahiers topos is a well-adapted model of SDG (Dubuc 1979; Moerdijk–Reyes, *Models for Smooth Infinitesimal Analysis*, 1991). P1 cites Schreiber *dcct* Def 3.5.1, §4.5, Rem 4.5.6, Prop 4.5.11 for the same object. These two references were not re-read here. |
| `R♭` (real cohesion) | for crisp A : Type, ε : ♭A → A is an equivalence iff const : A → (R → A) is an equivalence | [Sh] §8, "Axiom R♭. A crisp type A :: Type is discrete if and only if const : A → (ℝ → A) is an equivalence" (with ℝ the Dedekind reals); [My] Assumption 1, "Axiom ℝ♭" with the smooth reals | SynthDiff∞Grpd: [My] §3.1 takes it as the intended model of Axiom ℝ♭ with the smooth reals. *Justification sketch (mine, not from a source):* every object ℝⁿ × D of the site is R-homotopy-contractible, via (t, x, ε) ↦ (t·x, t·ε) (t·ε is nilpotent). So an R-local sheaf takes the same value on every representable, hence is constant (discrete), and conversely. This is [Sh] §10.1's reading of Axiom C0 as stable local connectedness, with one generator R. |
| `♭crisp-ind`, `♭crisp-β` | ♭-induction with a crisp scrutinee into a crisp family | [Sh] Lemma 5.1 (crisp ♭-induction), derived there from ♯ | every local ∞-topos, with ♯ := coDisc ∘ Γ ([Sh] §7; see the caveat below); SynthDiff∞Grpd is cohesive, hence local |
| `J♭`, `J♭-β` | crisp identity induction | [Sh] Thm 5.6, derived from ♯ | as above |
| `S¹crisp-ind`, `β` | crisp S¹-induction | [Sh] Thm 5.7 and the remark after it ("Similarly, we have crisp induction for S¹"), derived from ♯ | as above |
| `∥∥crisp-ind`, `β` | crisp n-truncation induction into crisp n-types | [Sh] Thm 5.8, derived from ♯ | as above |
| ʃ | *defined* as `Null (λ _ → R)` (`Cubical.HITs.Nullification`), not a field | [Sh] Def 9.6 (the shape as a HIT localizing at the generators; Thm 9.14 gives the universal property); [My] §1.5 ("by the theory of localization in HoTT … we can always define a modality X ↦ ʃX where ʃX is ℝ-local") | the shape of SynthDiff∞Grpd (its left adjoint Π∞ to Disc). Agreement with R-localization is again the contraction argument above. |

**Not fields.** ♯, the Dedekind reals, Axiom LEM, AC and T of [Sh], the form classifiers Λᵏ
of [My], and Unity of Opposites ([My] Axiom 2: "For any crisp type X, the counit (−)♭ : ♭X → X
is an equivalence if and only if the unit (−)ʃ : X → ʃX is an equivalence"). With ʃ defined as
R-nullification, Unity of Opposites is a *consequence* of `R♭`, since a type is ʃ-modal iff it
is R-null. That is the relationship [My] §1.5 describes: "In [47], Shulman assumes an axiom C0
which lets him define the ʃ modality as a localization and prove our Unity of Opposites axiom."
The form classifiers are needed only for target (c).

**Consistency: every pair of fields has a common model**, namely SynthDiff∞Grpd. Nothing here
triggers the "stop before code" condition. One caveat applies to the base type theory, not to
any pair of fields:
- The interpretation of spatial type theory (crisp variables, ♭, ♯) *with univalent universes*
  in ∞-toposes is not yet proven. [Sh] Rem 7.5: "At present, the previous paragraph [local
  toposes model spatial type theory] is only conjectural." [My] Rem 1.5.4 (2025): "the
  semantics of univalent universes in modal type theory remains, to the author's knowledge, not
  fully settled."
- This code adds cubical type theory with Agda's `--cohesion`. Its own semantics is that of the
  flat modality over cubical-set models (the reason Agda has the flag), not of cohesive
  ∞-toposes.

So "holds in SynthDiff∞Grpd" means each field holds there as a statement about the ∞-topos. The
soundness of reading the Agda development in that model is the same open question every
cohesive-HoTT formalization faces.

---

## 3. Targets, with source proofs and estimates

| Target | Source proof | Estimate | Notes |
|---|---|---|---|
| (a1) ʃ(R/ℤ) ≃ S¹, with R/ℤ the coequalizer of id, (+1) : R → R | [Sh] Thm {R♭} 9.17, "ʃ𝕊¹ = S¹". "By Theorem 9.14, ʃ is a left adjoint to the inclusion of discrete types in all types. Thus, it preserves all colimits … ʃ𝕊¹ is the coequalizer in the category of discrete types of ʃℝ ⇉ ʃℝ, and hence by Corollary 9.11 of 1 ⇉ 1. Now S¹ is the coequalizer of 1 ⇉ 1 … but by Theorem 6.21 it lies in the subcategory of discrete types". Uses Def 9.1 (𝕊¹ := ℝ/ℤ), Cor 9.10/9.11, Thm 9.14, Thm 6.21. | 4–6 days | (1) ʃR ≃ 1 is the library's `generatorsConnected`. (2) S¹ crisply discrete: [Sh] Thm 6.21 ("S¹ … crisply discrete"), via Cor 6.4/6.5 (♭S¹ ≃ S¹) from crisp S¹-induction and Thm 6.1. (3) `R♭` makes S¹ R-null. (4) The coequalizer's universal property against R-null types. (5) The set quotient R/ℤ agrees with the coequalizer: [Sh] Thm {UA} 9.2 / Cor 9.4 (needs `char0`). |
| (a2) ʃBU(1) ≃∙ K(ℤ,2), with U(1) := R/ℤ and BU(1) := EM₁(U(1)) | [My] states it as a known semantic fact, not a synthetic proof: "for example ʃBU(1) ≃ B²ℤ, where the former is the moduli stack of Hermitian line bundles and the latter is the constant stack at a double delooping of the integers" (§1.5, p. 16, after "see Proposition 4.3.29 of [45]"). The synthetic route [My] indicates goes through [40] (Myers, *Good fibrations through the modal prism*, not read): "the shape of a crisp n-connected type is also n-connected by Theorem 8.6 of [40]. It follows that ʃBG is a delooping of ʃG for crisp higher groups G" (p. 23). | 2–3 weeks | Route used here, which avoids [40]: (i) BR is ʃ-connected, because pt : 1 → BR has ʃ-connected fibres (merely R), and ʃ-connected maps are ʃ-equivalences. (ii) The fibres of Bπ : BR → BU(1) are merely S¹ (fibre over the base = Bℤ, by card 95 and the LES). (iii) BAut(S¹) is discrete: crisp, 0-connected, with crisply discrete loops, by the pattern of [My] Lemma 2.1.4 together with card 95's `connected-ΩEquiv→Equiv`, [Sh] Thm 6.1 and Cor 6.7. (iv) So the family of fibres descends along σ : BU(1) → ʃBU(1). Pullback-stability of ʃ-connected maps gives ʃBR ≃ Σ (y : ʃBU(1)) F′(y), which is contractible, so ΩʃBU(1) ≃ S¹. (v) EM recognition (card 96) then gives ʃBU(1) ≃∙ K(ℤ,2). |
| (b) Re-basing Agda cards 80–82, 85, 86, 91, 99, 103 on ʃU(1) | the cards themselves; transport along (a1) and (a2) | 3–5 days after (a) | One bridge module per card group restates each result for ʃU(1) and ʃBU(1). The cards stay as they are. |
| (c) The modal fracture hexagon for B^k_∇U(1) | [My] Thm 2.4.2 (the hexagon for any crisp ∞-group), Def 3.2.1 (B^k_∇U(1) as a pullback), Lemma 3.2.2, Prop 3.2.11, hexagon (3.2.13) | 4–8 weeks | needs [My]'s third assumption (the form classifiers Λᵏ), which is not a field yet. §4 has the comparison with P1. |
| (d) P1's hexagon statements and the internal tower | P1 §2.4, Def mech-obs-gen, eq. (halting), Def reg-inter; P3 Cor 4.8 | 2–3 months after (c) | as in the survey: risks R2–R7 of §6 |
---

## 4. The seven hexagon entries P1 relies on, against [My]

**Where [My]'s synthetic hexagon differs from the classical one.** [My] §3 opens: "We will
recover a differential hexagon for ordinary differential cohomology which very closely resembles
the classical hexagon; however, as de Rham's theorem does not hold for all types, we will not
recover the classical hexagon exactly." The differences appear only after descending to
cohomology, in diagram (3.3.5), and [My] lists them (§3.3, p. 38):
- "1. Where we have the pure cohomology H^{0,k}_∇(X;ℝ), one would normally find Λᵏ(X)/im(d)";
- "2. Where we have H^{k+1}(X;♭ℝ), which is ordinary (discrete) cohomology with real
  coefficients, one would normally find the de Rham cohomology H^{k+1}_dR(X)."

"Both of these discrepancies are instances of de Rham's theorem". Then:
- **Proposition 3.3.6** (p. 38): "The de Rham theorem does not hold for the delooping ♭Bℝ of the
  discrete additive group of real numbers. Explicitly, H¹_dR(♭Bℝ) = 0,
  H¹(♭Bℝ; ♭ℝ) = ♭Hom(♭ℝ, ♭ℝ) ≠ 0."
- **Conjecture 3.3.8** (p. 39): "Let X be a crisp smooth manifold. Then H^{1,k}_∇(X;ℝ) vanishes
  for all k."

[My] shows (p. 39) that these groups control the two discrepancies:
- "the surjectivity of the map Λ^{k+1}_cl(X) → H^{k+1}(X;♭ℝ) is controlled by the vanishing of
  the map H^{k+1}(X;♭ℝ) → H^{1,k}_∇(X;ℝ)";
- the obstructions to exactness of Λ^{k−1}(X) → Λᵏ(X) → H^{0,k}_∇(X;ℝ) "lie in
  H^{1,k−1}_∇(X;ℝ) and H^{1,k−2}_∇(X;ℝ)".

At the level of objects (stacks), [My] Thm 2.4.2 (p. 27) holds without these discrepancies, for
any crisp ∞-group G: "1. The middle diagonal sequences are fiber sequences. 2. The top and
bottom sequences are fiber sequences. 3. Both squares are pullbacks. Furthermore, the homotopy
type of 𝔤 is a delooping of ♭G̃: ʃ𝔤 = ♭BG̃." For B^k_∇U(1), this gives hexagon (3.2.13):
- corners ♭Bᵏℝ (left) and ♭B^{k+1}ℝ (right);
- top B^k_∇ℝ → Λ^{k+1}_cl;
- bottom ♭BᵏU(1) → B^{k+1}ℤ.

| # | P1 entry (P1 §2.3, Stable Enhancement) | [My] | Same or differs |
|---|---|---|---|
| 1 | "its two interior squares are homotopy pullbacks" | Thm 2.4.2(3), "Both squares are pullbacks" | same |
| 2 | "its two diagonals are homotopy fiber sequences of the Maurer–Cartan form θ and its dual" | Thm 2.4.2(1), "The middle diagonal sequences are fiber sequences"; θ : G → 𝔤 is [My]'s infinitesimal remainder (Def 2.3.1; Rem 2.3.2: "θ is the Mauer-Cartan form") | same |
| 3 | "its top and bottom outer sequences are long homotopy fiber sequences" | Thm 2.4.2(2); on cohomology (3.3.5), "the top and bottom sequences are long exact, and the diagonal sequences are exact in the middle" | same |
| 4 | eq. (fibq): "fib(q) ≃ Π_dR Ê_ω, fib(reg^intra) ≃ LeftCorner" | follows from rows 2–3 | same |
| 5 | eq. (left-corner): "LeftCorner := fib(♭Ê_ω → ΠÊ_ω) ≃ Σ⁻¹ Π♭_dR Ê_ω" | unstable analogue: left corner ♭G̃, right corner ʃ𝔤 = ♭BG̃ (Thm 2.4.2), i.e. ♭Bᵏℝ and ♭B^{k+1}ℝ in (3.2.13) | same, as a delooping instead of Σ⁻¹ (P1 is stable, [My] unstable; see R3) |
| 6 | "Cohesion makes Disc fully faithful, so the unit ♭A → Π♭A is an equivalence" | ♭A is crisply discrete ([Sh] Thm 6.18), hence ʃ-modal by `R♭` | same |
| 7 | eq. (cohesiveequivalence): 𝓔_ω(X, ♭Ê) ≃ ∞Grpd(ΠX, ΓÊ) | [Sh] Thm {C0} 9.15, "♭(ʃA → B) ≃ ♭(A → ♭B)"; [My] Thm 1.5.2 | same |

**None of the seven entries is where [My] differs.** The differences are the de Rham
identifications of the corner groups with differential forms. P1 relies on those in two places
outside the seven entries. §5 records them as a cited hypothesis.

---

## 5. De Rham's theorem: a cited hypothesis (not a paper finding)

*Stage 13 review decision 2:* "F1 and F2 are not paper findings. P1 states them in the model,
where de Rham's theorem holds." The two sentences below were listed as findings F1 and F2 in the
survey. They are true in the model, SynthDiff∞Grpd, by de Rham's theorem on manifolds. In the
synthetic setting of [My], that theorem is not provable: it is [My]'s open Conjecture 3.3.8, for
crisp manifolds, and it fails for general types (Prop 3.3.6). So the formalization takes it as a
**cited hypothesis** (Phase E), in `agda/SRFormal/Cohesion/Cited.agda`. The reason, quoted there:
"Conjecture 3.3.8. Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ) vanishes for all k."

`Cited.agda` states it in two forms and proves the implication between them:
- `DeRham`: P1's form. On closed manifolds, every class in H^{k+1}(X; ♭ℝ) has a closed
  representative.
- `Conj-3-3-8`: [My]'s form, that H^{1,k}_∇(X; ℝ) vanishes.
- `conj→deRham`: [My]'s exact sequence (p. 39) turns the second into the first.

The PaperMap rows for P1 §3.1.2 and §3.2.1 are marked as depending on it.

**P1 §3.1.2 (The Gauge-Fixing Lift).** P1: "On classes at a test object X it is surjective when
X is a closed manifold, every real class having a closed representative (de~Rham's theorem), and
when π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N, where this group is H²(S¹;ℝ) = 0."
- **Synthetic status.** The surjectivity of q_* is [My]'s map Λ^{k+1}_cl(X) → H^{k+1}(X;♭ℝ),
  "controlled by the vanishing of the map H^{k+1}(X;♭ℝ) → H^{1,k}_∇(X;ℝ)" (p. 39). It is
  `DeRham`, which follows from `Conj-3-3-8`.
- **Needs no hypothesis.** The second clause holds synthetically, since its target group vanishes.
  This covers the U(1) level over C_N, and Stage 11's H²(C_N) = 0.

**P1 §3.2.1 (Extraction).** P1: "Physically, this isolates the connection forms on trivial
bundles. It extracts the local kinematics of 𝒪, the global gauge potential A, in the absence of
any global topological background."
- This reads classes in Π_dR Ê_ω as forms modulo exact forms, the classical top-left entry
  Λᵏ(X)/im(d). [My]'s synthetic hexagon has H^{0,k}_∇(X;ℝ) there (difference 1 of §4). The two
  agree when H^{1,k−1}_∇ and H^{1,k−2}_∇ vanish, which is `Conj-3-3-8`.
- The sentence is interpretive ("Physically, …"). Thm counit's use of the top sequence needs
  only its exactness (row 3, same).

**Also not a finding: P1 §2.3's "this reads LeftCorner ≃ Hⁿ(X;ℝ) against Π♭_dR Ê_ω ≃
H^{n+1}(X;ℝ), reproducing the classical hexagon of [BNV13]".** The corners agree with [My]'s,
Hᵏ(X;♭ℝ) and H^{k+1}(X;♭ℝ), which are discrete real cohomology. [My]'s differences sit in the top
row, not at these corners.

---

## 6. Risks (updated)

| # | Risk | Status |
|---|---|---|
| R1 | Real cohesion's Dedekind line would collapse P1's generator 𝔻 | **resolved by decision 1**: R is a KL line, as in [My]'s smooth reals |
| R0 | Semantics of crisp (cubical) type theory with univalent universes | open in the literature ([Sh] Rem 7.5; [My] Rem 1.5.4); affects every cohesive-HoTT development; recorded in §2 |
| R2 | No internal adjoint quadruple; Γ becomes ♭ on crisp data | as in the survey |
| R3 | P1's hexagon is stable (spectra); [My]'s is unstable (higher groups). [My] Rem 3.4.3 sketches the spectral generalization as future work: "As we have no concrete examples at this level of generality in mind, we leave the details of this generalization to future work." | affects (d) |
| R4 | External statements about the whole topos (connectedness over ∞Grpd, étale geometric morphisms) | stay external |
| R5 | Λ as a map of ∞-operads | cited hypothesis |
| R6 | "a colimit of discrete objects is discrete" (P1 §2.1) | synthetically true for ʃ-modal types in the sense that ʃ preserves colimits into discrete types ([Sh] Thm 9.14 / 9.17's argument). Not every colimit of discrete types is ʃ-modal; to check where P1 uses it. |
| R7 | Relative Hurewicz and universal coefficients | cited hypotheses |
| R8 | Thm 5.1 (Lie differentiation, BRST) | needs ℑ and Lie algebroids; out of reach |
| R9 | (a2) does not follow [40] (not read); it uses a descent argument of its own (§3) | if the descent route stalls, [40] Thm 6.1/8.6 is the fallback and would be read first |

---

## 7. Can Myers' Assumption 1 (form classifiers) be derived from our axioms? (assessment, no code)

*Stage 14 brief: "can Myers' Assumption 1 be derived from our Kock–Lawvere line and real cohesion?
Myers leaves this as future work (Rem 3.1.2)."*

**Short answer: not from the present axioms.** It needs two ingredients we do not have. One of
them, tininess of 𝔻, cannot be added under the project's rules in Agda 2.8. I recommend keeping
Assumption 1 as a cited hypothesis (card 109).

**What [My] says the derivation uses.** [My] Rem 3.1.2: "In forthcoming work, we will show how one
can construct the form classifiers and their long exact sequence 0 → ♭R → R → Λ¹ → Λ² → ⋯ from the
axioms of synthetic diffential geometry with tiny infinitesimals and a principle of constancy." In
detail:

| Ingredient | Role in the construction | Status here |
|---|---|---|
| Kock–Lawvere for 𝔻 (and 𝔻ⁿ, 𝔻(n)) | derivatives; Λᵏ as alternating k-linear maps on tangent vectors | KL for 𝔻 is an axiom (card 104). The higher-dimensional disks and the alternating forms are not set up. |
| **Tininess of 𝔻**: X ↦ X^𝔻 has a right adjoint √ ("amazing right adjoint", Lawvere) | Λ¹ is built as √ applied to R^𝔻 → R, so that maps M → Λ¹ are 1-forms on M; this is what makes Λᵏ *classify* forms | **Missing, and not addable.** √ exists only externally. [My]: "the adjoint which defines them only exists externally. This may be remedied by using Shulman's Cohesive HoTT, where the ♯ modality allows for an internalization". Agda's `--cohesion` has ♭ but not ♯, and `--flat-split` is not `--safe` (agda/cohesion-test). √ has judgemental rules, so a faithful version cannot be a module parameter; it would need a type-theory extension or postulates. |
| **Principle of constancy**: f′ = 0 uniformly ⇒ f constant | with real cohesion: exactness of 0 → ♭R → R → Λ¹, primitives, and exp(2πi −) : R → U(1) | **Missing**, but addable as one more crisp axiom with the Cahiers model ([My] cites it from SDG). It is not derivable from KL and R♭ alone: KL gives derivatives, not their vanishing implying constancy. |
| Exactness further along (de Rham for Rⁿ, the Poincaré lemma) | the rest of (3.1.1) | needs primitives in several variables, i.e. integration. [My] says constancy plus real cohesion gives primitives. |
| ♭Λᵏ = ∗ | infinitesimality | from the construction via √ and R♭ |
| U(1) | the resolution is of U(1) | **Easier with our U(1) = R/ℤ:** d : R → Λ¹ kills ℤ ⊆ ♭R, so it descends to R/ℤ with no exponential. [My]'s unit-circle U(1) needs exp. |

**What could be done without √ (partial).**
1. *Add the principle of constancy* as a crisp axiom (model: the Cahiers topos). About 1 day.
2. *Degree 1 only.* Λ¹_cl can be *defined* as the infinitesimal remainder of R, R/♭R (or
   fib(♭BR → BR)). [My] shows this is Λ¹_cl ("This shows that Λ¹_cl is the infinitesimal remainder
   of the additive Lie group R"). The short exact sequence 0 → ♭R → R → Λ¹_cl → 0 then holds by
   construction, and the hexagon of card 110 gives ʃΛ¹_cl = ♭BR. This covers degree-1 closed forms
   only, not Λ¹ itself or Λᵏ for k ≥ 2. About 2–3 days. It would not let BU(1)_conn (card 111)
   drop the hypothesis, because card 111 uses Λ¹ and d : U(1) → Λ¹.
3. Higher degrees and the classifying property need √.

**Estimate.**
- Full derivation: research-level, well beyond a stage. It needs either a type theory with a tiny
  interval or ♯ in a safe Agda mode. [My] announced the construction as forthcoming work; I do not
  know of a published version.
- Partial (1 + 2): about 3–4 days. It would make degree-1 *closed* forms hypothesis-free, which is
  of limited use for P1, whose BU(1)_conn needs Λ¹.

The author decides whether to pursue it.
