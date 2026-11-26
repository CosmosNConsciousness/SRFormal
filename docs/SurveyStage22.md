# Survey, Stage 22: P3 §6 in Rzk (Deferred item 5), no code

*Stage 22 brief:* "Stage 22, survey only: Deferred item (5), P3 §6 in Rzk.
1. List every statement in P3 §6 (and P3 Rem 6.3), quoted, and classify each as a derived claim of
the paper, a definition, a known published result (e.g. Riehl–Shulman: discrete types are Rezk
complete), or a metatheoretic claim with no internal counterpart. Only derived claims are targets;
known results may appear only as lemmas for one.
2. Rzk feasibility: can it be installed in this environment (version, build time), and does the
sHoTT library cover what the targets need (Segal and Rezk types, discrete types, the directed
interval)?
3. How P3's Bord^dir_1 / End(x) ≅ (ℕ,+,0) (Lean cards 1–7, 101) would be stated in Rzk, and whether
that statement is content or specification.
4. A milestone plan with estimates, and anything in P3 §6 that looks false as written (exact
sentence)."

Sources, checked on 2026-11-26:
- P3: `papers/CausalTopologicalQuantumFieldTheory.tex`, §6, lines 670–711;
- Rzk: `rzk-lang/rzk` at e1bf816 (2026-11-16, version 0.11.4), and Hackage;
- sHoTT: `rzk-lang/sHoTT` at f3176d9 (2026-11-17).

Nothing was added to the repository except this file and the Roadmap line.

**Numbering.** P3 numbers theorems, remarks and so on with one counter per section
(`\newtheorem{remark}[theorem]`), so the four remarks of §6 are:

| Number | Label | Title |
|---|---|---|
| Rem 6.1 | `prop:distinction` | dHoTT vs. Dynamically Constructed Inverses |
| Rem 6.2 | `rem:directed-univalence` | Spectral Realization and Rezk Completeness |
| Rem 6.3 | `rem:relative-rezk-nerve` | Completeness of the causal syntax |
| Rem 6.4 | `rem:bhk-interpretation` | Constructive Existence, WLPO, and the BHK Interpretation |

---

## 1. The statements of P3 §6, classified

Classes:
- **D** derived claim of the paper (a target);
- **Def** definition;
- **K** known published result (allowed only as a lemma for a D);
- **M** metatheoretic claim (about which theory suffices, or what a theory does or does not
  prove), with no internal counterpart.

"Already" names where the repository already proves a D.

### §6, opening paragraph and §6.1 "What Directed HoTT Would Provide"

| # | Sentence (quoted) | Class | Remark |
|---|---|---|---|
| 1 | "A natural question is whether the framework requires \emph{Directed Homotopy Type Theory (dHoTT)} … The Bidirectional Stability Theorem shows that it does not." | M | a claim about which foundation suffices |
| 2 | "paths (morphisms) are not automatically invertible;" | K / Def | Riehl–Shulman 2017 (RS17) |
| 3 | "a type $\mathrm{Hom}_A(x,y)$, defined as an extension type along the directed interval rather than posited as a primitive, represents directed paths from $x$ to $y$ that need not have an inverse in $\mathrm{Hom}_A(y,x)$;" | Def | RS17 Def 5.1 (hom as an extension type); sHoTT `hom` |
| 4 | "the identity type $\mathrm{Id}_A(x,y)$ remains the symmetric invertible path type, coexisting with $\mathrm{Hom}_A(x,y)$." | K | RS17 §2–3 |
| 5 | "Standard Differential Cohesive Homotopy Type Theory (DCCT) nevertheless supports the framework without directed types (Corollary~\ref{cor:DCCT-suffices})." | M | refers to P3 Cor "Constructive Sufficiency" (card 127 at U(1)) |
| 6 | "The causal directedness is carried externally, by the syntax category $\bm{\mathcal{D}}\simeq(\mathbb{N},+,0)$ and by $\mathrm{Bord}_1^{\mathrm{dir}}$, in which the elementary causal interval $f$ is non-invertible and no closed causal curve exists (Corollary~\ref{cor:no-inverse})." | D | **Already:** Lean cards 1, 2, 6, 7 (`isUnit_end_x_iff`, `f_not_isIso`, no closed curves) |
| 7 | "Inside the type theory, the framework requires invertibility only for the $\infty$-groupoid structure of the shape corner $\Pi\hat{\mathbb{E}}_\omega$, and Spectral Realization computes the required inverse for the $2$-cell obstruction (Theorem~\ref{thm:bidirectional})." | M + D | the second half is Thm 3.5: **Already:** Agda card 85 (class equation at U(1)), card 127 |
| 8 | "Standard DCCT therefore suffices: the type inhabited by the physical measurement is a second-order identity type." | M (+ D) | the identity type is P3 Prop 2.5: **Already:** Agda card 84 |

### §6.2, Remark 6.1 "dHoTT vs. Dynamically Constructed Inverses"

| # | Sentence (quoted) | Class | Remark |
|---|---|---|---|
| 9 | "In dHoTT the directed paths $\mathrm{Hom}_A(x,y)$ are \emph{asymmetric by axiom}: the existence of $\mathrm{Hom}_A(x,y)$ does not imply the existence of $\mathrm{Hom}_A(y,x)$, and this asymmetry is carried \emph{inside} the type theory~\cite{Riehl2017}." | K / M | a non-derivability statement about RS17's theory. Internally it has no counterpart: plain sHoTT has no type with a provably non-invertible arrow (the interval 2 is a cube, not a type) |
| 10 | "In the Spectral Realization framework the causal asymmetry is carried \emph{outside} it, by the syntax category $\bm{\mathcal{D}}$ and by $\mathrm{Bord}_1^{\mathrm{dir}}$, whose $1$-morphisms are non-invertible and remain so (Corollary~\ref{cor:no-inverse})." | D | = #6. **Already:** Lean card 2 |
| 11 | "What the causal slice creates inside the type theory is a non-null obstruction class in the second-order identity type at the shape corner (Proposition~\ref{prop:defect}), and Spectral Realization computes the class that cancels it (Theorem~\ref{thm:bidirectional})." | D | **Already:** Agda cards 84, 85 (U(1)) |
| 12 | "The second situation does not require dHoTT because nothing in it asks for a non-invertible path in a type: the type-theoretic datum in play is $\mathrm{Id}_{\mathrm{Id}_{\Pi\hat{\mathbb{E}}_\omega}(A,A)}(\mathrm{refl},\mathrm{refl})$, and the dynamics supply within it the specific term the obstruction requires at every physically valid tower step." | M | |
| 13 | "The inverse $2$-cell is not \emph{given for free}, which would require dHoTT or a change of axioms. It is \emph{produced by physical computation}, which uses only standard DCCT and the cohesive modalities." | M, **flagged** (§4.3) | |
| 14 | "The scope is that of Remark~\ref{rem:no-ctc}: $2$-cells and nowhere else." | M | |

### Remark 6.2 "Spectral Realization and Rezk Completeness"

| # | Sentence (quoted) | Class | Remark |
|---|---|---|---|
| 15 | "In Directed Homotopy Type Theory~\cite[Def.~5.3, \S10]{Riehl2017}, a Segal type $A$ satisfies the \emph{Rezk completeness} condition if the canonical map $\mathrm{idtoiso}\colon \mathrm{Id}_A(x,y) \to (x \cong_A y)$ is an equivalence." | Def | RS17 Def 5.3 (Segal) and Def 10.6 (Rezk); sHoTT `is-segal`, `is-rezk`, `iso-eq` |
| 16 | "(This is a distinct condition from \emph{directed univalence}, which concerns the directed universe and asserts $\mathrm{Hom}(A,B)\simeq(A\to B)$; the two are sometimes conflated, and it is Rezk completeness that is at issue here.)" | K | directed univalence (Gratzer–Weinberger–Buchholtz 2024, for the universe of covariant families); not in sHoTT |
| 17 | "Under this condition, a directed arrow together with the data of its inverse amounts to an element of the symmetric identity type." | K | RS17 Def 10.6 with Prop 10.1–10.2 (iso is a proposition); sHoTT `eq-iso-is-rezk` |
| 18 | "The causal slice generates a forward obstruction $2$-cell of class $[\eta]=n$ at the shape corner. The extracted physical spectrum provides the corresponding higher-cell inverse $\Phi(-n)$ … These compose to $[0]$ under the applicable homotopy group law, which cancels the obstruction class …" | D | **Already:** Agda cards 85, 86 (`Φ-neg`), 127 |
| 19 | "Spectral Realization thus operates as a functor from the directed causal syntax, an external ordinary category, into the state space at the fixed causal base (Corollary~\ref{cor:ctqft-automaton})." | D | **Already:** Lean cards 4, 5 (freeness, Z(fⁿ) = Z(f)ⁿ) |
| 20 | "By computing this $2$-cell inverse at each pass, the framework keeps the internal $\infty$-groupoid structure intact while the causal $1$-morphism $f$ remains non-invertible." | M (+ D: f non-invertible, card 2) | |

### Remark 6.3 "Completeness of the causal syntax"

| # | Sentence (quoted) | Class | Remark |
|---|---|---|---|
| 21 | "The Segal space presented by the endomorphism monoid $\mathrm{End}_{\mathrm{Bord}^{\mathrm{dir}}_1}(x)\cong(\mathbb{N},+,0)$, as a category with one object, is already complete in the sense of \cite{Rezk2001}: its only invertible morphism is the identity, so its space of equivalences is its space of objects." | **D (the target)** | the reason given, "its only invertible morphism is the identity", is **already** Lean card 2 (`isUnit_end_x_iff`). New is completeness itself (§3) |
| 22 | "Directedness and completeness therefore coexist at the level of $1$-morphisms, and what Spectral Realization adds lives one level up, as the computed inverse $2$-cells of Corollary~\ref{thm:caps-as-types}." | D (conjunction of #21 and card 2) + M | |

### Remark 6.4 "Constructive Existence, WLPO, and the BHK Interpretation"

| # | Sentence (quoted) | Class | Remark |
|---|---|---|---|
| 23 | "The derivation of this inverse structure satisfies the Brouwer--Heyting--Kolmogorov (BHK) interpretation of constructive logic used in DCCT~\cite[{\S}1.11]{HoTTBook}." | M | |
| 24 | "The inverse of a given path is constructed by path induction \cite[Lem.~2.1.1]{HoTTBook}." | K | HoTT Book Lem 2.1.1; sHoTT `rev` |
| 25 | "Picking a specific discrete datum globally as a function of continuous data … often forces the invocation of a non-constructive principle, such as the Weak Limited Principle of Omniscience (WLPO) …~\cite{Geuvers2000, Richman2000}." | K / M | |
| 26 | "every computable map from a connected continuum to a discrete type is constant" | K | computable analysis (continuity of computable maps); cohesively, maps from a ʃ-connected type to a discrete type are constant (Shulman 2018) |
| 27 | "Here the measurement output \emph{is} discrete, by the large gauge quotient of~\eqref{eq:spec-def}, so a specific integer is available as input to the semantic function." | D | **Already:** the U(1) charge in ℤ (Lean cards 16–31; Agda 80–82, 106) |
| 28 | "the charge is the winding number $w(\theta)=(\theta_N-\theta_0)/2\pi$ \cite[Def.~6.9]{Shaw2026P2}." | Def | P2 Def 6.9; repository `windingConn` (card 41) |
| 29 | "The winding number is computable because the lifts form a space whose components $w$ labels, whereas the holonomy continuum is connected and no algorithm could extract an integer from it." | D + M | the component labelling is **already** card 24 (lifted gauge transformations and the winding number); "no algorithm could" is M |
| 30 | "The output of this computation is the numerical datum that the semantic function $\Phi$ needs to construct the identity proof term, and it meets the constructive requirement of the $\infty$-groupoid structure." | M (+ D: Φ, card 86) | |

**Summary.**
- Of 30 statements, the derived claims are #6, 7b, 8b, 10, 11, 18, 19, 21, 22, 27, 29a.
- All but **#21 (Rem 6.3, completeness)**, and with it #22, are already formalized as content
  elsewhere in the repository (cards listed). So the only new Rzk target in §6 is Rem 6.3.
- The known results that may serve as lemmas: RS17 Def 10.6 (#15), "isos in a Rezk type are
  identifications" (#17), "discrete types are Rezk" (sHoTT `is-rezk-is-discrete`), and
  HoTT Book Lem 2.1.1 (#24).

---

## 2. Rzk feasibility

### 2.1 Installation

Tested in this environment (GHC 9.4.7 and cabal 3.8.1 preinstalled; Hackage reachable):

| Route | Result |
|---|---|
| Rzk **0.11.4** (current) from Hackage | **does not resolve**: its dependency `free-foil` needs `base ≥ 4.19`, i.e. GHC ≥ 9.8; the preinstalled GHC is 9.4.7 (`base` 4.17). Every Rzk ≥ 0.10 fails the same way |
| a newer GHC (ghcup, or binaries from `downloads.haskell.org`) | **blocked**: the environment's network policy refuses `downloads.haskell.org` ("no rule or network setting allows this host") |
| Rzk release binaries (GitHub releases) | **blocked** (403); `git clone` of `rzk-lang/rzk` and `rzk-lang/sHoTT` works |
| Rzk **0.9.2** from Hackage | **builds** with GHC 9.4.7, with the language-server flag off (`cabal install rzk-0.9.2 -f -lsp`; with the server, `lsp-types` fails to compile). Cold build of the dependencies and Rzk: about 18 min (≈ 14 min of dependencies in a first attempt that stopped at `lsp-types`, then 4 min) |
| sHoTT with Rzk 0.9.2 | **does not typecheck.** Current sHoTT (f3176d9) fails to parse (`13-truncation-levels` uses `#error`, a newer command). Revisions of 2024-06 and 2026-03 stop with a type error in `hott/05-sigma` (`eq-eq-fiber-Σ`): the library tracks newer Rzk |
| Rzk 0.9.2 exit status | **reports type errors but exits 0**: a check script would have to read the JSON diagnostics (`--json`) rather than the exit code |
| locale | Rzk needs a UTF-8 locale (`LC_ALL=C.UTF-8`); otherwise it misreads `→`, `Δ¹` and reports undefined variables |

**Conclusion.** Rzk and sHoTT are not usable as they stand here.
- **To use them as intended** (Rzk 0.11.4, current sHoTT, `--rstt-safe=error`), the environment
  needs GHC ≥ 9.8, which means allowing `downloads.haskell.org` (or GitHub release assets for a
  prebuilt Rzk). This is the author's decision, made in the environment's network settings.
- **What works today:** Rzk 0.9.2, with a self-contained development that does not use sHoTT. The
  Rem 6.3 target needs only the HoTT layer (paths, equivalences, contractibility), not Segal
  types (§3).
  - But 0.9.2 has no `--rstt-safe` mode, so nothing blocks type-in-type paradoxes. The checks would
    have to forbid `U`-polymorphic constructions by a lint, which is weaker than Agda's `--safe`.

### 2.2 What sHoTT covers

sHoTT (`src/simplicial-hott/`, 13 files, about 900 definitions, plus `src/hott/`, 14 files) has what a Segal/Rezk target would
need:

| Need | sHoTT |
|---|---|
| the directed interval, simplices, shapes | built in (`2`, `Δ¹`, `Δ²`, topes), `02-simplicial-type-theory` |
| hom types as extension types | `hom` (RS17 Def 5.1), `03-extension-types` |
| Segal types | `is-segal` (RS17 Def 5.3), Thm 5.5, `05-segal-types` |
| discrete types | `is-discrete` (RS17 Def 7.1), `is-segal-is-discrete` (Prop 7.3), `07-discrete` |
| isomorphisms, Rezk types | `Iso`, `is-iso-arrow`, `iso-eq`, `is-rezk` (RS17 Def 10.6), `eq-iso-is-rezk`, Props 10.1–10.3, 10.9 |
| discrete types are Rezk | `is-rezk-is-discrete` ("Discrete types are Rezk", `10-rezk-types`) |
| function extensionality | as `#assume funext`, `#assume extext` (section assumptions: attached to every definition that `uses` them, like module parameters) |

What neither Rzk nor sHoTT has:
- **No inductive types.** The only built-in base types are `Unit` and the cubes and topes; there
  is no ℕ, Bool, coproduct or Fin. ℕ would enter as section variables (zero, successor,
  induction with its computation rules as identifications), i.e. as module parameters.
- **No higher inductive types, no nerve, no directed univalent universe.** A Segal type cannot be
  constructed from a category, so "the Segal type with one object and endomorphisms ℕ" cannot be
  defined internally (§3).
- **No type with a provably non-invertible arrow.** The interval `2` is a cube, not a type, and
  every type defined from `Unit`, Σ, Π, identity and extension types has invertible arrows as far
  as can be proved. Internal "directedness" (#9) has no witness without a further axiom.
- **Consistency.** Rzk 0.11.4 assumes type-in-type (`U : U`); Hurkens's paradox typechecks unless
  `--rstt-safe=error` is passed, which rejects it (Rzk's documentation,
  `docs/en/reference/limitations/hurkens.rzk.md`). The repository's checks would have to use that
  flag, the analogue of Agda's `--safe`.

---

## 3. Bord^dir_1 and End(x) ≅ (ℕ,+,0) in Rzk

**Three possible statements:**

1. **All of Bord^dir_1 in Rzk.** Objects ℕ; morphisms x^{⊗m} → x^{⊗n} are a permutation σ of
   Fin n and lengths k : Fin n → ℕ (card 0); the symmetric monoidal structure; then
   End(x) ≅ (ℕ,+,0) as Lean card 1.
   - *Content:* yes, card 1's computation.
   - *Cost:* Fin n, permutations and ℕ all have to be assumed (no inductive types), and the
     category laws proved over them. That is several weeks, for a theorem already proved in Lean.
   - *Not recommended.*
2. **The one-object category B(ℕ,+,0), with homs defined to be ℕ.** Then "End(x) ≅ ℕ" holds by
   definition.
   - *Specification (b)*, with no content.
   - Its link to Bord^dir_1 is Lean card 1, as a cross-system correspondence, not a formal
     discharge (as with the earlier Agda ↔ Lean correspondences).
3. **A Segal type with one object and hom ≃ ℕ.** It cannot be constructed in Rzk (no HITs, nerve
   or directed universe). Taken as module parameters, the hypotheses would carry the statement:
   specification (b).
   - A further subtlety: internally, "one object" cannot be stated as "the type is a
     proposition". In the simplicial-space model, the arrows of such a type are distinct
     generalized elements, so a Segal type that is internally a proposition has contractible homs.

**Rem 6.3 (#21) as content.** P3 says "the Segal space presented by" (ℕ,+,0), "complete in the
sense of [Rezk 2001]". For the discrete nerve of a category, Rezk completeness means the only
isomorphisms are identities (gaunt), and that is card 2.

The faithful type-theoretic counterpart is univalence of the one-object precategory B(ℕ,+,0) in
the sense of the HoTT Book Def 9.1.6 (idtoiso an equivalence). Univalent precategories correspond
to complete Segal spaces; this correspondence is a known result (Ahrens–Kapulkin–Shulman 2015)
and stays a citation.

**The content is the statement "B(ℕ,+,0) is univalent".** The idtoiso map
(⋆ = ⋆) → Iso(⋆, ⋆) is an equivalence:
- the left side is contractible (`Unit`);
- the right side is contractible, because the only invertible element of (ℕ,+,0) is 0, using
  ℕ-induction (n + m = 0 → n = 0) and "being an isomorphism is a proposition".

**Non-vacuity.** The same construction for a nontrivial group, e.g. B(ℤ/2) or B(ℤ,+,0), is
**not** univalent: Iso(⋆,⋆) is the group, while ⋆ = ⋆ is contractible. So completeness is exactly
the directedness (no inverses) of the endomorphism monoid, as P3 says.

**Class.** (a), but small. Its arithmetic core repeats Lean card 2 in a HoTT system. What it adds
is the univalence/completeness reading, which Lean cannot state, since Lean's equality is not
univalent.

---

## 4. Milestone plan, and a flagged sentence

### 4.1 Plan

| Milestone | Content | Estimate |
|---|---|---|
| **R0** toolchain | either (a) allow `downloads.haskell.org`, install GHC 9.10 and Rzk 0.11.4, pin sHoTT f3176d9, and check with `--rstt-safe=error --json`; or (b) Rzk 0.9.2 without sHoTT, a JSON-diagnostics check and a lint against universe-polymorphic definitions | (a) 0.5 day after the host is allowed (GHC download, then about 20 min of Rzk build); (b) 0.5 day |
| **R1** ℕ as module parameters | `#variable`s: ℕ, zero, succ, induction, its two computation rules as identifications; `+`, its monoid laws; `n + m = 0 → n = 0` | 1 day |
| **R2** Rem 6.3 | the one-object precategory B(M) of a monoid M (HoTT Book Def 9.1.1, as Σ-types); univalence (Def 9.1.6); `B(ℕ,+,0)` univalent; non-vacuity: `B(G)` not univalent for a group G with a non-identity element (ℤ/2 as module parameters, or ℕ with a formal inverse) | 2–3 days |
| **R3** docs and checks | card 142; `scripts/check.sh` runs `rzk typecheck --rstt-safe=error` over `rzk/` and the pinned sHoTT; the blueprint resolves `#def` names in `.rzk.md` files; PaperMap: Rem 6.3 counted (restricted), the "directed HoTT comparison" out-of-reach row split into Rem 6.3 (counted) and the metatheoretic remainder (#1, 5, 9, 12–14, 16, 20, 23, 30), which would move to "not a formal target" rather than "out of reach" | 1–2 days |
| *R4 (optional)* sHoTT form | a lemma-level remark only: for a **discrete** type, Rezk completeness is automatic (`is-rezk-is-discrete`), and all its arrows are invertible. So discrete types cannot witness "directedness and completeness coexist"; a witness needs a non-discrete Rezk type, which sHoTT does not provide without an axiom. Recorded, not formalized | — |

**Total:** about 1 week (R0–R3). The toolchain choice (§2.1) comes first.

**Recommendation.** Stage 22's yield is one small (a) row, Rem 6.3. Alternatively, Rem 6.3 can be
recorded now with no Rzk work, as **covered by card 2 together with a known result**:
- gaunt ⇔ complete for discrete nerves (Rezk 2001);
- univalent precategories ↔ complete Segal spaces (AKS 2015).

That reclassifies the PaperMap row without new code. The choice is the author's.

### 4.2 What P3 §6 cannot give

The rest of §6 is metatheoretic (which foundation suffices, what dHoTT does or does not derive), or
restates results already formalized. These are not targets for Rzk or for any proof assistant. A
non-derivability claim such as #9 would need a model construction (the simplicial-space model of
RS17), which is out of scope.

### 4.3 A sentence that looks false as written

**P3 Rem 6.1 (`prop:distinction`):** "The inverse $2$-cell is not \emph{given for free}, which
would require dHoTT or a change of axioms."

In standard HoTT, and hence in DCCT, every identification has an inverse given by path induction.
This holds for 2-cells too: η : refl = refl has η⁻¹, and η · η⁻¹ = refl. P3 says so itself, two
remarks later (Rem 6.4): "The inverse of a given path is constructed by path induction
\cite[Lem.~2.1.1]{HoTTBook}". dHoTT does not supply inverses either: its new feature is the
non-invertible `hom` types.

So "not given for free" holds neither for the *existence* of the inverse 2-cell nor as a contrast
with dHoTT. What P3's framework does compute is the *class* of the inverse, Φ(−n) = [η]⁻¹, from
physical data. That is Thm 3.5 and Cor "Constructive Sufficiency" at U(1), cards 85 and 127.

A wording consistent with Rem 6.4 would say that the inverse exists by path induction, and that
Spectral Realization computes its class from the spectrum. **Flagged for the author; this item
stops here** (no formal work depends on it).

Related, but not false: Cor "Constructive Sufficiency" (P3 l. 336) says the inverse 2-cells "are
not posited as free background data". Read as "their classes are computed", that is consistent.

---

## Summary for review

- **§6 has 30 statements:**
  - 11 derived claims;
  - 4 definitions;
  - 8 known results;
  - 15 metatheoretic claims (some sentences count in two classes).

  All derived claims but Rem 6.3 (completeness of the causal syntax) are already formalized
  (Lean cards 1, 2, 4–7, 24; Agda 84–86, 127).
- **Rzk:**
  - current Rzk 0.11.4 needs GHC ≥ 9.8, and `downloads.haskell.org` is blocked here;
  - Rzk 0.9.2 builds (about 18 min cold) but does not typecheck any tested sHoTT revision, exits 0
    on type errors, and has no `--rstt-safe` mode.
- **sHoTT** has Segal, discrete and Rezk types, and "discrete types are Rezk". It has no inductive
  types (ℕ enters as module parameters), no nerve or HITs (so no internal B(ℕ) as a Segal type),
  and no type with a provably non-invertible arrow.
- **Bord^dir_1 in Rzk:** the full category is weeks of work for a theorem already in Lean; the
  one-object version is specification. The content form of Rem 6.3 is "B(ℕ,+,0) is a univalent
  precategory" (with B(ℤ/2) not univalent as the contrast): about 1 week.
- **Flagged (§4.3):** Rem 6.1, "The inverse $2$-cell is not \emph{given for free}, which would
  require dHoTT or a change of axioms."
- **Decisions for the author:**
  1. do R0–R3 in Rzk, or record Rem 6.3 as covered by card 2 plus known results;
  2. the rewording of the flagged sentence;
  3. the toolchain choice if Rzk ≥ 0.10 is wanted (§2.1).
