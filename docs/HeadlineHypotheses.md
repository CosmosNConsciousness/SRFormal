# The hypotheses of the headline theorem `pass-U1` (scoping report, no implementation)

Written in the last round before release (item 2). Nothing here is implemented; the report says,
for each hypothesis of `pass-U1` (card 209, ledger row r129), which part of the pass uses it and
for what, whether at U(1) on C_N it could be removed, weakened to a (c) axiom or replaced by a
concrete construction, and an estimate of the effort and of what could go wrong.

`pass-U1 m Θ : PassU1 m Θ` (`agda/SRFormal/Cohesion/PassU1.agda`) is one pass at U(1) on the
cycle graph C_N. Its parts, numbered as in card 209:

- (1) a lift ℓ of the state f₀, and the integer read off it is w(Θ);
- (2) the discrete→cohesive bridge: ℓ's class in π₀(C_N → ʃU(1)), and the charge of g = θʃ∙ n;
- (3) the Synthesis lift on the U(1) hexagon, where every gauge-fixed state is flat;
- (4) the intrinsic cell, which gives [η]_O;
- (5) [η]_O = n;
- (6) Φ(−n) cancels the cell on 2-cells;
- (7) reg^intra returns the shape datum, which seeds the next pass.

Its hypotheses are the module parameters, and no others:

```agda
module SRFormal.Cohesion.PassU1
  (@♭ J♭crisp : J♭Crisp) (@♭ ♭crisp : ♭Crisp) (@♭ ∥∥crisp : ∥∥Crisp) (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ 0r → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring) (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  (@♭ res : FormClassifiers.FormResolution Rring char0 D)
```

## Summary

| Hypothesis | Group | Parts of the pass | Removable at U(1) on C_N? | Weaken to (c)? | Concrete construction? | Effort | Main risk |
|---|---|---|---|---|---|---|---|
| `J♭crisp`, `∥∥crisp`, `S¹crisp` | (b2) | all: every use of ♭ on paths, truncations, S¹ | no | not applicable (type-theoretic rules) | no | — | needs Agda support, not project work |
| `♭crisp` | (b2) | (3), (7) only | only by dropping (3), (7) | not applicable | no | — | as above |
| `R♭→`, `R♭←` | (b2) | (1)–(7): ʃU(1) ≃ S¹, ʃBU(1) ≃ K(ℤ,2) | no | it is already an axiom on R | no | — | none; keep |
| `char0` | (c) | (1)–(7): ker(R → R/ℤ) = ℤ | no | already (c), and already minimal | no | — | none; keep |
| `D : FormData` | (d) | (1), (2), (3), (7) | no; can be narrowed to (Λ¹, d₀) | no, while Λ¹ is cited | no (needs a tiny 𝔻; CohesivePlan §7) | narrowing ≈ 1 day | the ledger group does not change |
| `res : FormResolution` | (d) | (3), (7) | no; can be narrowed to 4 of its components | partly: ε-injectivity may be derivable; the rest stays (d) | no (same blocker) | narrowing ≈ 1 day; ε-injectivity ≈ 1–2 days to try | ♭Λ¹ = ∗ is necessary (card 199) |

A restricted second statement at group (c) is possible. It keeps parts (1), (2) and (4)–(6),
re-based on BU(1) without connections, and drops the hexagon parts (3) and (7). See "Options"
at the end. It would not replace `pass-U1`: P3 Cor phi-vs-reg is about the regulator, which is
part (7).

## Where each hypothesis enters

The import tree of `PassU1.agda` and the parameters each module takes:

| Module (card) | Parts | J♭ | ♭ | ∥∥ | S¹ | R♭ | char0 | D | res |
|---|---|---|---|---|---|---|---|---|---|
| `GoodFib` (ʃ as R-nullification) | all | ✓ | | ✓ | | ✓ | | | |
| `CircleClasses` (143) | (3) | ✓ | ✓ | ✓ | ✓ | ✓ | | | |
| `LiftU1` (210) | (1), (2) | ✓ | | ✓ | ✓ | ✓ | ✓ | ✓ | |
| `BU1Conn` (111) | (3), (7); ʃBU(1)_conn ≃ K(ℤ,2) | ✓ | | ✓ | ✓ | ✓ | ✓ | ✓ | |
| `Rebase` (99; uses card 106's ʃU(1) ≃ S¹) | (2) | ✓ | | ✓ | ✓ | ✓ | ✓ | | |
| `ExtractE` (124) | (4) | ✓ | | ✓ | ✓ | ✓ | ✓ | | |
| `CellObstruction` (201) | (4)–(6) | ✓ | | ✓ | ✓ | ✓ | ✓ | | |
| `HexagonU1Bridge` (116) | (3), (7) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | |
| `DeloopU1`, `ClassesU1` (113, 116) | (3), (7) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | |
| `DeRhamU1` → `HexagonLink` → `FlatHolonomyJ` → `FlatHolonomyU1` (143, 118, 117) | (3) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `AeqU1` → `FlatHolonomyJ` (120) | (7) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

Three facts the table makes visible:

- `♭crisp` and `res` enter only through the hexagon, parts (3) and (7).
- Parts (4)–(6) take no form data at all.
- `D` reaches (1) and (2) through `LiftU1`, whose state f₀ is a point of BU(1)_conn.

## The (b2) cohesion axioms

**What they are.** Each crisp induction principle is a rule of Shulman's spatial type theory that
Agda 2.8's `--cohesion` does not provide, so it is a crisp module parameter:

- `J♭Crisp`: crisp Id-induction, [Sh] Thm 5.6;
- `♭Crisp`: crisp ♭-induction, [Sh] Lemma 5.1;
- `∥∥Crisp`: crisp truncation-induction, [Sh] Thm 5.8;
- `S¹Crisp`: crisp S¹-induction, [Sh] Thm 5.7.

`R♭→` and `R♭←` are Shulman's Axiom R♭ for the line R: a crisp type is discrete iff it is
R-null (README, Foundations).

**Which part uses them, and for what.**
- `J♭Crisp`: ♭ commutes with identity types (`FlatPath.con≡`, `tr♭`). It is used wherever ♭
  meets a path. That covers the shape as R-nullification (`GoodFib`), the flat corner and ♭U(1)
  in (3) and (7), and the discreteness of S¹ (`Discrete.agda`) in (1)–(6).
- `∥∥Crisp`: ♭ commutes with truncations (`FlatConn`). It is used by the class groups π₀ in
  (3) and (7), and by the shape computations behind (1)–(6).
- `S¹Crisp`: S¹ is discrete (`Discrete.agda`, `s∘ε`). With `R♭←` this makes S¹ R-null, which
  gives ʃ(R/ℤ) ≃ S¹ (card 106) and ʃBU(1) ≃ K(ℤ,2) (card 108). Every link from (1) on uses
  these: part (1)'s integer `windℤ` reads the lift's class through `π₀Map-Cyc-ʃU1≅ℤ`
  (`Rebase`, ʃU(1) ≃ S¹).
- `♭Crisp`: ♭♭A ≃ ♭A and ♭-induction with crisp motives. It is used by the hexagon (cards 110,
  113, 116) and by `CircleClasses`, i.e. by (3) and (7) only.
- `R♭→`, `R♭←`: ʃU(1) ≃ S¹ and ʃBU(1) ≃ K(ℤ,2) (1)–(7), part (1) through `windℤ`; Unity of Opposites in the hexagon (3),
  (7); ʃΛ¹ = ∗ (`Forms.Λ-contractible`, through `R♭→` and the R-module structure).

**Removable at U(1) on C_N?** No.
- The crisp induction principles are not about U(1) or C_N. They are the rules that let any
  statement mention ♭, and the pass mentions ♭ in its Synthesis lift (the flat corner) and its
  regulator (σ♭).
- Without `♭Crisp` one would lose exactly (3) and (7).
- Without `R♭` there is no computation of the shape: ʃ is defined as R-nullification, and it is
  R♭ that makes ʃ(R/ℤ) the circle.

**Weaken to (c) or construct?** Neither applies to the crisp induction principles. They are
type-theoretic rules, consistent with [Sh] in the intended model; an Agda with crisp induction
for identity types and higher inductive types would make them theorems. `R♭` is an axiom about R
and is minimal for its role.

**Effort, risk.** No project work can remove them. The standing caveat is the README's open
point: soundness of crisp type theory with univalent universes in ∞-toposes is conjectural
([Sh] Rem 7.5, [My] Rem 1.5.4).

## The (c) characteristic-0 assumption

**What it is.** `char0 : (n : ℤ) → fromℤ n ≡ 0r → n ≡ 0`, i.e. ℤ → R is injective. This is the
only (c) hypothesis of the pass. Of the other (c) axioms, neither Kock–Lawvere, ♭𝔻 ≃ 1 nor "R is
a ℚ-algebra" is used (card 209).

**Which part uses it, and for what.** U(1) := R/ℤ. `U1Group` uses `char0` to show that
π r = 0 iff r = n·1 for a unique n, i.e. the kernel of R → R/ℤ is ℤ. Then:
- ʃ(R/ℤ) ≃ S¹, through BR → BU(1) with fibre Bℤ (card 106);
- ʃBU(1) ≃ K(ℤ,2) (card 108);
- the lifts along BR → BU(1) and their winding (card 210): in part (1), `windingR` is unique
  because ℤ → R is injective, and `windℤ` goes through ʃU(1) ≃ S¹.

So every link from (1) to (7) depends on it, through `LiftU1`, `Rebase`, `ExtractE`,
`CellObstruction` and the hexagon modules.

**Removable at U(1) on C_N?** No. Without it the kernel of R → R/ℤ is the image of ℤ, which can
be a quotient ℤ/p, and the shape of U(1) is then not S¹ with π₁ ≅ ℤ. The integer charge, which
is the content of (2) and (4)–(6), depends on it.

**Weaken or construct?** It is already the weakest form of the hypothesis: exactly the
injectivity that is used, weaker than the ℚ-algebra axiom that the harmonic gauge
transformation θ⁽ⁿ⁾ needs (card 210). R is the cohesive line, a crisp parameter. No concrete
ring is known to satisfy `R♭` in this layer, so a construction of R is not available.

**Effort, risk.** None; keep it.

## The (d) form data `D : FormData`

**What it is.** Myers' form classifiers ([My] Assumption 1, card 109), as data: R-modules Λⁿ⁺¹
and group homomorphisms d₀ : U(1) → Λ¹ and d : Λⁿ⁺¹ → Λⁿ⁺². Cited: Myers defers their
construction ([My] Rem 3.1.2).

**Which part uses it, and for what.** Only Λ¹ (= `Λ 0`, as an R-module) and d₀ (as a group
homomorphism) are used. No Λⁿ with n ≥ 2, and no d, enters the pass. They are used for:
- BU(1)_conn := fib(Bd₀ : BU(1) → BΛ¹) (`BU1Conn`, card 111), the coefficient Ê_ω of P1 at U(1);
- the tower Y_k = fib(K(U(1),k) → K(Λ¹,k)) and the delooping Ω²Y₄ (`DeloopU1`, card 113);
- the hexagon of card 116 (`ClassesU1`, `HexagonU1Bridge`), i.e. (3) and (7);
- the trivial state f₀ ∈ BU(1)_conn and its lifts (`LiftU1`, card 210), i.e. (1) and (2).

ʃBU(1)_conn ≃ K(ℤ,2) needs only that Λ¹ is an R-module (ʃΛ¹ = ∗, `Forms.Λ-contractible`).
Neither exactness nor infinitesimality is needed for it (card 111).

**Removable at U(1) on C_N?** No. BU(1)_conn is P1's Ê_ω at U(1). Without Λ¹ and d₀ there is no
connection, so the states, the hexagon and the regulator are not P1's.

**Narrowing.** The parameter can be cut to what is used: a record of (Λ¹, d₀). This removes
from the pass's hypotheses everything about Λⁿ for n ≥ 2 and the higher d. The row stays (d),
because Λ¹ is still Myers' cited classifier.
- *Effort:* about a day. The change is mechanical, but it threads through about ten modules'
  parameter lists.
- *Risk:* Agda's checking time on long crisp parameter lists (cards 209, 212 needed named, typed
  private parts to check in reasonable time); no mathematical risk.

**Weaken to (c), or construct?** Not while Λ¹ is cited. CohesivePlan §7 assessed constructing
the form classifiers from the line. The full construction needs the tininess of 𝔻 (the
"amazing right adjoint" √), which needs ♯ or a tiny interval. Agda's `--cohesion` has neither,
and `--flat-split` is not `--safe`. So it is not possible under the project's rules.

The partial route of §7, degree-1 closed forms Λ¹_cl := R/♭R, does not help the pass. Replacing
Λ¹ by Λ¹_cl turns BU(1)_conn into the classifier of flat bundles, whose shape is K(♭U(1),1)
(it is discrete), not K(ℤ,2). That loses the integer charge of (4)–(6). §7 reached the same
verdict for card 111.

## The (d) form resolution `res : FormResolution`

**What it is.** The three conditions of Myers' Assumption 1 on D:
- `♭R-linear`: d is crisply ♭R-linear;
- `LongExact`: 0 → ♭U(1) → U(1) → Λ¹ → Λ² → ⋯ is exact;
- `Infinitesimal`: ♭Λᵏ = ∗.

**Which part uses it, and for what.** Exactly four of its components, and only in (3) and (7):

| Component | Where | For what |
|---|---|---|
| ε : ♭U(1) → U(1) is injective (`LongExact`, first clause) | `FlatHolonomyU1` (card 117) | Ω BU(1)_conn ≃ ♭U(1): the gauge transformations preserving a connection are the flat ones |
| d₀ ∘ ε = 0 (`LongExact`, second clause) | `FlatHolonomyU1` | the same equivalence, one direction |
| ker d₀ ⊆ im ε, merely (`LongExact`, third clause) | `FlatHolonomyU1` | the same equivalence, the other direction |
| ♭Λ¹ = ∗ (`Infinitesimal` at n = 0) | `FlatHolonomyJ` (card 118, step (B)) | ♭G∞ ≃ ♭BR_conn ≃ ♭BR ≃ K(♭R,1) |

These feed the pass in two places:
- (3): through `DeRhamU1` → `HexagonLink` → `FlatHolonomyJ`. The corner P = π₀(C_N → Π♭_dR Ê)
  is contractible because its loop space ♭G∞ ≃ K(♭R,1) is connected (card 143). That is what
  makes the constant section σ₀ a section and the Synthesis map exist.
- (7): through `AeqU1` (card 120). A_eq at U(1) uses the injectivity of (−)♭ on classes (card
  118), which gives reg = A on gauge-fixed states.

Not used: `♭R-linear`, exactness at Λ¹ and beyond, and `Infinitesimal` at n ≥ 1.

**Removable at U(1) on C_N?** No, not without dropping (3) and (7). Card 199 makes this precise
for one component. Given d₀ ∘ ε = 0, the conclusion of card 143 (r120, P(C_N) contractible,
which (3) uses) implies ♭Λ¹ = ∗. So `Infinitesimal` at n = 0 is necessary for (3) as stated.
Card 199 does not show that the other route to (3) is closed: it shows that the conclusion
forces ♭Λ¹ = ∗, not that FlatHolonomyJ's step (B) is the only proof.

**Narrowing.** The parameter can be cut to the four components above. This removes `♭R-linear`,
the exactness of the higher terms and the infinitesimality of the higher Λᵏ from the pass's
hypotheses. It stays (d).
- *Effort:* about a day, best done together with narrowing D.
- *Risk:* none mathematically. The ledger's group for r129 does not change.

**Weaken to (c)?** Partly, and only for one component.
- *ε injective on ♭U(1).* This says the crisp points of U(1) = R/ℤ embed in U(1). It is a
  statement about R and ℤ, not about forms. It may follow from the (b2) axioms and `char0`
  (♭ commutes with the quotient by the crisp ℤ, plus ♭R ↪ R), or it may need one more (c)
  axiom, ♭R → R injective, which holds in the model.
  - *Effort:* 1–2 days to try.
  - *What could go wrong:* ♭R ↪ R may be independent of the present axioms. Crisp Id-induction
    gives ♭(x = y) ≃ (x^♭ = y^♭) only for crisp x, y, and the hypothesis ε a = ε b is not
    crisp. Then it becomes a (c) axiom: a move from (d) to (c), with a model, but a new axiom.
- *ker d₀ ⊆ im ε.* This is a principle of constancy for U(1)-valued functions. CohesivePlan §7
  says constancy can be added as a crisp (c) axiom (≈ 1 day), but phrased for a *constructed*
  d. With Λ¹ cited, the statement is about the cited d₀, so it stays (d).
- *d₀ ∘ ε = 0* and *♭Λ¹ = ∗* are about the cited Λ¹; they stay (d).

**Construct?** No; the blocker is the same as for D.

## Options, and what each would buy

1. **Narrow D and res to what the pass uses** (Λ¹, d₀; the four components).
   - *Effort:* about 1–2 days.
   - *Buys:* the pass's (d) hypotheses become exactly "a cited R-module Λ¹ with d₀ : U(1) → Λ¹,
     ♭Λ¹ = ∗, and exactness of 0 → ♭U(1) → U(1) → Λ¹ at ♭U(1) and U(1)".
   - *Ledger:* unchanged, (d).
   - *Risk:* Agda checking time; nothing mathematical.
2. **Derive ε-injectivity, or isolate it as a (c) axiom** (♭R ↪ R).
   - *Effort:* 1–2 days.
   - *Buys:* one of the four components leaves (d).
   - *Ledger:* r129 stays (d).
   - *Two steps, not one.* ε is defined on ♭U(1) = ♭(R/ℤ). ♭R ↪ R gives injectivity of
     ♭R/ℤ → R/ℤ only. The comparison ♭R/ℤ → ♭(R/ℤ) must also be an equivalence, i.e. ♭ must
     commute with the quotient by the discrete ℤ. ♭ is a coreflection, so it need not preserve
     this colimit in general; for a quotient by a crisp discrete group it may follow from crisp
     induction on the quotient, but that is not checked.
   - *Risk:* either step may not be derivable, and then it is a new (c) axiom (one or two).
3. **A restricted second statement at (c)**: parts (1), (2), (4)–(6) on BU(1) without
   connections. `Rebase`, `ExtractE` and `CellObstruction` already take no form data, and
   ʃBU(1) ≃ K(ℤ,2) is card 108's, at (b2) + (c). `LiftU1` would be re-based on a state of
   BU(1) instead of BU(1)_conn.
   - *Effort:* about 2–3 days.
   - *Buys:* a (c)-group statement that the charge read off a lift of the trivial bundle is the
     winding, the cell's class is that charge, and Φ(−n) cancels it.
   - *Loses:* the Synthesis lift (3) and the regulator (7), i.e. the hexagon and the content of
     P3 Cor phi-vs-reg.
   - *What could go wrong:* (a) it adds a second row next to r129 rather than moving r129 out of
     (d); (b) without connections the "state" is a bundle class, and the paper's state is a
     bundle with connection, so the card has to say so; (c) Agda performance, as for cards 209
     and 212.
4. **Construct the form classifiers.**
   - *Not possible under the project's rules:* it needs a tiny 𝔻 or ♯ (CohesivePlan §7).
   - *Effort:* research-level.

My recommendation, if any of this is done after the release: option 1, which is cheap and makes
the ledger row's (d) dependence exactly what is used, then option 2. Option 3 only if a (c)-group
statement of the charge part of the pass is wanted for its own sake.

History: 2026-12-09, item 2 of the last round before release. Report only; no code changed.
