# Card 143 — P1 §3.1.2 at the U(1) level: π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0 at the circle, with no de Rham hypothesis

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion`. No postulates. Class (a)
content. The general lemma (`CircleClasses.agda`) uses only the standing cohesion axioms. The U(1)
instance (`DeRhamU1.agda`) also uses the cited form classifiers (card 109), and only because
BU(1)_conn is built from them, as in cards 116–120. It does **not** use the cited `DeRham` or
`Conj-3-3-8`.

**Paper reference:** P1 §3.1.2 (The Gauge-Fixing Lift): "On classes at a test object X it is
surjective when X is a closed manifold, every real class having a closed representative (de~Rham's
theorem), and when π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N, where this group is
H²(S¹;ℝ) = 0." Stage 24 survey, (4a); Stage 24 review, decision 1.

**Agda files:** `agda/SRFormal/Cohesion/CircleClasses.agda` (general),
`agda/SRFormal/Cohesion/DeRhamU1.agda` (at U(1)), `agda/SRFormal/Cohesion/DeRhamU1Lift.agda`
(surjectivity and K(♭ℝ,2), Step 1)

## Statement (plain language)

The sentence has two clauses. The first, for closed manifolds, rests on de Rham's theorem and stays
cited (PaperMap, cited-hypothesis rows). This card proves the second: at the U(1) level, over a
circle, the group π₀𝓔_ω(X, Π♭_dR Ê_ω) vanishes. That is the case in which, by the sentence, the lift
is surjective without de Rham's theorem.

- At the U(1) level, Ê_ω = BU(1)_conn. Π♭_dR Ê_ω is the corner ʃg of the hexagon of its delooping
  B(BU(1)_conn) = Ω²Y₄ (card 110's dictionary; card 116's hexagon HL).
- The test object over C_N is the circle: the realization S¹ of C_N, or the crisp smooth circle
  U(1) = R/ℤ, whose shape is S¹ (card 106).

**The proof.**
1. Maps from X into the discrete corner factor through ʃX ≃ S¹, so they are free loops in the corner.
2. The corner is connected (`ʃg-conn`). Its loop space is ♭G∞ ≃ K(♭ℝ, 1), which is also connected
   (`Ωʃg-conn`, from cards 110, 118 and 119).
3. So every free loop is merely trivial, and the class set is a point.

This is the synthetic form of "H²(S¹; ℝ) = 0": the corner is a K(♭ℝ, 2), up to the identification of
the group structure.

## Agda statements

```agda
-- CircleClasses (standing axioms only)
circle-classes : isNull S Z → (z₀ : Z) → Conn Z → Conn (z₀ ≡ z₀)
               → (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → isContr ∥ (X → Z) ∥₂
loops-trivial  : (z₀ : Z) → Conn Z → Conn (z₀ ≡ z₀) → (h : S¹ → Z) → ∥ h ≡ (λ _ → z₀) ∥₁
Corner.ʃloop     : (q : Path (ʃ BG) ∣ pt ∣ ∣ pt ∣) → ∥ Σ[ l ∈ pt ≡ pt ] cong ∣_∣ l ≡ q ∥₁
Corner.BG∞-conn  : Conn BG∞          -- BG∞ = fib(BG → ʃBG), any crisp pointed connected BG
Corner.ʃg-conn   : Conn (ʃ g)        -- via ʃg ≃ ♭BG∞ (card 110) and ♭-Conn
S¹-null : isNull S S¹                ʃS¹≃S¹ : ʃ S¹ ≃ S¹
deg : ∥ (S¹ → S¹) ∥₂ → ℤ            deg-id : deg ∣ id ∣₂ ≡ pos 1     deg-const : … ≡ pos 0
S¹-classes-nontrivial : ¬ (∣ (λ x → x) ∣₂ ≡ ∣ (λ _ → base) ∣₂)
S¹-not-contr          : ¬ isContr ∥ (S¹ → S¹) ∥₂

-- DeRhamU1 (U(1) level; HL = hexagon of Ω²Y₄ = B(BU(1)_conn))
ΠdR = ʃ HL.g                         -- P1's Π♭_dR Ê_ω
ʃg-conn   : Conn ΠdR
ΩΠdR≃K♭R  : (ΠdR₀ ≡ ΠdR₀) ≃ K(♭ℝ, 1)
Ωʃg-conn  : Conn (ΠdR₀ ≡ ΠdR₀)
classes-trivial     : (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → isContr ∥ (X → ΠdR) ∥₂     -- **the clause**
class-group-trivial : (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → isContr (fst (Cl X 0 C.CG.ʃg∙))
classes-S¹ : isContr ∥ (S¹ → ΠdR) ∥₂
classes-U1 : isContr ∥ (fst U1 → ΠdR) ∥₂                                       -- X = R/ℤ
corner-not-contr : ¬ isContr ΠdR
```

## Library and repository results used

- **Repository.**
  - `Hexagon.ʃg≃♭BG∞` and `Ωʃg≃♭G∞` (card 110);
  - `Deloop.Ωʃ`, `Ωʃ-σ` ([My] Lemma 2.4.1);
  - `FlatConn.♭-Conn`;
  - `HexagonLink.♭G∞-link` (card 119);
  - `FlatHolonomyJ.K♭R≃♭G∞` (card 118);
  - `ClassesU1.βʃg` (card 116);
  - `CircleU1.ʃU1≃S¹` (card 106);
  - `Discrete.isEquiv-εS¹`.
- **agda/cubical.**
  - `Cubical.HITs.Nullification`;
  - `Cubical.HITs.S1`: `winding`, `basechange2⁻`, `toPropElim`;
  - `Cubical.Homotopy.EilenbergMacLane.Properties`: `ΩEM₁Iso`, `isConnectedEM₁`.

## Non-vacuity

- **The corner is not trivial** (`corner-not-contr`). Π♭_dR Ê_ω is not contractible: its loop space
  is K(♭ℝ, 1), and Ω K(♭ℝ, 1) ≃ ♭ℝ has 0 ≠ 1 by characteristic 0. So the vanishing is a fact about
  maps out of the circle, not about the target. Classes at a point are trivial too, but at the
  circle they could a priori be π₁ of the corner, which is 0 here only because Ω(corner) is
  connected.
- **The degree-2 hypothesis is used** (`S¹-classes-nontrivial`). Z = S¹ meets every hypothesis of
  `circle-classes` except "Ω Z connected": it is discrete (`S¹-null`), connected, and X = S¹ has
  ʃS¹ ≃ S¹. The conclusion fails there, since the degree separates the identity from the constant
  map. That is H¹(S¹; ℤ) ≠ 0 at the corner ʃG ≃ S¹. So the lemma uses exactly that Π♭_dR Ê_ω sits
  one degree higher, where P1's group is H², not H¹.
- **The test objects exist.** X = S¹ (`classes-S¹`) and the crisp circle R/ℤ (`classes-U1`, through
  card 106's ʃ(R/ℤ) ≃ S¹).

## Differences from the paper

1. **Only the U(1) clause.** The closed-manifold clause still needs de Rham's theorem ([My]
   Conjecture 3.3.8, open) and stays a cited-hypothesis row. Since Step 1 the U(1) clause's
   conclusion is proved too: q = σg is surjective on classes at every circle test object
   (`q-surjective`, `DeRhamU1Lift.agda`).
2. **"This group is H²(S¹; ℝ)".** Since Step 1 the corner is identified with K(♭ℝ, 2) as a pointed
   type (`ΠdR≃K♭R₂`, by card 96's EM recognition). The loop-space equivalence is re-pointed by a
   translation in the abelian H-space K(♭ℝ, 1). So π₀(X → Π♭_dR Ê_ω) = H²(X; ♭ℝ) by definition.
   P1's ℝ is ♭ℝ, ℝ with the discrete topology.
3. **Over C_N.** The test object is the circle that realizes C_N (S¹), or the smooth circle R/ℤ. The
   general lemma holds for every X with ʃX ≃ S¹.
4. **The form classifiers.** BU(1)_conn is defined from the cited form classifiers (card 109), so
   the instance depends on them, as do the other counted U(1) rows (cards 116–120). The Stage 24
   survey said "no form classifiers". That holds for the general lemma, not for the instance.

**Sign-off:** ☒ approved — 2026-11-26 (Step 1 update approved 2026-12-01)
