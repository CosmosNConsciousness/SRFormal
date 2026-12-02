# Card 172 — P2 Main Theorem (iii) at U(1): proved, from the injectivity of ℚ

**Status:** proved. The statement dates from Step 8; the null-homotopy was added in the review of
Steps 1–9 (decision 1). It uses one extra hypothesis, the injectivity of ℚ among crisp discrete
abelian groups (`QInjective`, Cited.agda), for one divisibility step. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. The row moves from "out of reach" to
the counted rows, in the column "with an extra hypothesis".

**Paper reference:** P2 Thm thm:main (iii): "At the $U(1)$ level the composite of $\regintra$
with the rationalization $K(\mathbb Z,2)\to K(\mathbb Q,2)$ of its target is null-homotopic, in
agreement with \cite[Lem.~3.9]{Shaw2026P1}: the charge lattice $\ker(\Hol)\cong\mathbb Z$ is not
transported by $\regintra$".

**Agda files:** `agda/SRFormal/Cohesion/RationalRegulator.agda` (statement),
`agda/SRFormal/Cohesion/RationalRegulatorProof.agda` (proof), `agda/SRFormal/NullCriterion.agda`
(the generic criterion, card 174).

## Agda statements

```agda
-- RationalRegulator: for Q : AbGroup and r : AbGroupHom ℤAbGroup Q  (P2: Q = ℚ, r the inclusion)
ratK : EM∙ ℤAbGroup 2 →∙ EM∙ Q 2                       -- K(r, 2)
rationalized-reg : ΓÊ∙ →∙ EM∙ Q 2                       -- reg^intra (card 128), then ʃBU(1)_conn ≃∙ K(ℤ,2), then ratK
MainThm-iii : Type ;  MainThm-iii = rationalized-reg ≡ const∙ ΓÊ∙ (EM∙ Q 2)
rationalized-reg-π₁-target : isContr (π 1 (EM∙ Q 2))
rationalized-reg-π-source : (k : ℕ) → isContr (π (2 + k) ΓÊ∙)     -- card 128

-- RationalRegulatorProof: module parameter (@♭ qinj : QInjective), besides those of RationalRegulator
MainThm-iii-holds : (r : AbGroupHom ℤAbGroup ℚAb) → ∥ MainThm-iii ℚAb r ∥₁
```

`QInjective` (Cited.agda): for crisp abelian groups B, E whose underlying types are discrete
(♭-modal), a crisp injective homomorphism i : B → E and any homomorphism f : B → ℚ, there merely is
a homomorphism g : E → ℚ with g ∘ i = f.

## Proof

1. The composite factors as Γ(♭Ê) = ♭BU(1)_conn → ♭BU(1) → K(ℚ,2), u ↦ K(r,2)(h ∣ε u∣), with
   h : ʃBU(1) ≃ K(ℤ,2) (card 108). Precomposed with K(♭U(1),1) ≃ ♭BU(1) (card 118) it is a map
   f : K(♭U(1),1) → K(ℚ,2). It is enough to show f null (`H`).
2. On the cover K(♭ℝ,1) → K(♭U(1),1), f is null (`N`): ♭ is natural in crisp homomorphisms
   (card 118), ε is natural, and ʃBℝ is contractible (card 108).
3. The kernel of ♭ℝ → ♭U(1) is ♭ℤ (card 107). On it, the null-homotopy of step 2 gives a
   homomorphism λ : ♭ℤ → Ω(fibre) ≅ Ω²K(ℚ,2) ≅ ℚ (`λℚ`).
4. **The divisibility step.** `QInjective`, applied to ♭ℤ ↪ ♭ℝ (both ♭-modal), extends λ to
   ♭ℝ → ℚ (`ext`). This is the only use of the parameter.
5. By the null criterion (card 174), f is null. Pointed null follows because K(ℚ,2) is
   homogeneous.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `ratK`, `rationalized-reg` | (b) | "the composite of reg^intra with the rationalization K(ℤ,2) → K(ℚ,2) of its target" |
| `MainThm-iii`, `MainThm-iii-holds` | (a) | "is null-homotopic" |
| `rationalized-reg-π₁-target`, `rationalized-reg-π-source` | (c) | the composite is zero on every homotopy group (true of any map of this shape) |

**Non-vacuity.** `QInjective` holds in the model (see below), so the theorem is not vacuous. The
other parameters are those of card 128. The conclusion is not automatic: zero on homotopy groups
does not imply null for maps out of K(A,1) into K(ℚ,2), since H²(K(♭U(1),1); ℚ) need not vanish.
Here it is null because the extension of ♭U(1) by ℚ splits.

## The extra hypothesis (decision 1 of the review of Steps 1–9)

- **Statement.** ℚ is injective among crisp discrete abelian groups: every homomorphism B → ℚ
  extends along a crisp inclusion B ⊆ E.
- **Source.** Baer's theorem: R. Baer, "Abelian groups that are direct summands of every
  containing abelian group", Bull. AMS 46 (1940). A divisible group is injective. The proof uses
  Zorn's lemma.
- **Model.** In the model, crisp discrete abelian groups are ordinary abelian groups of the
  classical metatheory, where choice holds. So the parameter holds there.
- **Scope.** It is a module parameter of `RationalRegulatorProof.agda` only, recorded with the
  other axioms (README, Foundations). It is used once, for the divisibility step 4.
- **No choice-free version exists.** The extension needed here is a homomorphism φ : ♭ℝ → ℚ with
  φ(1) = 1. Any such φ is necessarily non-constructive: without choice, ℝ as a ℚ-vector space has
  no definable ℚ-linear functional with φ(1) = 1.

## Differences from the paper

1. **r is any homomorphism ℤ → ℚ.** The cubical library has ℚ as a commutative ring but no
   homomorphism ℤ → ℚ. The theorem holds for every r, so in particular for the inclusion.
2. **Merely null.** The null-homotopy is a mere existence (∥ MainThm-iii ℚAb r ∥₁), because
   `QInjective` gives the extension merely. "Null-homotopic" in the paper is a property, so this is
   the paper's claim.

**Sign-off:** ☒ approved — 2026-12-02 (statement); proof from `QInjective` added 2026-12-02
