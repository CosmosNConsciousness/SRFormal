# Card 150 — P3 Rem "Computational Interpretation of Compactification": π₀Map(D, K(ℤ,2)) is a point

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion`. No postulates. Class
(a) content. It uses the standing cohesion axioms only, through card 108's ʃBU(1) ≃∙ K(ℤ,2).

**Paper reference:** P3 Rem rem:compactification-halting: "Without it there is no invariant to
report: $D\cong\mathbb{R}^2$ is contractible, so $\mathrm{Map}(D,K(\mathbb{Z},2))\simeq
K(\mathbb{Z},2)$, whose set of components is a point." Step 0 audit (pending → Step 1).

**Agda file:** `agda/SRFormal/Cohesion/DiamondClasses.agda`

## Statement (plain language)

Synthetically the diamond D is the plane R × R on the line, and "contractible" means its shape is
a point. Maps from R × R into any discrete (ʃ-null) type are constant. K(ℤ,2) is discrete,
because it is the shape ʃBU(1) (card 108). So Map(D, K(ℤ,2)) ≃ K(ℤ,2), whose set of components is
a point, since K(ℤ,2) is connected.

## Agda statements

```agda
line-maps  : isNull S Z → (R → Z) ≃ Z
plane-maps : isNull S Z → (R × R → Z) ≃ Z
K₂-null    : isNull S (EM ℤAbGroup 2)
diamond-maps    : (R × R → EM ℤAbGroup 2) ≃ EM ℤAbGroup 2      -- **Map(D, K(ℤ,2)) ≃ K(ℤ,2)**
diamond-classes : isContr ∥ (R × R → EM ℤAbGroup 2) ∥₂         -- **its components: a point**
K₂-not-contr, diamond-maps-not-contr                            -- non-vacuity
```

## Non-vacuity

- **The mapping space is not trivial** (`diamond-maps-not-contr`): it is K(ℤ,2), whose π₂ is ℤ.
  Only its set of components is a point.
- **Compactification changes the answer.** At S² the components are H²(S²) ≅ ℤ (card 86). That is
  P3's point: compact support is what makes the output a non-trivial integer.

## Differences from the paper

1. **D is R × R** on the synthetic line, and "contractible" is shape-contractible.
2. **The Smyth's-dictionary reading** of the remark is interpretive, not a target (`RemarkAudit.md`).

**Sign-off:** ☒ approved — 2026-12-01
