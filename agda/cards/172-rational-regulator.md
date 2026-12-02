# Card 172 — P2 Main Theorem (iii) at U(1): stated

**Status:** stated, with the homotopy-group part proved. The null-homotopy is not proved. Checked
with `--cubical --safe --guardedness --cohesion`. No postulates. The row stays in "out of reach",
now with a formal statement. Step 8 of the build order (rational).

**Paper reference:** P2 Thm thm:main (iii): "At the $U(1)$ level the composite of $\regintra$
with the rationalization $K(\mathbb Z,2)\to K(\mathbb Q,2)$ of its target is null-homotopic, in
agreement with \cite[Lem.~3.9]{Shaw2026P1}: the charge lattice $\ker(\Hol)\cong\mathbb Z$ is not
transported by $\regintra$".

**Agda file:** `agda/SRFormal/Cohesion/RationalRegulator.agda`

## Agda statements

```agda
-- for Q : AbGroup and r : AbGroupHom ℤAbGroup Q  (P2: Q = ℚ, r the inclusion)
ratK : EM∙ ℤAbGroup 2 →∙ EM∙ Q 2                       -- K(r, 2)
rationalized-reg : ΓÊ∙ →∙ EM∙ Q 2                       -- reg^intra (card 128), then ʃBU(1)_conn ≃∙ K(ℤ,2), then ratK
MainThm-iii : Type ;  MainThm-iii = rationalized-reg ≡ const∙ ΓÊ∙ (EM∙ Q 2)
rationalized-reg-π₁-target : isContr (π 1 (EM∙ Q 2))
rationalized-reg-π-source : (k : ℕ) → isContr (π (2 + k) ΓÊ∙)     -- card 128
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `ratK`, `rationalized-reg` | (b) | "the composite of reg^intra with the rationalization K(ℤ,2) → K(ℚ,2) of its target" |
| `MainThm-iii` | statement | "is null-homotopic" |
| `rationalized-reg-π₁-target`, `rationalized-reg-π-source` | (c) | the composite is zero on every homotopy group (true of any map of this shape) |

## Why the null-homotopy is not proved

The composite Γ(♭Ê) ≃ K(♭U(1),1) → K(ℚ,2) is classified by an extension of ♭U(1) by ℚ: the
push-out along ℤ → ℚ of 0 → ℤ → ♭ℝ → ♭U(1) → 0 (card 118's left corner). It is null iff that
extension splits.
- For ℚ this is Baer's theorem: ℚ is divisible, hence injective. Its proof uses Zorn's lemma.
- In the choice-free layer it is not available. It holds in the model.
- Proving it here needs choice as a module parameter, which would be a new hypothesis. That is a
  decision for the author.
- Zero on homotopy groups does not imply null for maps out of K(A,1) into K(ℚ,2), since
  H²(K(♭U(1),1); ℚ) need not vanish.

## Differences from the paper

1. **Q and r are parameters.** The cubical library has ℚ as a commutative ring but no
   homomorphism ℤ → ℚ. The statement is for any r.

**Sign-off:** ☒ approved — 2026-12-02
