# Card 131 — P3 Cor "Resolution of the Witness Claim" at U(1)

**Status:** proved, at the U(1) level, with the corner K(ℤ,2). Checked with
`--cubical --safe --guardedness`. No postulates. Class (a) content.

**Paper reference:** P3 Cor spectrum-as-witness-resolution: "By Theorem type-evaluation and the
Charge-as-Witness Theorems charge-witness and charge-witness-general, the charge extracted by
Spectral Realization is the witness that cancels the obstruction class at each step of the tower
(eq. tower), as [P1 §3.4.2] claims." Stage 17, item (d).

**Agda file:** `agda/SRFormal/ReturnPath.agda` (with card 127)

## Agda statement

```agda
witness : (n : ℤ)
  → (charge (θ∙ n) ≡ n)                                   -- the extracted charge of θ⁽ⁿ⁾ is n
  × (∣ sym (σ (θ∙ n)) ∣₂ ≡ Φf (- n))                        -- its witness Φ(−n) is the return 2-cell
  × (·π 1 ∣ η̄ (θ∙ n) ∣₂ ∣ sym (σ (θ∙ n)) ∣₂ ≡ 1π 2)        -- which cancels the obstruction
```

## Non-vacuity

- **The charge is computed, not assumed.** "charge (θ⁽ⁿ⁾) ≡ n" goes through card 85's class
  equation [σ] = [η]_O (the suspension isomorphism) and card 82's `charge-θ` (the winding number
  of θ⁽ⁿ⁾ is n).
- **The cancellation is card 85's Step 3** for that g. If the charge were read off σ alone, it
  would not say that the obstruction η̄ is cancelled.

## Differences from the paper

1. **One step: the U(1) level,** with the shape corner K(ℤ,2). "At each step of the tower" needs a
   hexagon per level, which exists only at U(1) (card 126).
2. **Theorem type-evaluation** is Lean card 30: the integer computed from the lift. The Agda
   charge here is the class of θ⁽ⁿ⁾ in H¹(S¹), which card 82 identifies with the winding number.
   The two are a cross-system correspondence.
3. **Axioms used:** none.

**Sign-off:** ☐ approved ☐ changes requested
