# Card 56 — The residual carries the obstruction

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3.4, Thm "The residual" (thm:counit), eq. (counit). Stage 6 brief,
item c.

**Lean file:** `SRFormal/Classes/Basic.lean`

## Paper statement (plain language)

ε_O := θ(O) − h(ch(A(O))) = θ(O − S_h A(O)) ∈ ker q = im d. It is the curvature of the deviation
O − S_h A(O), it determines that deviation up to J, and it vanishes iff O − S_h A(O) ∈ J.

## Lean statements

```lean
def residual (σ) (O : Be) : F := θ O - σ.h (ch (A O))
theorem residual_eq (S) (O) : residual σ O = θ (O - S.S (A O))
theorem residual_mem (O) : q (residual σ O) = 0 ∧ residual σ O ∈ d.range
theorem residual_determines (S) (O O') (h : residual σ O = residual σ O') :
    (O - S.S (A O)) - (O' - S.S (A O')) ∈ H.J
theorem residual_eq_zero_iff (S) (O) : residual σ O = 0 ↔ O - S.S (A O) ∈ H.J
```

## Differences from the paper

1. **"Determines the deviation up to J"** is stated as: two classes with the same residual have
   deviations that differ by an element of J.
2. **The de Rham reading** (the exact part of F_A after harmonic projection) is not formalized.

**Sign-off:** ☐ approved ☐ changes requested
