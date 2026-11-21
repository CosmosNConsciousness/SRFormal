# Card 29 — The winding-m gauge transformation is the m-th eigenmode (P1 Lem pairing (i))

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.8, Lem "Winding–spectrum pairing" (i). Stage 3 brief, item g.

**Lean file:** `SRFormal/U1/Gauge.lean`

## Paper statement (plain language)

With θ⁽ᵐ⁾_j = 2πmj/N the lift of winding m and g⁽ᵐ⁾ = e^{iθ⁽ᵐ⁾} its vertex values,
g⁽ᵐ⁾ = √N ψ_m. The winding is carried by θ⁽ᵐ⁾; g⁽ᵐ⁾ depends on m only modulo N, and the pairing
is faithful on |m| < N/2.

## Lean statements

```lean
noncomputable def gM (N : ℕ) (m : ℤ) (j : Fin N) : ℂ := Complex.exp (thetaM N m j.val * I)

theorem gM_eq_sqrt_mul_psi (m : ℤ) : gM N m = fun j => (√N : ℂ) * psi m j
theorem gM_eq_iff (m m' : ℤ) : gM N m = gM N m' ↔ m ≡ m' [ZMOD N]
theorem gM_injective_of_abs_lt (hm : 2 * |m| < N) (hm' : 2 * |m'| < N)
    (h : gM N m = gM N m') : m = m'
```

## Differences from the paper

1. **A stronger form of "depends only mod N".** The Lean proves g⁽ᵐ⁾ = g⁽ᵐ'⁾ *iff*
   m ≡ m' (mod N). The "only if" direction uses the orthonormality of the ψ_m (card 19).
2. **Values in ℂ.** g⁽ᵐ⁾ is a function to ℂ, with values on the unit circle, so that it can be
   compared with ψ_m.
3. **"Faithful on |m| < N/2"** is stated as 2|m| < N. The phrase "the range in which
   a⁻²λ_m → m²" is not a separate statement (card 20 is the limit).

**Sign-off:** ☐ approved ☐ changes requested
