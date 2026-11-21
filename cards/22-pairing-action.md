# Card 22 — The action of the winding sectors (P1 Lem pairing (ii))

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.8, Lem "Winding–spectrum pairing" (ii). Stage 3 brief, item d.

**Lean files:** `SRFormal/U1/Action.lean`, `SRFormal/U1/Gauge.lean` (`backgroundField_action`)

## Paper statement (plain language)

With a = 2π/N, the winding-n harmonic background has action
S[A⁽ⁿ⁾] = ½‖A⁽ⁿ⁾‖² = 2π²n²/N = ½ N a² n². Equivalently, in terms of the lift,
½ Σ_{j=0}^{N−1} (φ⁽ⁿ⁾_{j+1} − φ⁽ⁿ⁾_j)² = ½ N (2πn/N)².

## Lean statements

```lean
theorem action_windingConn (n : ℤ) : action (windingConn N n) = 2 * π ^ 2 * n ^ 2 / N
theorem action_windingConn_lattice (n : ℤ) :
    action (windingConn N n) = (1 / 2) * N * (2 * π / N) ^ 2 * n ^ 2
theorem backgroundField_action (n : ℤ) :
    (1 / 2) * ∑ j : Fin N, (backgroundField N n j.succ - backgroundField N n j.castSucc) ^ 2 =
      action (windingConn N n)
```

## Differences from the paper

1. **The limit sentence.** "n² = lim a⁻²λ_n" is card 20, not repeated here.
2. **Real coefficients** (card 21).

**Sign-off:** ☐ approved ☐ changes requested
