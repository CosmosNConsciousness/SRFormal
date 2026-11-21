# Card 20 — The continuum limit of the spectrum

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.8, eq. (continuum-limit-spectrum). Stage 3 brief, item c.

**Lean file:** `SRFormal/U1/Spectrum.lean`

## Paper statement (plain language)

With lattice spacing a = 2π/N, the rescaled eigenvalue a⁻²λ_k = (N²/4π²)·4 sin²(πk/N) tends to
k² as N → ∞ with k fixed.

## Lean statement

```lean
theorem tendsto_eigenvalue_rescaled (k : ℤ) :
    Tendsto (fun N : ℕ => ((N : ℝ) / (2 * π)) ^ 2 * eigenvalue N k) atTop (𝓝 ((k : ℝ) ^ 2))
```

## Differences from the paper

1. **Pointwise in k only.** This is the eigenvalue statement, as the paper says ("the
   convergence is pointwise in k"). The operator statement in P1 §4.3, that a⁻²Δ₀ converges to
   −d²/dθ² on S¹ in the strong resolvent sense, is not formalized.
2. **k is any integer.** Negative k is allowed, matching the symmetric indexing of P1 §4.8.

**Sign-off:** ☐ approved ☐ changes requested
