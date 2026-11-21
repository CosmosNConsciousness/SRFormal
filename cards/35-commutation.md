# Card 35 — Commutation of d with the Green's operators

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.2, Lem "Commutation" (lem:dec-commutation). Stage 4 brief, item b.

**Lean files:** `SRFormal/SDR/Green.lean`, `SRFormal/SDR/Graph.lean`

## Paper statement (plain language)

dG₀ = G₁d and d*G₁ = G₀d*.

## Lean statements

```lean
theorem T_green (x) : T (green T x) = green T.adjoint (T x)           -- abstract
theorem adjoint_green (y) : T.adjoint (green T.adjoint y) = green T (T.adjoint y)
theorem d_G0 (φ) : G.d (G.G0 φ) = G.G1 (G.d φ)
theorem dstar_G1 (A) : G.dstar (G.G1 A) = G.G0 (G.dstar A)
```

## Differences from the paper

1. **A different proof.** The paper argues eigenspace by eigenspace. The Lean shows
   d(Δ₀ + pr_ℋ⁰) = (Δ₁ + pr_ℋ¹)d (using d pr_ℋ⁰ = 0 and pr_ℋ¹ d = 0), so the inverses intertwine
   d as well. The second identity is the first applied to d*, not obtained by taking adjoints.

**Sign-off:** ☐ approved ☐ changes requested
