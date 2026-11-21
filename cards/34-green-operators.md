# Card 34 — Finite Green's operators

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.2, Lem "Finite Green's Operators" (lem:dec-hodge). Stage 4 brief,
item b.

**Lean files:** `SRFormal/SDR/Green.lean` (abstract), `SRFormal/SDR/Graph.lean` (on a graph)

## Paper statement (plain language)

G₀ := (Δ₀ + pr_ℋ⁰)⁻¹ − pr_ℋ⁰ and G₁ := (Δ₁ + pr_ℋ¹)⁻¹ − pr_ℋ¹ are well defined and symmetric,
and G₀Δ₀ = Δ₀G₀ = id − pr_ℋ⁰, G₁Δ₁ = Δ₁G₁ = id − pr_ℋ¹.

## Lean statements

```lean
-- abstract: T : X →ₗ[ℝ] Y between finite-dimensional real inner product spaces
lap T := T† ∘ T;  harm T := orthogonal projection onto ker T
noncomputable def lapHarmEquiv (T) : X ≃ₗ[ℝ] X        -- Δ + pr, invertible
noncomputable def green (T) : X →ₗ[ℝ] X := (Δ + pr)⁻¹ - pr
theorem green_lap (x) : green T (lap T x) = x - harm T x
theorem lap_green (x) : lap T (green T x) = x - harm T x
theorem green_isSymmetric : (green T).IsSymmetric
theorem ker_lap : ker (lap T) = ker T

-- on a graph: G0 := green d,  G1 := green d*
theorem lap0_add_pr0_bijective : Function.Bijective (G.lap0 + G.pr0)
theorem lap1_add_pr1_bijective : Function.Bijective (G.lap1 + G.pr1)
theorem G0_lap0 (φ) : G.G0 (G.lap0 φ) = φ - G.pr0 φ
theorem lap0_G0 (φ) : G.lap0 (G.G0 φ) = φ - G.pr0 φ
theorem G0_isSymmetric : G.G0.IsSymmetric
theorem G1_lap1 (A) : G.G1 (G.lap1 A) = A - G.pr1 A
theorem lap1_G1 (A) : G.lap1 (G.G1 A) = A - G.pr1 A
theorem G1_isSymmetric : G.G1.IsSymmetric
```

## Differences from the paper

1. **Proved once, abstractly.** The lemma is proved for any linear map T between
   finite-dimensional real inner product spaces, and applied with T = d (G₀) and T = d* (G₁).
2. **A different proof of invertibility.** The paper uses the spectral theorem. The Lean shows
   that Δ + pr is injective, by ⟨Δx, x⟩ = ‖Tx‖² and pr Δ = 0, and then uses finite dimension.
   No spectral decomposition is needed.

**Sign-off:** ☐ approved ☐ changes requested
