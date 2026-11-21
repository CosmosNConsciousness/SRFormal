# Card 25 — Holonomy is fully gauge invariant

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Prop 6.12 ("Holonomy is fully gauge-invariant"); P2 Rem 6.15 (small
gauge transformations shift by exact cochains). Stage 3 brief, item e.

**Lean file:** `SRFormal/U1/Gauge.lean`

## Paper statement (plain language)

A gauge transformation acts by A_j ↦ A_j + i(θ_{j+1} − θ_j). For every gauge transformation,
small or large, the total Σ_j A_j changes by i(θ_N − θ_0) = 2πi·w(θ), so the holonomy does not
change.

## Lean statements

```lean
def incr (N : ℕ) (θ : ℤ → ℝ) : Fin N → ℝ := fun j => θ (j.val + 1) - θ j.val
def gaugeAct (θ : ℤ → ℝ) (a : Fin N → ℝ) : Fin N → ℝ := a + incr N θ

theorem sum_incr (θ) : ∑ j, incr N θ j = θ N - θ 0
theorem sum_incr_gauge (θ : gaugeGroup N) : ∑ j, incr N θ j = 2 * π * winding θ
theorem hol_gaugeAct (θ : gaugeGroup N) (a) : hol (gaugeAct θ a) = hol a

-- the finer statement behind it
theorem incr_small (θ) (hθ : winding θ = 0) : incr N θ = incidence N ℝ *ᵥ (fun j => θ j.val)
theorem incr_eq_exact_add (θ) : ∃ φ, incr N θ = incidence N ℝ *ᵥ φ + windingConn N (winding θ)
theorem harmonicProj_gaugeAct (θ) (a) :
    harmonicProj (gaugeAct θ a) = harmonicProj a + windingConn N (winding θ)
theorem harmonicProj_gaugeAct_small (θ) (hθ : winding θ = 0) (a) :
    harmonicProj (gaugeAct θ a) = harmonicProj a
```

## Differences from the paper

1. **Edges use the lift.** The action on edge j ∈ {0, …, N−1} uses θ at the integers j and
   j+1, as in the paper. (Because θ_{j+N} − θ_j is constant, the increments are N-periodic, so
   any other window gives the same result.)
2. **Extra results.** A small gauge transformation shifts a connection by an exact cochain dφ,
   and a general one shifts it by dφ + A⁽ʷ⁾. So the harmonic part moves by the winding
   background A⁽ʷ⁽θ⁾⁾. The paper says this in words (Rem 6.15). It is what makes holonomy
   invariance and Prop 6.11 fit together.

**Sign-off:** ☐ approved ☐ changes requested
