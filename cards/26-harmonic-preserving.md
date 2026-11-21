# Card 26 — Harmonic-preserving gauge transformations

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Prop 6.11 ("Harmonic-preserving gauge transformations"), eq.
(gauge-action). Stage 3 brief, item f.

**Lean file:** `SRFormal/U1/Gauge.lean`

## Paper statement (plain language)

A gauge transformation θ maps every harmonic connection A(t) to a harmonic connection iff
θ_{j+1} − θ_j is independent of j, i.e. θ_j = θ_0 + jδ. Then δ = 2πw(θ)/N and
θ·A(t) = A(t + 2πw(θ)/N). For each m, θ⁽ᵐ⁾_j = 2πmj/N is harmonic-preserving with winding m, and
m ↦ θ⁽ᵐ⁾ is an injective homomorphism ℤ → 𝒢 that splits w.

## Lean statements

```lean
theorem harmonic_preserving_iff (θ : gaugeGroup N) :
    (∀ t : ℝ, (incidence N ℝ)ᵀ *ᵥ gaugeAct θ (const N t) = 0) ↔
      ∃ δ : ℝ, ∀ j : ℤ, θ j = θ 0 + j * δ
theorem harmonic_preserving_delta (θ) (hδ : ∀ j, θ j = θ 0 + j * δ) : δ = 2 * π * winding θ / N
theorem harmonic_preserving_act (θ) (hδ : …) (t : ℝ) :
    gaugeAct θ (const N t) = const N (t + 2 * π * winding θ / N)

noncomputable def thetaM (N : ℕ) (m : ℤ) : ℤ → ℝ := fun j => 2 * π * m * j / N
noncomputable def thetaHom (N : ℕ) [NeZero N] : ℤ →+ gaugeGroup N           -- m ↦ θ⁽ᵐ⁾
theorem thetaM_harmonic_preserving (m) : ∀ j, thetaM N m j = thetaM N m 0 + j * (2 * π * m / N)
theorem winding_thetaHom (m) : winding (thetaHom N m) = m
theorem thetaHom_injective : Function.Injective (thetaHom N)
theorem windingHom_comp_thetaHom : (windingHom N).comp (thetaHom N) = AddMonoidHom.id ℤ
theorem thetaM_act_const (m) (t) : gaugeAct (thetaM N m) (const N t) = const N (t + 2 * π * m / N)
```

## Differences from the paper

1. **"Harmonic" means dᵀa = 0.** By card 17 this is the same as being constant, i.e. of the
   form A(t).
2. **"Independent of j" is proved for all j ∈ ℤ.** The hypothesis only gives constant
   increments on the edges 0, …, N−1. The periodicity of θ then extends this to every integer,
   which gives θ_j = θ_0 + jδ for all j ∈ ℤ.

**Sign-off:** ☐ approved ☐ changes requested
