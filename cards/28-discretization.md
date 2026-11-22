# Card 28 — Discretization by large gauge equivalence

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Cor 6.14 ("Discretization by large gauge equivalence"). Stage 3 brief,
item f.

**Lean file:** `SRFormal/U1/Gauge.lean`

## Paper statement (plain language)

The quotient of ℋ¹⊗𝔲(1) by the action of the harmonic-preserving subgroup {θ⁽ᵐ⁾} ≅ ℤ is U(1),
matching the flat moduli Hom(π₁(C_N), U(1)). The winding sectors are exactly the orbit of the
trivial connection A⁽⁰⁾ = 0, and this orbit is ker Hol. So the winding sectors form a lattice
acting by translation, and the quotient by it is the continuum U(1).

## Lean statements

```lean
theorem ker_holHom : (holHom N).ker = AddSubgroup.zmultiples (2 * π / N)
noncomputable def harmonicQuotientEquiv (N : ℕ) [NeZero N] :
    ℝ ⧸ AddSubgroup.zmultiples (2 * π / N) ≃+ Additive Circle
theorem same_orbit_iff_hol (s t : ℝ) :
    (∃ m : ℤ, gaugeAct (thetaM N m) (const N s) = const N t) ↔ hol (const N s) = hol (const N t)
theorem orbit_zero_iff (t : ℝ) :
    (∃ m : ℤ, gaugeAct (thetaM N m) (const N 0) = const N t) ↔ ∃ n : ℤ, const N t = windingConn N n
noncomputable def flatModuliEquiv : (Multiplicative ℤ →* Circle) ≃ Circle
```

## Differences from the paper

1. **The quotient is by the lattice (2π/N)ℤ.** By card 26, θ⁽ᵐ⁾ acts on A(t) by
   t ↦ t + 2πm/N, so its orbits are the cosets of (2π/N)ℤ. `same_orbit_iff_hol` proves that two
   harmonic connections are in the same orbit iff they have the same holonomy, and
   `harmonicQuotientEquiv` is the resulting isomorphism with U(1).
2. **The flat moduli.** The Lean gives Hom(ℤ, U(1)) ≅ U(1) (Mathlib's `zpowersHom`). It does
   not formalize π₁(C_N) ≅ ℤ for the graph C_N. The classical π₁(S¹) ≅ ℤ is card 31. **Closed in
   Cubical Agda:** Agda card 91 proves |C_N| ≃ S¹, so π₁(C_N) ≅ ℤ (Stage 9).

**Sign-off:** ☒ approved — 2026-11-21
