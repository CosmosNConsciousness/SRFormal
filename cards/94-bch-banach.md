# Card 94 — Plaquette holonomy with an O(t³) remainder in a Banach algebra

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Prop "Plaquette holonomy and the discrete Maurer–Cartan expression"
(prop:bch): "exactly through second order in A, log U_x = ℓ₁(A)(x) + ½ℓ₂(A,A)(x) +
½[A(a)+A(b), ℓ₁(A)(x)] + O(A³)", and the correction "is of third order in the lattice spacing
under the scaling A = εA_μ". Stage 9 brief, item 8.

**Lean file:** `SRFormal/HDA/BCHBanach.lean`

## Paper statement (plain language)

For the plaquette holonomy U_x = e^{A(a)} e^{A(b)} e^{−A(a')} e^{−A(b')}, the logarithm agrees with
the second-order expression up to terms of third order in A.

## Lean statements

```lean
-- 𝔸 a complete normed ℝ-algebra, a Lie algebra by the commutator; exp the true exponential
theorem exp_taylor2 : (fun y : 𝔸 => exp y - (1 + y + 2⁻¹ • (y * y))) =O[𝓝 0] fun y => ‖y‖ ^ 3
def Expands (f : ℝ → 𝔸) (a b : 𝔸) : Prop :=
  (fun t => f t - (1 + t • a + t ^ 2 • b)) =O[𝓝 0] fun t => t ^ 3
theorem Expands.mul : Expands f a b → Expands g c d → Expands (f * g) (a + c) (b + d + a * c)
theorem expands_exp (a b) : Expands (fun t => exp (t • a + t ^ 2 • b)) a (b + 2⁻¹ • (a * a))
theorem expands_exp_smul (X) : Expands (fun t => exp (t • X)) X (2⁻¹ • (X * X))
theorem bch4 (X₁ X₂ X₃ X₄) :          -- BCH to second order with an O(t³) remainder
  (fun t => exp (t•X₁) * exp (t•X₂) * exp (t•X₃) * exp (t•X₄)
      - exp (t • (X₁+X₂+X₃+X₄) + t^2 • (2⁻¹ • Σ_{i<j} ⁅Xᵢ, Xⱼ⁆))) =O[𝓝 0] fun t => t ^ 3
def holonomyExp (A : P.X 1 → 𝔸) (x : P.X 2) : 𝔸   -- exp (A a) * exp (A b) * exp (−A a') * exp (−A b')
theorem bch_banach (A) (x) :
  (fun t : ℝ => P.holonomyExp (t • A) x - exp (P.d1 (t•A) x + 2⁻¹ • P.l11 ℝ (t•A) (t•A) x
        + 2⁻¹ • ⁅(t•A) (ea x) + (t•A) (eb x), P.d1 (t•A) x⁆)) =O[𝓝 0] fun t => t ^ 3
```

## Library results used

- Mathlib `Mathlib.Analysis.Normed.Algebra.Exponential`: `expSeries_radius_eq_top`,
  `hasFPowerSeriesAt_exp_zero_of_radius_pos`, `expSeries_apply_eq`.
- Mathlib `Mathlib.Analysis.Analytic.Basic`: `HasFPowerSeriesAt.isBigO_sub_partialSum_pow`
  (Taylor's formula, big-O form).
- Mathlib `Asymptotics`: `IsBigO.mul`, `IsBigO.add`, `comp_tendsto`, `Tendsto.isBigO_one`.

## Differences from the paper

1. **Exponential form.** Mathlib has no logarithm on a general Banach algebra, so
   "log U_x = Y + O(A³)" is stated as U_x − exp(Y) = O(·³). Near A = 0 the two are equivalent,
   because exp is a local diffeomorphism at 0 with derivative the identity.
2. **Along the paper's scaling.** The remainder is O(t³) along A ↦ tA, which is the scaling
   A = εA_μ that the paper uses for "third order in the lattice spacing". A uniform bound in ‖A‖
   over all directions is not stated.
3. **Adds a row:** "P2 Prop bch, the O(A³) claim". Card 75 keeps the exact identity where cubic
   terms vanish.
4. The remark that ℓ₁(A)(x) = O(ε²) under the scaling is not formalized.

**Sign-off:** ☒ approved — 2026-11-22
