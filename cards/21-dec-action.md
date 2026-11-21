# Card 21 — The DEC action and the vanishing cross term

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.4, eq. (DEC-action) and the decomposition
S[A⁽ⁿ⁾ + i dφ] = ½‖A⁽ⁿ⁾‖² + S_DEC[φ]. Stage 3 brief, item d.

**Lean file:** `SRFormal/U1/Action.lean`

Conventions for all U(1) cards (16–31): `N` is a natural number with `0 < N`, written
`[NeZero N]`. Vertices and edges are `Fin N`, with `+` and `−` taken mod N. Edge j runs from
vertex j to vertex j+1.

**Connections.** A 𝔲(1)-valued 1-cochain A = i·a is recorded by its real coefficient
a : Fin N → ℝ (𝔲(1) = iℝ ≅ ℝ). So ‖A‖² = Σ_j a_j², and A + i dφ is a + dφ.

## Paper statement (plain language)

The DEC action is S_DEC[φ] = ½ Σ_j (φ_{j+1} − φ_j)² = ½ φᵀΔ₀φ. The gauge action is
S[A] = ½‖A‖². Since A⁽ⁿ⁾ is harmonic and im d ⟂ ker dᵀ, the cross term vanishes:
S[A⁽ⁿ⁾ + i dφ] = ½‖A⁽ⁿ⁾‖² + S_DEC[φ].

## Lean statements

```lean
noncomputable def actionDEC (φ : Fin N → ℝ) : ℝ := (1 / 2) * ∑ j, (φ (j + 1) - φ j) ^ 2
noncomputable def action (a : Fin N → ℝ) : ℝ := (1 / 2) * ∑ j, a j ^ 2
noncomputable def windingConn (N : ℕ) (n : ℤ) : Fin N → ℝ := const N (2 * π * n / N)   -- A⁽ⁿ⁾

theorem sum_sq_eq_lap0 (φ) : ∑ j, (φ (j + 1) - φ j) ^ 2 = φ ⬝ᵥ (lap0 N ℝ *ᵥ φ)
theorem actionDEC_eq (φ) : actionDEC φ = (1 / 2) * (φ ⬝ᵥ (lap0 N ℝ *ᵥ φ))
theorem lap0_nonneg (φ) : 0 ≤ φ ⬝ᵥ (lap0 N ℝ *ᵥ φ)
theorem windingConn_harmonic (n) : (incidence N ℝ)ᵀ *ᵥ windingConn N n = 0
theorem action_harmonic_add_exact (h φ) (hh : (incidence N ℝ)ᵀ *ᵥ h = 0) :
    action (h + incidence N ℝ *ᵥ φ) = action h + actionDEC φ
theorem action_windingConn_add_exact (n φ) :
    action (windingConn N n + incidence N ℝ *ᵥ φ) = action (windingConn N n) + actionDEC φ
```

## Differences from the paper

1. **Both normalizations.** The brief writes Σ_j(φ_{j+1} − φ_j)² = φᵀΔ₀φ, while the paper
   writes the same identity with ½ on both sides. Both are proved (`sum_sq_eq_lap0`,
   `actionDEC_eq`).
2. **Real coefficients.** As explained above, connections are recorded by their real
   coefficient. The factor i in A⁽ⁿ⁾ + i dφ is absorbed by that convention.
3. **More general cross term.** The vanishing of the cross term is proved for every harmonic h,
   and then specialized to A⁽ⁿ⁾.

**Sign-off:** ☐ approved ☐ changes requested
