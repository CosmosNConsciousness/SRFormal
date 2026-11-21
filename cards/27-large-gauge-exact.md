# Card 27 — The large gauge exact sequence

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Thm 6.13 ("Large Gauge Exact Sequence"), eq. (les). Stage 3 brief,
item f.

**Lean file:** `SRFormal/U1/Gauge.lean`

## Paper statement (plain language)

There is a short exact sequence of abelian groups 0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1, where the first
map is n ↦ A⁽ⁿ⁾, the second is Hol, and ℋ¹⊗𝔲(1) ≅ ℝ by t ↦ A(t). Under τ = Nt/2π it is the
covering sequence ℤ → ℝ → U(1), τ ↦ e^{2πiτ}: the winding sectors are exactly ker Hol, and
A⁽ⁿ⁾ has τ = n.

## Lean statements

```lean
noncomputable def sectorHom (N : ℕ) : ℤ →+ ℝ                 -- n ↦ 2πn/N, i.e. n ↦ A⁽ⁿ⁾
noncomputable def holHom (N : ℕ) : ℝ →+ Additive Circle       -- t ↦ e^{iNt}
theorem sectorHom_apply (n) : sectorHom N n = 2 * π * n / N
theorem const_sectorHom (n) : const N (sectorHom N n) = windingConn N n
theorem holHom_eq_hol (t) : toMul (holHom N t) = hol (const N t)

theorem large_gauge_exact :
    Function.Injective (sectorHom N) ∧ (sectorHom N).range = (holHom N).ker ∧
      Function.Surjective (holHom N)
theorem holHom_eq_zero_iff (t) : holHom N t = 0 ↔ ∃ n : ℤ, t = sectorHom N n
theorem holHom_covering (t) : toMul (holHom N t) = Circle.exp (2 * π * (N * t / (2 * π)))
theorem tau_sectorHom (n) : (N : ℝ) * sectorHom N n / (2 * π) = n
theorem hol_eq_one_iff_windingConn (t) : hol (const N t) = 1 ↔ ∃ n, const N t = windingConn N n
```

## Differences from the paper

1. **ℋ¹⊗𝔲(1) is ℝ.** As in the paper (eq. At), the harmonic connections are identified with ℝ
   by their coefficient t. `const_sectorHom` and `holHom_eq_hol` connect the maps on ℝ to the
   connections A⁽ⁿ⁾ and their holonomy. `hol_eq_one_iff_windingConn` states "the winding
   sectors are ker Hol" directly on harmonic connections.
2. **U(1) is written additively.** For the exact sequence, Hol is a homomorphism into
   `Additive Circle`, so ker Hol is the set of t with Hol(t) = 1.
3. **"Identical term for term" is stated as two formulas.** Hol(t) = e^{2πiτ} with τ = Nt/2π,
   and τ = n at A⁽ⁿ⁾. The covering sequence of P1 §4.1 itself is card 31.

**Sign-off:** ☐ approved ☐ changes requested
