# Card 180 — The BV Laplacian and Berezin integration on the odd model (supporting)

**Status:** proved. Built with Lean 4 and Mathlib. No `sorry`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Step 10a (b). Supporting, not counted. The row "P2 quantum BV
pushforward" stays out of reach: the pushforward and its homological perturbation are cited
(Cattaneo 2026).

**Paper reference:** P2 §sec:synthesis-HPL: "The quantum perturbation adds the BV Laplacian,
$\delta+\hbar\Delta_{\mathrm{BV}}$, and the homological perturbation it produces is the quantum BV
pushforward of \cite{Cattaneo2026}."

**Lean file:** `SRFormal/Super/BVLaplacian.lean` (on cards 137–138's super functions and
antibracket)

## Lean statements

```lean
def bvΔ C ε : 𝒪 κ P →ₗ[ℚ] 𝒪 κ P := Σ_k ε_k • (∂_{x_k} ∘ ∂_{θ_k})
theorem bvΔ_sq : bvΔ C ε (bvΔ C ε x) = 0
theorem bvΔ_mul_even (hF : F ∈ Opar 0) : Δ(F*G) = ΔF*G + F*ΔG + br C ε 1 F G
theorem bvΔ_mul_odd  (hF : F ∈ Opar 1) : Δ(F*G) = ΔF*G - F*ΔG - br C ε (-1) F G
def berezin P : List κ → (𝒪 κ P →ₗ[ℚ] 𝒪 κ P)       -- ∂_{θ_{l₁}} ∘ ⋯ ∘ ∂_{θ_{l_n}}
theorem berezin_dθ : j ∈ l → berezin P l (dθ P j x) = 0          -- odd Stokes
theorem berezin_bvΔ : (∀ k, k ∈ l) → berezin P l (bvΔ C ε x) = 0  -- ∫ ΔF = 0
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `bvΔ`, `berezin` | (b) | "the BV Laplacian Δ_BV"; Berezin integration over the odd fibres |
| `bvΔ_sq`, `bvΔ_mul_even`, `bvΔ_mul_odd` | (c) | standard properties (Δ² = 0; the antibracket is Δ's failure to be a derivation) |
| `berezin_dθ`, `berezin_bvΔ` | (c) | standard properties (odd Stokes; Δ-exact functions integrate to zero) |

**Non-vacuity.** On card 139's BV complex (pairs field/antifield, ghost/antifield), Δ is the BV
Laplacian of P2's master action. The antibracket in the BV relation is card 138's.

## Differences from the paper

1. **No pushforward.** Integration over a Lagrangian with a gauge-fixing fermion, the quantum master
   equation and the homological perturbation for δ + ħΔ are not formalized. They are cited.
2. **Full integration.** `berezin_bvΔ` integrates over every odd direction. Fibre integration over
   part of them is `berezin` on a sublist, with odd Stokes for the integrated directions.

**Sign-off:** ☒ approved — 2026-12-02
