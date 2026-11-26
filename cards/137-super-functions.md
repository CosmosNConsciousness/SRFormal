# Card 137 — Super functions: Grassmann-odd coordinates and superderivations

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content
(infrastructure for cards 138–141).

**Paper reference:** P2 eq. (bv-complex), "$A_{\mathcal G}^{BV} := \Om^0_{\mathrm{red}}$ ($c$, deg $-1$)
$\oplus\ \Om^1$ ($A$, deg $0$) $\oplus\ \Om^1$ ($A^\ddagger$, deg $1$) $\oplus\ \Om^0_{\mathrm{red}}$
($c^\ddagger$, deg $2$)": as coordinate functions the ghost `c` and the antifield `A‡` are odd, `A` and
`c‡` even. Stage 20 survey, milestone M1; Stage 21 brief.

**Lean files:** `SRFormal/Super/Grassmann.lean`, `SRFormal/Super/Functions.lean`

## Lean statements

```lean
-- Λ = ExteriorAlgebra ℚ (I → ℚ), parity pieces par i = evenOdd 0 i
theorem even_comm (hx : x ∈ par R M 0) (y) : x * y = y * x
theorem odd_anticomm (hx : x ∈ par R M 1) (hy : y ∈ par R M 1) : x * y = -(y * x)
theorem contract_mul_even (hx : x ∈ par 0) : d⌋(x * y) = (d⌋x) * y + x * (d⌋y)
theorem contract_mul_odd  (hx : x ∈ par 1) : d⌋(x * y) = (d⌋x) * y - x * (d⌋y)
-- 𝒪 = Λ ⊗[ℚ] P, P any commutative ℚ-algebra (the even coordinates)
theorem Oeven_comm, Oodd_anticomm                    -- supercommutativity of 𝒪
theorem dθ_mul_even, dθ_mul_odd                      -- ∂/∂θᵢ (contraction) is an odd superderivation
theorem dθ_comm : dθ i (dθ j x) = -dθ j (dθ i x)    -- odd derivatives anticommute
theorem dx_mul (hD : IsDerP D) : dx D (x * y) = dx D x * y + x * dx D y
theorem dθ_dx, dx_dx                                 -- even and odd derivatives commute
theorem IsOddDer.sq : IsOddDer F → IsEvenDer (F ∘ₗ F)
theorem vf_odd, vf_even                              -- vector fields Σ aₖ ∂ₖ + Σ bᵢ ∂/∂θᵢ
theorem SDer_ext                                     -- a superderivation is fixed by its values on generators
```

## Non-vacuity

- **The odd coordinates really anticommute:** `odd_anticomm` gives θᵢθⱼ = −θⱼθᵢ and θᵢ² = 0
  (Mathlib's `ι_sq_zero`). In card 42's model every coordinate is a real number and every product
  commutes. That is why its master equation was vacuous.
- **The signs are forced:** the contraction of `ι v · x` is `d(v) x − ι v (d⌋x)` (Mathlib's
  `contractLeft_ι_mul`). The rule for a product of an odd element with anything carries the minus
  sign, proved by induction on the parity pieces.
- **`IsOddDer.sq`** fails for an odd derivation without the parity-shift property. The proof uses
  that `F` maps even elements to odd ones and back.

## Differences from the paper

1. **Parity only, no ℤ ghost-number grading.** Signs depend only on parity (ghost number mod 2);
   ghost numbers are recorded in the cards, not in Lean.
2. **Polynomial (or truncated) functions,** not formal power series in the even coordinates. Card 140
   uses polynomials over ℚ[ϰ]/(ϰᴺ), P2's interaction parameter truncated.

**Sign-off:** ☒ approved — 2026-11-26
