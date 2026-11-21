# Card 17 — Cohomology of C_N: b₀ = b₁ = 1

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.3; P2 §6.2 ("for 𝒢 = C_N, dim ℋ⁰ = dim ℋ¹ = 1: ℋ⁰ is spanned by
the constant function 1, ℋ¹ by the constant cochain 𝟙"). Stage 3 brief, item b.

**Lean file:** `SRFormal/U1/Hodge.lean`

Conventions for all U(1) cards (16–31): `N` is a natural number with `0 < N`, written
`[NeZero N]`. Vertices and edges are `Fin N`, with `+` and `−` taken mod N. Edge j runs from
vertex j to vertex j+1.

## Paper statement (plain language)

The kernel of d is the constant 0-cochains, and the kernel of dᵀ is the constant 1-cochains.
So b₀ = b₁ = 1.

## Lean statements

```lean
def const (N : ℕ) (c : R) : Fin N → R := fun _ => c

-- over any commutative ring R
theorem incidence_mulVec_eq_zero_iff (φ) : incidence N R *ᵥ φ = 0 ↔ ∃ c, φ = const N c
theorem incidence_transpose_mulVec_eq_zero_iff (ψ) :
    (incidence N R)ᵀ *ᵥ ψ = 0 ↔ ∃ c, ψ = const N c
theorem sum_incidence_mulVec (φ) : ∑ j, (incidence N R *ᵥ φ) j = 0

-- over any field K
theorem ker_incidence : LinearMap.ker (incidence N K).mulVecLin = K ∙ const N 1
theorem ker_incidence_transpose : LinearMap.ker (incidence N K)ᵀ.mulVecLin = K ∙ const N 1
theorem finrank_ker_incidence : finrank K (ker d) = 1                    -- b₀ = 1
theorem finrank_ker_incidence_transpose : finrank K (ker dᵀ) = 1         -- dim ℋ¹ = 1
theorem finrank_range_incidence : finrank K (range d) = N - 1
theorem finrank_cokernel_incidence : finrank K ((Fin N → K) ⧸ range d) = 1   -- b₁ = 1
theorem range_incidence_eq_ker_sum : range d = ker (Σ_j)
theorem mem_range_incidence_iff (ψ) : (∃ φ, d *ᵥ φ = ψ) ↔ ∑ j, ψ j = 0
```

## Differences from the paper

1. **b₁ is stated two ways.** As the dimension of the cokernel Ω¹/im d (the cohomology H¹),
   and as the dimension of the harmonic space ker dᵀ. The paper uses both readings. Over ℝ they
   are identified by the Hodge decomposition (card 18).
2. **Generality.** The kernel statements hold over any commutative ring, and the dimension
   statements over any field. The paper works over ℝ.
3. **An extra fact.** im d is exactly the 1-cochains with zero sum. It is used for card 18.

**Sign-off:** ☐ approved ☐ changes requested
