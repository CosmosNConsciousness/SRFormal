# Card 102 — The flat holonomy J(C_N) at the U(1) level

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3, the paragraph after Thm "Split idempotent and the gauge-fixed
sector" (thm:coreflection): "For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn … J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ). At X = C_N
on the U(1) level, π₀Becoming_ω(C_N) = H²(S¹; ℤ) = 0, h = 0 and ε ≡ 0. The gauge-fixed sector is
all of π₀Being_ω(C_N) = J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ) ≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1), the harmonic
projection onto ℋ¹ of §metric supplying H¹(C_N; ℝ) ≅ ℋ¹." Stage 11 brief, item 2.

**Lean file:** `SRFormal/U1/FlatHolonomy.lean`

## Paper statement (plain language)

On the pass graph C_N at the U(1) level (n = 1): H¹(C_N; ℝ) ≅ ℝ and H¹(C_N; ℤ) ≅ ℤ, so the flat
holonomy J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ) is ℝ/ℤ ≅ U(1). The harmonic projection identifies
H¹(C_N; ℝ) with ℋ¹, and H²(C_N; ℤ) = 0.

## Lean statements

```lean
def sumR : (Fin N → R) →ₗ[R] R                         -- total holonomy Σ_j ψ_j
def partialSum (ψ : Fin N → R) (k : Fin N) : R          -- ψ₀ + ⋯ + ψ_{k−1}
theorem incidence_partialSum (hψ : ∑ j, ψ j = 0) : incidence N R *ᵥ partialSum ψ = ψ
theorem range_d_eq_ker_sum : range δ⁰ = ker sumR         -- over any commutative ring
abbrev H1 R := (Fin N → R) ⧸ range δ⁰                    -- H¹(C_N; R)
noncomputable def H1Equiv : H1 R ≃ₗ[R] R                 -- H¹(C_N; ℝ) ≅ ℝ, H¹(C_N; ℤ) ≅ ℤ
theorem H1Equiv_mk (ψ) : H1Equiv R ⟦ψ⟧ = ∑ j, ψ j
abbrev H2 R := C2 R ⧸ range δ¹    -- C2 R := Fin 0 → R : C_N has no 2-cells
instance H2_subsingleton : Subsingleton (H2 R)          -- H²(C_N; R) = 0
theorem H2_eq_zero (x : H2 R) : x = 0
noncomputable def H1Int : H1 ℤ →+ H1 ℝ                   -- induced by ℤ → ℝ
theorem H1Equiv_H1Int (x) : H1Equiv ℝ (H1Int x) = (H1Equiv ℤ x : ℝ)
abbrev J := H1 ℝ ⧸ (H1Int).range                        -- J(C_N) = H¹(ℝ)/H¹(ℤ)
theorem map_range_H1Int : (range H1Int).map H1Equiv = zmultiples 1
noncomputable def JEquiv : J ≃+ AddCircle (1 : ℝ)        -- J(C_N) ≅ ℝ/ℤ
theorem JEquiv_mk (ψ) : JEquiv ⟦⟦ψ⟧⟧ = ((∑ j, ψ j : ℝ) : AddCircle 1)
noncomputable def JEquivU1 : J ≃+ U1Circle               -- ≅ ℝ/2πℤ = U(1)
noncomputable def H1RealEquivHarmonic : H1 ℝ ≃ₗ[ℝ] ker dᵀ   -- H¹(C_N; ℝ) ≅ ℋ¹
theorem H1RealEquivHarmonic_mk (ψ) : ↑(H1RealEquivHarmonic ⟦ψ⟧) = harmonicProj ψ
```

## Library results used

Mathlib: `Submodule.quotEquivOfEq`, `LinearMap.quotKerEquivOfSurjective`,
`Submodule.quotientEquivOfIsCompl`, `QuotientAddGroup.congr`, `AddCircle.equivAddCircle`. From
Stage 3: `incidence_mulVec`, `sum_incidence_mulVec` (card 16); `isCompl_range_ker`,
`harmonicProj`, `sub_harmonicProj_exact` (the Hodge decomposition, cards 17–18; the brief's
"Stage 4 Hodge cards" are these Stage 3 cards); `U1Circle` (card 31).

## Differences from the paper

1. **Restricted: the cohomology side only.** H¹ and H² are the cellular cohomology of the graph
   C_N (C⁰ = C¹ = R^N with δ⁰ = d, and no 2-cells). The paper's identifications are out of reach,
   because they need the hexagon in a cohesive ∞-topos and stable ∞-categories:
   J(X) = im(π₀𝓔_ω(X, left corner) → π₀Being_ω(X)), the definition, versus
   Hⁿ(X; ℝ)/Hⁿ(X; ℤ); and π₀Becoming_ω(C_N) = H²(S¹; ℤ). What is proved is the right-hand side
   of each: J(C_N) ≅ ℝ/ℤ ≅ U(1) and H²(C_N; ℤ) = 0.
2. **"/H¹(C_N; ℤ)" is read as the quotient by the image** of H¹(C_N; ℤ) → H¹(C_N; ℝ)
   (`H1Int`), the standard reading. Here the map is injective.
3. **The period.** J(C_N) ≅ ℝ/ℤ by the total holonomy (`JEquiv`), and ℝ/ℤ ≅ ℝ/2πℤ = U(1) by
   scaling (`JEquivU1`). Card 28's (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1) is the same quotient in the
   constant-cochain coordinate, where the lattice is (2π/N)ℤ.
4. **Over any commutative ring.** `range_d_eq_ker_sum` is proved by partial sums, so it holds over
   ℤ. Card 17's version is over a field, by dimension count.
5. **H²(C_N; ℤ) = 0 is immediate**: C_N has no 2-cells, so C² = 0. The paper writes H²(S¹; ℤ),
   the cohomology of the realization |C_N| ≃ S¹ (Agda card 91).
6. **Relation to card 61.** Card 61 takes the U(1) hexagon at C_N with its groups given, and
   proves Bc = 0, GF = J and J ≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1) there. This card computes the
   cohomological side, J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ), from the cochains of C_N.

**Sign-off:** ☐ approved ☐ changes requested
