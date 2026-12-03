# Card 183 — Explicit Synthesis maps (finitely generated case)

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`
(Lean's standard axioms; the proofs choose finitely many lifts, never one per coset, and use no
injectivity theorem).

**Paper reference:** P1 §3.3.3, Thm "Analysis retracts Synthesis" (thm:unit), part (i). Decisions
of 3 December.

**Lean file:** `SRFormal/Classes/Explicit.lean`

## Paper statement

The text of 2 December reads:

> "Hence Synthesis maps exist, additive ones when $h$ is additive, which holds constructively when
> $\pi_0\Becoming_\omega(X)$ is free and in general by the injectivity of the divisible group
> $J(X)$, and two of them differ by a map $\pi_0\Becoming_\omega(X)\to J(X)$ vanishing at $0$, a
> homomorphism when both are additive."

By the decision of 3 December this sentence will read "constructively when
π₀Becoming_ω(X) is finitely generated, as at every level of the series". This card proves that
case. The free case is the special case with all orders 0.

In plain language: when π₀Becoming(X) is finitely generated, an additive Synthesis map can be
built on the generators, by dividing explicitly in J(X), which is a quotient of a real vector
space. The non-additive Synthesis map is explicit too: an additive lift of Analysis, corrected in
curvature by a Hodge section of d.

## Lean statements

```lean
theorem div_J (π : V →+ H.J) (hn : n ≠ 0) (v : V) : n • π ((n : ℝ)⁻¹ • v) = π v
theorem split_of_generators (n : ι → ℕ) (e : Bc ≃+ ((i : ι) → ZMod (n i)))
    (π : V →+ H.J) (hπ : Function.Surjective π) (G : AddSubgroup Be) (hJG : H.J ≤ G)
    (O : ι → Be) (hOG : ∀ i, O i ∈ G) (hOA : ∀ i, H.A (O i) = e.symm (Pi.single i 1))
    (hOJ : ∀ i, n i • O i ∈ H.J) :
    ∃ S : Bc →+ Be, (∀ p, S p ∈ G) ∧ ∀ p, H.A (S p) = p
theorem additive_synthesis_exists_fin (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y)
    (n : ι → ℕ) (e : Bc ≃+ ((i : ι) → ZMod (n i))) (π : V →+ H.J) (hπ : Function.Surjective π) :
    ∃ S : Bc →+ Be, ∀ p, GaugeFixedOver σ p (S p)                                    -- (i)
structure Diagonal  -- a : D →+ Be, θ ∘ a = d, A ∘ a = 0
structure HodgeSection  -- K : F →+ D, d (K f) = f when q f = 0
def explicitSynthesis (Δ : Diagonal H) (Kh : HodgeSection H) (S₀ : Bc →+ Be)
    (hS₀ : ∀ p, H.A (S₀ p) = p) : SynthesisMap σ
theorem explicitSynthesis_apply … :
    (explicitSynthesis σ Δ Kh S₀ hS₀).S p = S₀ p + Δ.a (Kh.K (σ.h (H.ch p) - H.θ (S₀ p)))
theorem explicitSynthesis_add … (hadd) : S (p + p') = S p + S p'
theorem additiveLift_exists_fin (Δ) (Kh) (n) (e) (π) (hπ) : ∃ S₀ : Bc →+ Be, ∀ p, H.A (S₀ p) = p
theorem explicitSynthesis_exists_fin (Δ) (Kh) (n) (e) (π) (hπ) :
    ∃ S₀ hS₀, ∀ p, (explicitSynthesis σ Δ Kh S₀ hS₀).S p = S₀ p + Δ.a (Kh.K (…))   -- (i)
theorem exists_zmod_pi_of_fg (G) [AddGroup.FG G] : ∃ ι _ _ n, Nonempty (G ≃+ Π i, ZMod (n i))
theorem additive_synthesis_exists_fg [AddGroup.FG Bc] (hadd) (π) (hπ) :
    ∃ S : Bc →+ Be, ∀ p, GaugeFixedOver σ p (S p)                                    -- (i)
theorem explicitSynthesis_exists_fg [AddGroup.FG Bc] (Δ) (Kh) (π) (hπ) : …            -- (i)
theorem J_quotient_of_L [Module ℝ L] : Function.Surjective H.j.rangeRestrict
theorem torsion_additive_synthesis :                                              -- non-vacuity
    ∃ S : ZMod m →+ Additive Circle × ZMod m, ∀ p, GaugeFixedOver (torsionSection N m) p (S p)
```

## Proof

**Division in J.** If π : V → J is surjective and V is a real vector space, then π(n⁻¹v) is an
n-th root of π(v) (`div_J`).

**The splitting on the generators.** Write π₀Becoming(X) ≅ ⊕ᵢ ℤ/nᵢ (nᵢ = 0 for a copy of ℤ). Lift
each generator to Oᵢ, gauge-fixed over it (card 55's coset). Then nᵢOᵢ is gauge-fixed over 0, so
it lies in J. Pick vᵢ ∈ V with π(vᵢ) = nᵢOᵢ and put Oᵢ′ = Oᵢ − π(nᵢ⁻¹vᵢ). Now nᵢOᵢ′ = 0, so
Oᵢ′ defines a homomorphism ℤ/nᵢ → Be. The sum over i is an additive S with A ∘ S = id. Since
π(nᵢ⁻¹vᵢ) ∈ J and the gauge-fixed classes over the subgroup form a subgroup when h is additive,
S is a Synthesis map.

**The explicit non-additive Synthesis map.** Take any additive lift S₀ of A. Then
h(ch p) − θ(S₀ p) lies in ker q, because q θ = ch A. A Hodge section K of d gives
d(K(h(ch p) − θ(S₀ p))) = h(ch p) − θ(S₀ p). The diagonal a : D → Be has θ a = d and A a = 0. So
S p = S₀ p + a(K(h(ch p) − θ(S₀ p))) is gauge-fixed over p, and S 0 = 0. The only choices are
the finitely many lifts of the generators. The additive lift S₀ comes from the generators the same
way: Oᵢ − a(K(θOᵢ)) has nᵢ-th multiple in J; divide in J.

**Finitely generated.** Mathlib's structure theorem (`AddCommGroup.equiv_free_prod_directSum_zmod`)
puts every finitely generated abelian group in the form ⊕ᵢ ℤ/nᵢ.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `additive_synthesis_exists_fin`, `additive_synthesis_exists_fg` | (a), restricted | "additive ones when $h$ is additive, which holds constructively when $\pi_0\Becoming_\omega(X)$ is [finitely generated]" (wording of the decision of 3 December) |
| `explicitSynthesis`, `explicitSynthesis_exists_fin`, `explicitSynthesis_exists_fg` | (a) | "Hence Synthesis maps exist", with the map explicit (decision of 3 December) |
| `explicitSynthesis_add` | supporting | the explicit map is additive when h is |
| `div_J`, `split_of_generators`, `exists_zmod_pi_of_fg`, `J_quotient_of_L` | supporting | "the divisible group $J(X)$", a quotient of a real vector space |
| `torsion_additive_synthesis` | non-vacuity | — |

**Non-vacuity.** `torsionHexagon N m` is a class-level hexagon with π₀Becoming = ℤ/m (not free
for m ≥ 2), Be = U(1) × ℤ/m, L = ℝ and J = U(1) × 0. The hypotheses hold (J is the image of the
real vector space L = ℝ), and `torsion_additive_synthesis` gives an additive Synthesis map. The
free case would not reach this hexagon.

## Differences from the paper

1. **J as a quotient of a real vector space.** The hypothesis is a surjection π : V → J with V a
   real vector space. In the hexagon, J = im j with j : L → Be, so π = j when L is a real vector
   space (`J_quotient_of_L`). This replaces card 55's `DivisibleBy H.J ℤ`, and it is the paper's
   reason for divisibility.
2. **The diagonal and the Hodge section are data.** `Diagonal` (a : D → Be with θa = d, Aa = 0)
   and `HodgeSection` (K with dK = id on ker q) are inputs. For forms, a is the inclusion of
   topologically trivial classes and K = d*G from the metric. The paper's proof picks one class
   per coset; the formalization replaces that by these two maps.
3. **The general case stays with card 55.** The Baer argument for an arbitrary π₀Becoming(X)
   (card 55's `additive_synthesis_exists`, through Mathlib's `Module.Baer`) is kept. Lean's
   standard axioms include `Classical.choice` throughout; this card's proofs do not depend on an
   injectivity theorem.

**Sign-off:** ☒ approved — 2026-12-02
