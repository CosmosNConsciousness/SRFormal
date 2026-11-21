# Card 33 — Discrete Hodge theory on a finite directed graph

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.2 (sec:dec-disc-hodge), the definitions of d, d*, Δ₀, Δ₁, ℋ⁰, ℋ¹,
pr_ℋ⁰, pr_ℋ¹ and Ω⁰_red. Stage 4 brief, item b.

**Lean file:** `SRFormal/SDR/Graph.lean`

Setting for cards 33–43: a finite directed graph 𝒢 (`FinGraph`: finite vertex and edge types,
source and target maps; loops and multiple edges allowed). Cochains are `Ω⁰ = EuclideanSpace ℝ V`
and `Ω¹ = EuclideanSpace ℝ E` with the standard inner products. Everything specializes to C_N by
`FinGraph.cycle N`, whose incidence matrix is Stage 3's (`cycle_incidence`).

## Paper statement (plain language)

With d the signed incidence matrix and d* = dᵀ: Δ₀ = d*d, Δ₁ = dd*, ℋ⁰ = ker d, ℋ¹ = ker d*,
pr_ℋ⁰ and pr_ℋ¹ the orthogonal projections, ker Δ₀ = ℋ⁰, ker Δ₁ = ℋ¹, and
Ω⁰_red := im d* = (ℋ⁰)^⊥ = ker pr_ℋ⁰.

## Lean statements

```lean
structure FinGraph where
  V : Type;  E : Type;  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  src : E → V;  tgt : E → V

def incidence : Matrix G.E G.V ℝ := of fun e v => [v = tgt e] − [v = src e]
noncomputable def d : G.Omega0 →ₗ[ℝ] G.Omega1 := Matrix.toEuclideanLin G.incidence
noncomputable def dstar := G.d.adjoint
theorem d_apply (φ) (e) : G.d φ e = φ (G.tgt e) - φ (G.src e)
theorem dstar_eq_transpose : G.dstar = Matrix.toEuclideanLin G.incidence.transpose
theorem dstar_apply (A) (v) : G.dstar A v = (∑ e, if G.tgt e = v then A e else 0) - ∑ e, if G.src e = v then A e else 0

lap0 := d*d,  lap1 := dd*  (lap1_eq),  H0 := ker d,  H1 := ker d*,  pr0, pr1 (orthogonal projections),
Omega0red := range d*
theorem ker_lap0 : ker G.lap0 = G.H0
theorem ker_lap1 : ker G.lap1 = G.H1
theorem Omega0red_eq_orthogonal : G.Omega0red = G.H0ᗮ
theorem Omega0red_eq_ker_pr0 : G.Omega0red = ker G.pr0

abbrev cycle (N) [NeZero N] : FinGraph   -- V = E = Fin N, src j = j, tgt j = j + 1
theorem cycle_incidence : (cycle N).incidence = U1.incidence N ℝ
```

## Differences from the paper

1. **d* is defined as the adjoint and proved to be the transpose.** The paper defines d* := dᵀ.
   The Lean defines d* as the adjoint of d for the standard inner products (so the Green's-operator
   theory applies) and proves `dstar_eq_transpose`.
2. **Euclidean cochain spaces.** Ω⁰ and Ω¹ are Mathlib's `EuclideanSpace`, i.e. functions with the
   standard inner product. Stage 3's C_N files use plain functions `Fin N → ℝ`. `cycle_incidence`
   and `cycle_pr1` (card 41) connect the two.
3. **Graphs with loops and multiple edges are allowed.** A loop (src e = tgt e) has a zero row in
   d. The paper does not exclude these cases.

**Sign-off:** ☐ approved ☐ changes requested
