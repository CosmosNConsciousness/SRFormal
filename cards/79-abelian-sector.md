# Card 79 — The abelian sector

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.5, Cor "The abelian sector" (cor:abelian-delta); Prop "Obstruction ⇔
Curvature", last sentence. Stage 7 brief, item f.

**Lean file:** `SRFormal/HDA/BCH.lean` (and `l2_abelian` in `SRFormal/HDA/Brackets.lean`)

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

If 𝔤 is abelian then ℓ_k = 0 for every k ≥ 2, hence δ = 0. At abelian levels the curvature on a
2-cell is ℓ₁(A)(x).

## Lean statements

```lean
theorem abelian_sector [NeZero (2 : K)] {R} [CommRing R] [Algebra K R] {N : Submodule K R}
    (hN : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * (y * z) = 0) (A) (hA : ∀ e, A e ∈ N) (x) :
    P.l11 A A = 0 ∧ P.mc A = P.d1 A ∧ logT (P.holonomy A x) = P.d1 A x
-- for an arbitrary abelian Lie algebra 𝔤: l2_abelian (card 73)
```

## Differences from the paper

1. **ℓ₂ = 0, so δ = ½ℓ₂(A,A) = 0** (card 78). For k ≥ 3 there are no brackets to vanish (card 78,
   item 1). This is the paper's own argument: every bracket built from iterated Lie brackets of 𝔤
   vanishes.
2. **The curvature statement** is in the truncated setting of card 75 with R commutative (the
   abelian case of the commutator algebra): log U_x = ℓ₁(A)(x) exactly. For a general abelian 𝔤,
   ℓ₂ = 0 is `l2_abelian`.
3. Rem "Physical Summary" (the U(1) level is exactly solvable, and the SDR is unperturbed) is
   consistent with the U(1) cards 16–31, but is not a separate theorem.

**Sign-off:** ☐ approved ☐ changes requested
