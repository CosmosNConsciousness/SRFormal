# Card 77 — Obstruction ⇔ curvature

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.5, Prop "Obstruction ⇔ Curvature" (prop:curvature),
eq. (curvature-bracket). Stage 7 brief, item f.

**Lean file:** `SRFormal/HDA/BCH.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

The truncated setting (`SRFormal/HDA/BCH.lean`): an associative K-algebra R, made a Lie
algebra by the commutator [x, y] = xy − yx. The edge values lie in a K-submodule N ⊆ R whose triple
products vanish: x(yz) = 0 for x, y, z ∈ N. An example is A = εA_μ with ε³ = 0, in the truncated
power series R₀[ε]/(ε³). There expT x = 1 + x + ½x² and logT u = (u − 1) − ½(u − 1)², and
O(A³) = 0 exactly.

## Paper statement (plain language)

log U_x = F(x) + ½[A(a) + A(b), ℓ₁(A)(x)] + O(A³), with F(x) = ℓ₁(A)(x) + ½ℓ₂(A,A)(x). So F(x) is
the lattice field strength of A on x through second order, and x is obstructed to that order
exactly when the right-hand side is non-zero. ℓ₁(A)(x) is the abelian part of the curvature, and
½ℓ₂(A,A)(x) its non-abelian correction. At abelian levels the correction vanishes and the
curvature is ℓ₁(A)(x).

## Lean statements

```lean
theorem curvature [NeZero (2 : K)] (A) (hA : ∀ e, A e ∈ N) (x) :
    logT (P.holonomy A x) = P.mc A x + 2⁻¹ • ⁅A a + A b, P.d1 A x⁆
```
For the abelian case see card 79 (`abelian_sector`).

## Differences from the paper

1. **Exact in the truncated setting** of card 75. "Obstructed to second order" is read as
   log U_x ≠ 0, which is the right-hand side being non-zero.
2. **Not formalized:** the continuum comparison with the Atiyah algebroid connection (P1
   Thm 5.1) and BRST.

**Sign-off:** ☐ approved ☐ changes requested
