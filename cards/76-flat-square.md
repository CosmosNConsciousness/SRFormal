# Card 76 — Flatness ⇔ vanishing bracket

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.4, Prop "Flatness ⇔ Vanishing Bracket" (prop:flat-square),
eq. (vanishing-bracket). Stage 7 brief, item f.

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

If ℓ₁(A)(x) = 0, then log U_x = ½ℓ₂(A,A)(x) + O(A³). So x commutes to second order (U_x = 1) if
and only if ℓ₂(A,A)(x) = 0.

## Lean statements

```lean
theorem flat_log [NeZero (2 : K)] (A) (hA : ∀ e, A e ∈ N) (x) (hd : P.d1 A x = 0) :
    logT (P.holonomy A x) = 2⁻¹ • P.l11 A A x
theorem flat_square [NeZero (2 : K)] (A) (hA : ∀ e, A e ∈ N) (x) (hd : P.d1 A x = 0) :
    P.holonomy A x = 1 ↔ P.l11 A A x = 0
```

## Differences from the paper

1. **"To second order" is the truncated setting of card 75.** There both statements are exact,
   including U_x = 1 itself and not only log U_x = 0. When ℓ₁(A)(x) = 0, U_x − 1 is the quadratic
   part q, and q² = 0, so log U_x = U_x − 1.
2. **2 ≠ 0 in K.**
3. "The processes along a and b then do not interact to that order" is the physical reading and is
   not formalized.

**Sign-off:** ☐ approved ☐ changes requested
