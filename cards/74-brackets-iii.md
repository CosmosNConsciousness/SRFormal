# Card 74 — Thm "The brackets" (iii): the Jacobiator on an edge

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.3, Thm "The brackets" (thm:brackets) (iii) and its proof. Stage 7 brief,
item e.

**Lean file:** `SRFormal/HDA/Brackets.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

For non-abelian 𝔤 the Jacobiator of ℓ₂ does not vanish at cochain level. On arguments α⊗X, f⊗Y,
g⊗Z, with α a 1-cochain and f, g 0-cochains, its value on an edge is
¼ α (d_□f)(d_□g) ⊗ [[Y, Z], X]. This is non-zero for suitable cochains whenever [[Y, Z], X] ≠ 0.

## Lean statements

```lean
def jacobiator (u : P.X 1 → L) (v w : P.X 0 → L) : P.X 1 → L :=
  l10 (l10 u v) w + l01 (l00 v w) u + l10 (l01 w u) v
theorem jacobiator_edge [NeZero (2 : K)] (α : P.X 1 → K) (f g : P.X 0 → K) (X Y Z : L) (e) :
    jacobiator (α⊗X) (f⊗Y) (g⊗Z) e = ((4⁻¹ : K) * α e * d0 f e * d0 g e) • ⁅⁅Y, Z⁆, X⁆
theorem jacobiator_ne_zero [CharZero K] (X Y Z : L) (h : ⁅⁅Y, Z⁆, X⁆ ≠ 0) :
    ∃ P α f g e, jacobiator (α⊗X) (f⊗Y) (g⊗Z) e ≠ 0
```

## Differences from the paper

1. **The Jacobiator is written out** as the sum of the three cyclic terms
   ℓ₂(ℓ₂(u,v),w) + ℓ₂(ℓ₂(v,w),u) + ℓ₂(ℓ₂(w,u),v). All Koszul signs are + here, because the two
   0-cochains have even degree. The formula is the paper's, coefficient and sign included.
2. **Hypotheses on K.** The formula needs 2 ≠ 0 in K, for the ½'s. The non-vanishing example takes
   K of characteristic 0: the one-edge graph, α = 1, and f = g the indicator of the target, giving
   ¼[[Y, Z], X].

**Sign-off:** ☐ approved ☐ changes requested
