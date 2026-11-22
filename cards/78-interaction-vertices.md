# Card 78 — The interaction vertices

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.5, Cor "The interaction vertices" (cor:delta-derived),
eq. (delta-from-MC). Stage 7 brief, item f.

**Lean file:** `SRFormal/HDA/BCH.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

The free differential is ℓ₁, and the interaction vertices are the brackets ℓ_k for k ≥ 2. So the
HPL is applied with Q_free = ℓ₁ and δ = Σ_{k≥2} ℓ_k. The proof is the split of the Maurer–Cartan
expression into its linear and non-linear parts.

## Lean statements

```lean
theorem mc_split [NeZero (2 : K)] (A : P.X 1 → R) :
    P.mc A = P.d1 A + 2⁻¹ • P.l11 A A ∧
      ∀ c : K, P.l11 (c • A) (c • A) = (c * c) • P.l11 A A
```

## Differences from the paper

1. **Through second order, on L¹.** The Maurer–Cartan expression F(A) = ℓ₁(A) + ½ℓ₂(A,A) is split
   into its linear part ℓ₁ and the interaction δ(A) = ½ℓ₂(A,A), which is homogeneous quadratic.
   Brackets ℓ_k for k ≥ 3 are not constructed. The paper notes that (ℓ₁, ℓ₂) is not an
   L∞-algebra (card 74), and the extending L∞-structure of P2 §6.6 is not formalized.
2. **The link to the HPL.** The Stage 5 HPL cards (44–53) take δ as an abstract perturbation. That
   δ = ½ℓ₂ is the δ of those cards is the identification stated here. It is not a further Lean
   theorem.
3. The statement is close to definitional. Its content is the homogeneity of ℓ₂(A,A).

**Sign-off:** ☐ approved ☐ changes requested
