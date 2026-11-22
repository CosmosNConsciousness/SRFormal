# Card 73 — Thm "The brackets" (ii): the abelian case

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.3, Thm "The brackets" (thm:brackets) (ii). Stage 7 brief, item e.

**Lean file:** `SRFormal/HDA/Brackets.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

If 𝔤 is abelian, then ℓ₂ = 0, and (L(X, 𝔤), ℓ₁) is an L∞-algebra with ℓ_k = 0 for all k ≥ 2.

## Lean statements

```lean
theorem l2_abelian [IsLieAbelian L] :
    (∀ f g, l00 f g = 0) ∧ (∀ f α, l01 f α = 0) ∧ (∀ α f, l10 α f = 0) ∧
      (∀ α β, l11 α β = 0) ∧ (∀ f γ, l02 f γ = 0) ∧ (∀ γ f, l20 γ f = 0)
```

## Differences from the paper

1. **ℓ₂ = 0 in every pair of degrees** of the degree-≤ 2 truncation (card 72). Every term contains
   a bracket of 𝔤.
2. **The L∞ conclusion** is then the statement that (L, ℓ₁) is a cochain complex (`d1_d0`,
   card 72). Brackets ℓ_k for k ≥ 3 are not constructed, so "ℓ_k = 0 for k ≥ 3" is read as
   "there are none". See card 78.

**Sign-off:** ☐ approved ☐ changes requested
