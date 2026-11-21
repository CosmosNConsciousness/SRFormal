# Card 5 — Z(fⁿ) = Z(f)ⁿ

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Corollary 5.6 (`cor:ctqft-automaton`), equation (automaton).

**Lean file:** `SRFormal/Bord/Theorems.lean`

## Paper statement (plain language)

For a strong symmetric monoidal functor Z : Bord^dir_1 → 𝒞, Z(fⁿ) = Z(f)ⁿ, so 𝒪ₙ = Z(f)ⁿ(𝒪₀).

## Lean statement

```lean
theorem map_f_pow {C : Type*} [Category* C] (Z : BordDir ⥤ C) (n : ℕ) :
    Z.map (End.of f ^ n).asHom = (End.of (Z.map f) ^ n).asHom
```

## Differences from the paper

1. **Stronger than stated.** The Lean theorem holds for every functor Z, not only strong
   symmetric monoidal ones. Only functoriality is used: fⁿ = f ∘ ⋯ ∘ f. This matches the
   paper's proof ("functoriality applied to fⁿ").
2. **Notation.** `End.of f ^ n` is the n-fold composite of f as an element of the monoid
   End(x), and `(…).asHom` is the underlying morphism.
3. **Not formalized.** The first sentence of Cor 5.6 ("a strong symmetric monoidal functor is
   precisely a pair (Z(x), Z(f))") is Theorem 4. The physical identifications (state space,
   Spectral Realization pass, 𝒪ₙ) are interpretation and are not formalized.

**Sign-off:** ☐ approved ☐ changes requested
