# Card 1 — End(x) ≅ (ℕ, +, 0)

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Proposition 5.3(i) (`prop:no-caps-cups`), first clause.

**Lean file:** `SRFormal/Bord/Theorems.lean`

## Paper statement (plain language)

The endomorphisms of the point x are exactly the powers fᵏ, k ∈ ℕ, and they form a monoid
isomorphic to (ℕ, +, 0), with fᵏ ↦ k.

## Lean statements

```lean
def endEquiv : End x ≃* Multiplicative ℕ            -- a monoid isomorphism
lemma endEquiv_f_pow (k : ℕ) :
    endEquiv (End.of f ^ k) = Multiplicative.ofAdd k     -- fᵏ ↦ k
theorem end_x_eq_f_pow (φ : End x) :
    ∃! k : ℕ, φ = End.of f ^ k                          -- every φ is fᵏ for exactly one k
```

## Differences from the paper

1. **`Multiplicative ℕ`.** Mathlib writes monoids multiplicatively. `Multiplicative ℕ` is
   (ℕ, +, 0) with + written as ×, and `ofAdd k` is the element k. A `≃*` is an isomorphism
   of monoids: a bijection that respects the product and the unit.
2. **`End x` and the order of multiplication.** In Mathlib, `End x` is the monoid of
   morphisms x ⟶ x, with φ * ψ meaning "first ψ, then φ". Lengths add commutatively, so the
   order makes no difference here.
3. **Not formalized: the second half of 5.3(i).** The paper also states a monoidal
   equivalence 𝒟 ≃ (End(x), ∘, id) with the syntax category of P1 §2.1. The Stage 1 brief did
   not ask for it, and 𝒟 is not defined in Lean. Say if you want it added.

**Sign-off:** ☐ approved ☐ changes requested
