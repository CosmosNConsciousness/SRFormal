# Card 2 — f has no inverse; End(x) is not a group

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Proposition 5.3(ii); Corollary 5.5(i) (`cor:no-inverse`).

**Lean file:** `SRFormal/Bord/Theorems.lean`

## Paper statement (plain language)

f has no inverse, so End(x) is a monoid and not a group.

## Lean statements

```lean
theorem f_not_isIso : ¬ IsIso f
theorem isUnit_end_x_iff (φ : End x) : IsUnit φ ↔ φ = 1
theorem end_x_not_group : ¬ ∃ G : Group (End x), G.toMonoid = End.monoid
```

## Differences from the paper

1. **"No inverse" means no two-sided inverse in the category.** `IsIso f` says there is a
   g : x ⟶ x with f ≫ g = 𝟙 and g ≫ f = 𝟙. We prove no such g exists. In fact even a
   one-sided inverse is impossible, because lengths only add, but that is not stated
   separately.
2. **"Not a group" is made precise.** The proof shows there is no group structure on End(x)
   whose underlying monoid is the composition monoid. This rules out every way of adding
   inverses compatibly. As a bonus, `isUnit_end_x_iff` says the only invertible endomorphism
   of x is the identity.
3. **Proof route.** The paper derives (ii) from (i) because ℕ has no additive inverses. The
   Lean proof does the same through `endEquiv`.

**Sign-off:** ☐ approved ☐ changes requested
