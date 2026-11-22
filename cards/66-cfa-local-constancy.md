# Card 66 — Local constancy of the discrete CFA

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §3.5, Prop "Local Constancy" (prop:CFA-lc). Stage 7 brief, item b.

**Lean file:** `SRFormal/CFA/Algebra.lean`

Setting for cards 63–68 (`SRFormal/CFA/`): a linear order α (for the paper, ℝ_{>0}). The
causal domain `CI α` has the empty interval and the open intervals (a, b) with a < b, ordered by
inclusion of the underlying sets. Wherever `CI α` is used, α is also densely ordered, so every
(a, b) is nonempty. The discrete model takes a commutative ring k and a group G in the same universe.

## Paper statement (plain language)

For every inclusion I ↪ J of contractible intervals in 𝓘, the structure map F(I) → F(J) is a
quasi-isomorphism. Equivalently, ι_{I,J} is the binary map with the complementary factor a unit.

## Lean statements

```lean
theorem ι_bijective (h : a < b) (h' : c < d) (hle : CI.ioo a b h ≤ CI.ioo c d h') :
    Function.Bijective (ι (CI.ioo a b h) (CI.ioo c d h') hle)
theorem ν_unit_right (I J) (h : CI.Prec I CI.empty) (h₁ : I ≤ J) (h₂ : CI.empty ≤ J) (s) :
    ν I CI.empty J h h₁ h₂ s 1 = ι I J h₁ s
```

## Differences from the paper

1. **Isomorphism, not quasi-isomorphism.** In the discrete model each ι between nonempty intervals
   is a bijective algebra map (the identity of k[G]). The homotopy-level statement is out of reach
   (card 65, item 1).
2. The "equivalently" clause is `ν_unit_right`: ν with the unit 1 ∈ F(∅) = k in the second slot is
   ι. Note that `CI.Prec I CI.empty` holds vacuously.

**Sign-off:** ☐ approved ☐ changes requested
