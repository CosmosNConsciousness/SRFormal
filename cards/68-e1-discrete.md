# Card 68 — The discrete content of the E₁ proposition

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §5.1, Prop "The causal slice is an E₁-algebra" (prop:directed-LE). Stage 7
brief, item b.

**Lean file:** `SRFormal/CFA/Algebra.lean`

Setting for cards 63–68 (`SRFormal/CFA/`): a linear order α (for the paper, ℝ_{>0}). The
causal domain `CI α` has the empty interval and the open intervals (a, b) with a < b, ordered by
inclusion of the underlying sets. Wherever `CI α` is used, α is also densely ordered, so every
(a, b) is nonempty. The discrete model takes a commutative ring k and a group G in the same universe.

## Paper statement (plain language)

F is locally constant on 𝓘, so Lurie's theorem yields an E₁-algebra in Ch(k), equivalently a unital
A∞-algebra. Its multiplication is the concatenation map and its unit is the causal vacuum
F(∅) ≃ k.

## Lean statements

```lean
theorem E1_discrete (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h : c < d) (hp : CI.Prec _ _)
    (hle₁ hle₂) (s₁ s₂ : MonoidAlgebra k G) :
    (ν _ _ _ hp hle₁ hle₂ s₁ s₂ : MonoidAlgebra k G) = s₁ * s₂
```
Together with cards 65–66: on nonempty intervals F(J) = k[G], every ι is the identity, ν is the
product of k[G], and the unit is ι_{∅,J}(1) = 1.

## Differences from the paper

1. **The discrete content only.** The structure on intervals is the associative unital k-algebra
   k[G]. Lurie's theorem (locally constant factorization algebras on ℝ ≃ E₁-algebras), the A∞
   structure, and the extension to finite disjoint unions are out of reach (`docs/Roadmap.md`).
2. The statement holds by definition (`rfl`) in the discrete model. Its content is the
   identification itself, together with associativity and unitality (card 65).

**Sign-off:** ☐ approved ☐ changes requested
