# Card 67 — The product is commutative exactly when G is abelian

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §3.4, Def "Binary structure maps along the causal order"
(def:concatenation), the sentence "The product is commutative exactly when the structure group is
abelian." Stage 7 brief, item b.

**Lean file:** `SRFormal/CFA/Algebra.lean`

Setting for cards 63–68 (`SRFormal/CFA/`): a linear order α (for the paper, ℝ_{>0}). The
causal domain `CI α` has the empty interval and the open intervals (a, b) with a < b, ordered by
inclusion of the underlying sets. Wherever `CI α` is used, α is also densely ordered, so every
(a, b) is nonempty. The discrete model takes a commutative ring k and a group G in the same universe.

## Paper statement (plain language)

The concatenation product ν is commutative exactly when the structure group is abelian.

## Lean statements

```lean
theorem ν_comm_iff [Nontrivial k] (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h : c < d)
    (hp : CI.Prec (ioo a₁ b₁ h₁) (ioo a₂ b₂ h₂)) (hle₁ : _ ≤ ioo c d h) (hle₂ : _ ≤ ioo c d h) :
    (∀ s₁ s₂, ν _ _ _ hp hle₁ hle₂ s₁ s₂ = ι _ _ hle₂ s₂ * ι _ _ hle₁ s₁) ↔
      ∀ g g' : G, g * g' = g' * g
```

## Differences from the paper

1. **"Commutative" is made precise** as ν(s₁, s₂) = ι(s₂) · ι(s₁) in F(J) for all s₁, s₂, for one
   fixed causally ordered pair of nonempty intervals in J. The proof uses the basis elements
   single g 1.
2. **Extra hypothesis: k nontrivial.** If k = 0 then k[G] = 0 and ν is commutative for every G, so
   "only if" fails. This is a needed hypothesis the paper leaves implicit (k is a field there).

**Sign-off:** ☐ approved ☐ changes requested
