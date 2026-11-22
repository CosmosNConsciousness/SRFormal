# Card 70 — The tensor product of pass graphs

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.1, Def "Higher-Dimensional Automaton" (def:HDA), the sentence on
𝒢₁ ⊗ ⋯ ⊗ 𝒢_r. Stage 7 brief, item c.

**Lean files:** `SRFormal/HDA/Precubical.lean`; the square's edges in `SRFormal/HDA/Brackets.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

For concurrent processes with pass graphs 𝒢₁, …, 𝒢_r, the HDA is 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r. Its n-cubes are
the n-tuples of passes of n distinct processes, together with a state of each of the others.

## Lean statements

```lean
-- the tensor product X ⊗ 𝒢 with a 1-dimensional set 𝒢 = (V, E, s, t):
def TX : ℕ → Type | 0 => X 0 × V | n + 1 => X (n + 1) × V ⊕ X n × E
def TX.face …   -- old directions act on the X-factor; the new last direction gives s e or t e
def tensorOne (P : Precubical) (V E) (s t : E → V) : Precubical     -- precubical identities proved
def tensor2 (V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂) : Precubical := tensorOne (tensorOne point V₁ E₁ s₁ t₁) V₂ E₂ s₂ t₂
theorem tensor2_cubes :
    X 0 = (Unit × V₁) × V₂ ∧
    X 1 = (Empty × V₁ ⊕ Unit × E₁) × V₂ ⊕ (Unit × V₁) × E₂ ∧
    X 2 = (Empty × V₁ ⊕ Empty × E₁) × V₂ ⊕ (Empty × V₁ ⊕ Unit × E₁) × E₂ ∧
    ∀ n, IsEmpty (X (n + 3))
theorem tensor2_square_edges (e₁ e₂) :
    ea (sq e₁ e₂) = edge1 e₁ (s₂ e₂) ∧ eb (sq e₁ e₂) = edge2 (t₁ e₁) e₂ ∧
    ea' (sq e₁ e₂) = edge1 e₁ (t₂ e₂) ∧ eb' (sq e₁ e₂) = edge2 (s₁ e₁) e₂
```

## Differences from the paper

1. **The product with one pass graph at a time.** `tensorOne X 𝒢` is the product of any
   precubical set with a 1-dimensional one, and r-fold products are iterates from `point`. The
   (n+1)-cubes are (an (n+1)-cube of X, a state of 𝒢) or (an n-cube of X, a pass of 𝒢). The
   general product of two arbitrary precubical sets is not constructed.
2. **The cube description is proved for r = 2** here; for every r it is card 90 (Stage 9). For two pass graphs: 2-cubes are pairs of passes,
   1-cubes a pass of one process with a state of the other, 0-cubes pairs of states, nothing in
   dimension ≥ 3. The `Empty × …` summands are empty. The r-fold description follows by induction
   from the definition of `TX` but is not stated as a theorem.
3. **The product square.** Its two causal paths run along process 1 then process 2, or the
   reverse. So the Serre-diagonal cup of card 72 is the standard cubical cup on
   𝒢₁ ⊗ 𝒢₂: (α ⌣ β)(e₁ × e₂) = α(e₁ × s e₂) β(t e₁ × e₂) − α(s e₁ × e₂) β(e₁ × t e₂).

**Sign-off:** ☒ approved — 2026-11-21
