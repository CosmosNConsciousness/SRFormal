# Card 90 — The n-cubes of 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r, for every r

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.1, Def "Higher-Dimensional Automaton" (def:HDA): "For concurrent
processes with pass graphs 𝒢₁, …, 𝒢_r, … HDA_• is their product 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r, whose n-cubes are
the n-tuples of passes of n distinct processes together with a state of each of the others."
Stage 9 brief, item 2.

**Lean file:** `SRFormal/HDA/Product.lean`

## Paper statement (plain language)

The n-cubes of the product of r pass graphs are the choices of a pass for n distinct processes
together with a state for each of the other r − n.

## Lean statements

```lean
def edges (c : ∀ i, V i ⊕ E i) : ℕ := #{i | (c i).isRight}         -- processes taking a pass
def Cubes (r) (V E : Fin r → Type) (n) : Type := {c : ∀ i, V i ⊕ E i // edges c = n}
def tensorN : (r : ℕ) → (V E : Fin r → Type) → (s t : ∀ i, E i → V i) → Precubical
  -- point for r = 0; tensorOne (tensorN r …) (V 0) (E 0) (s 0) (t 0) for r + 1
def cubesZero (V E) : Cubes (r+1) V E 0 ≃ Cubes r (V ∘ succ) (E ∘ succ) 0 × V 0
def cubesSucc (V E) (n) : Cubes (r+1) V E (n+1) ≃
    Cubes r (V ∘ succ) (E ∘ succ) (n+1) × V 0 ⊕ Cubes r (V ∘ succ) (E ∘ succ) n × E 0
def tensorN_cubes : (r) → (V E) → (s t) → (n : ℕ) → (tensorN r V E s t).X n ≃ Cubes r V E n
theorem tensorN_no_higher (r V E s t n) (hn : r < n) : IsEmpty ((tensorN r V E s t).X n)
```

## Differences from the paper

1. **As stated, for every r and n.** This moves the PaperMap row "P2 Def HDA (𝒢₁ ⊗ ⋯ ⊗ 𝒢_r)" from
   restricted (card 70, r = 2) to as stated.
2. **A choice function stands in for "n-tuples of passes … with a state of each of the others".**
   A cube is a function c giving each process i a state in V i or a pass in E i, with exactly n
   passes. The n processes taking a pass are distinct by construction.
3. **The product is built one pass graph at a time** (`tensorOne`, card 70). The general product
   of two arbitrary precubical sets is not constructed; P2 uses only products of pass graphs.

**Sign-off:** ☒ approved — 2026-11-22
