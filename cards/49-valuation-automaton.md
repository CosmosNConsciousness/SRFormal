# Card 49 — Causal time is the valuation: the action of the passes and the automaton

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.7, Cor "Causal time is the valuation" (cor:valuation); P3 Cor 5.6 and
Prop 5.3 (card 5, Theorem 4). Stage 5 brief, item d.

**Lean files:** `SRFormal/HPL/PassChain.lean`, `SRFormal/HPL/Automaton.lean`

## Paper statement (plain language)

The pass operator T_a defines an action of the pass monoid (ℕ, +, 0) on A^κ by n·x := T_aⁿ(x), and
O_n = n·O₀. This is the iteration of a single operator on a single state space (P3 Cor 5.6),
indexed by End(x) ≅ (ℕ, +, 0). When δ = 0 causal time advances while the state remains static.

## Lean statements

```lean
abbrev passAction (S δ a) : AddAction ℕ (ℕ → V)          -- n +ᵥ x = T_a^[n] x
theorem O_eq_vadd (n) : O S δ a n = n +ᵥ O S δ a 0
theorem vadd_const_of_zero (hz : ∀ x, δ x = 0) (n) : n +ᵥ O S δ a 0 = O S δ a 0

-- the automaton, in the category of types
def Tmor : (ℕ → V) ⟶ (ℕ → V) := TypeCat.ofHom (T S δ a)
noncomputable def automaton : BordDir ⥤ Type := FreeSym.Zfun (ℕ → V) (Tmor S δ a)   -- Theorem 4
instance : (automaton S δ a).Braided
theorem automaton_f : Z.map f ≫ (λ_ _).hom = (λ_ _).hom ≫ Tmor S δ a            -- Z(f) = T_a
theorem automaton_f_pow (n z) : (λ_ _).hom (Z.map (End.of f ^ n).asHom z) = (T S δ a)^[n] ((λ_ _).hom z)
theorem O_eq_automaton (n z) (hz : (λ_ _).hom z = O 0) : (λ_ _).hom (Z.map (fⁿ) z) = O n
```

## Differences from the paper

1. **The automaton lives in Type.** T_a is affine, not linear, so it is not a morphism of a linear
   category. Stage 1's freeness (Theorem 4) holds in any symmetric monoidal category, so it is
   applied to the cartesian monoidal category of types. Z(x) is 𝟙 ⊗ A⟦κ⟧, identified with A⟦κ⟧ by
   the left unitor.
2. **Not formalized:** that A^κ is free and κ-adically complete over the complete discrete
   valuation ring k[[κ]] with uniformizer κ. In the sequence model, completeness holds by
   construction. Also not formalized: "the order equals n exactly when the κ^n-coefficient is
   non-zero" (the definition of the κ-adic order). The vanishing of δ at the U(1) level is P2
   Cor "abelian-delta" (Stage 7); here δ = 0 is a hypothesis.

**Sign-off:** ☐ approved ☐ changes requested
