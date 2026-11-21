# Card 58 — The total space and the split idempotent

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3.1, the paragraph "The total space and split idempotent" before Def
"The Realization maps". Stage 6 brief, item e.

**Lean file:** `SRFormal/Classes/Basic.lean`

## Paper statement (plain language)

When h is additive the splitting is additive: π₀Being(X) = ker A ⊕ S_h(π₀Becoming(X)). The first
summand is an extension 0 → J(X) → ker A →θ ker q → 0: a topologically trivial class is determined
by its curvature up to its flat holonomy.

## Lean statements

```lean
theorem total_split (S : Bc →+ Be) (hS : ∀ p, GaugeFixedOver σ p (S p)) :
    IsCompl H.A.ker S.range                                            -- Be = ker A ⊕ S_h(Bc)
theorem kerA_extension :
    H.J ≤ H.A.ker ∧ (∀ O, A O = 0 → q (θ O) = 0) ∧                     -- θ : ker A → ker q
      (∀ O, A O = 0 → (θ O = 0 ↔ O ∈ H.J)) ∧                           -- its kernel is J
      (∀ f, q f = 0 → ∃ O, A O = 0 ∧ θ O = f)                          -- it is onto ker q
```

## Differences from the paper

1. **The splitting needs an additive Synthesis map.** "When h is additive" is read as: given an
   additive Synthesis map S_h. By card 55 one exists when h is additive *and J is divisible*.
2. **The extension needs no additivity.** The exact sequence 0 → J → ker A → ker q → 0 holds for
   every section.

**Sign-off:** ☐ approved ☐ changes requested
