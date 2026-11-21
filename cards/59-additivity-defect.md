# Card 59 — The additivity defect

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3.6, Def "The additivity defect" (def:delta), Lem "Landing"
(lem:delta-class), Thm "Additivity in the stable sector" (thm:delta-vanishes). Stage 6 brief,
item f.

**Lean file:** `SRFormal/Classes/Basic.lean`

## Paper statement (plain language)

Def_h(x, y) := h(x+y) − h(x) − h(y) lies in ker q. If h is additive, Def_h ≡ 0, ε is a
homomorphism, additive Synthesis maps exist, the sum of two gauge-fixed classes is gauge-fixed, and
GF = ker ε is a subgroup.

## Lean statements

```lean
def addDefect (σ) (x y : P) : F := σ.h (x + y) - σ.h x - σ.h y
theorem addDefect_mem (x y) : q (addDefect σ x y) = 0 ∧ addDefect σ x y ∈ d.range      -- Landing
theorem delta_vanishes (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) :
    (∀ x y, addDefect σ x y = 0) ∧
    (∀ O O', residual σ (O + O') = residual σ O + residual σ O') ∧
    (∀ O ∈ GF σ, ∀ O' ∈ GF σ, O + O' ∈ GF σ) ∧
    GF σ = ((residualHom σ hadd).ker : Set Be)
-- additive Synthesis maps: additive_synthesis_exists (card 55), with J divisible
```

## Differences from the paper

1. **"Additive Synthesis maps exist" needs J divisible**, as in card 55. The other conclusions hold
   for every additive h.

**Sign-off:** ☐ approved ☐ changes requested
