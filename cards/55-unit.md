# Card 55 — Analysis retracts Synthesis

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3.3, Thm "Analysis retracts Synthesis" (thm:unit). Stage 6 brief,
item b.

**Lean file:** `SRFormal/Classes/Basic.lean`

## Paper statement (plain language)

(i) J(X) = ker θ ∩ ker A. For every p the classes gauge-fixed over p form exactly one coset of J.
Hence Synthesis maps exist, additive ones when h is additive, and two of them differ by a map
Bc → J vanishing at 0 (a homomorphism when both are additive). (ii) A ∘ S_h = id.

## Lean statements

```lean
theorem mem_J_iff (O) : O ∈ H.J ↔ θ O = 0 ∧ A O = 0
theorem J_eq : H.J = θ.ker ⊓ A.ker                                                    -- (i)
theorem gaugeFixed_coset (p) :                                                        -- (i)
    ∃ O₀, GaugeFixedOver σ p O₀ ∧ ∀ O, GaugeFixedOver σ p O ↔ O - O₀ ∈ H.J
theorem synthesis_exists : Nonempty (SynthesisMap σ)                                  -- (i)
theorem synthesis_diff (S S') : (∀ p, S.S p - S'.S p ∈ H.J) ∧ S.S 0 - S'.S 0 = 0     -- (i)
def synthesisDiffHom (S S' : Bc →+ Be) (hS hS') : Bc →+ H.J                           -- additive case
def gfSubgroup (σ) (hadd) : AddSubgroup Be                -- the classes gauge-fixed over some p
theorem additive_synthesis_exists (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y)
    [DivisibleBy H.J ℤ] : ∃ S : Bc →+ Be, ∀ p, GaugeFixedOver σ p (S p)               -- (i)
theorem A_S (S) (p) : A (S.S p) = p                                                   -- (ii)
```

## Differences from the paper

0. **The finitely generated case without Baer (card 183).** When π₀Becoming(X) is finitely
   generated and J is a quotient of a real vector space, card 183 builds additive Synthesis maps
   on the cyclic generators by explicit division in J, and makes the non-additive Synthesis map
   explicit. The general statement below (`additive_synthesis_exists`) is kept.

1. **Additive Synthesis maps need J divisible (an extra hypothesis).** The paper proves this case
   by splitting 0 → J → G → Bc → 0, and gets the splitting from "J is a quotient of a real vector
   space, hence divisible, hence injective". In the abstract setting J carries no such structure.
   So, as the brief says, divisibility of J is a hypothesis (`DivisibleBy H.J ℤ`). The splitting
   itself is the paper's argument: a divisible group is an injective ℤ-module (Mathlib's
   `Module.Baer.of_divisible`). Without divisibility the conclusion can fail, because an extension
   0 → J → G → Bc → 0 need not split (for example 0 → ℤ →(×2) ℤ → ℤ/2 → 0).
2. **"One coset of J"** is stated as: there is O₀ gauge-fixed over p, and O is gauge-fixed over p
   iff O − O₀ ∈ J.

**Sign-off:** ☒ approved — 2026-11-21
