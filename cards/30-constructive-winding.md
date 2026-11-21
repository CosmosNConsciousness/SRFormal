# Card 30 — The winding is computable (P3 Thm 4.9 at U(1))

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3 Thm 4.9 ("Type Evaluation of the Physical Witness") and its proof at the
U(1) level: "The charge n is then read off the lift, as the winding w(θ) = (θ_N − θ_0)/2π of the
lifted gauge transformation, which for the winding sector A⁽ⁿ⁾ is n: a specific integer,
computed from the same causal datum." Stage 3 brief, item h.

**Lean file:** `SRFormal/U1/Constructive.lean`

## Paper statement (plain language)

The charge is a specific integer computed from the lift, not inferred from the non-triviality
of a group. At U(1) it is w(θ) = (θ_N − θ_0)/2π, and it equals n for the winding sector A⁽ⁿ⁾.

## Lean statements

```lean
-- a lift given in turns: θ_j = 2π τ_j with τ : ℤ → ℚ
def windingTurns (N : ℕ) (τ : ℤ → ℚ) : ℤ := ⌊τ N - τ 0⌋               -- computable

theorem winding_eq_windingTurns (τ : ℤ → ℚ) (hθ : (fun j => 2 * π * (τ j : ℝ)) ∈ gaugeGroup N) :
    winding ⟨_, hθ⟩ = windingTurns N τ
theorem windingTurns_thetaM (n : ℤ) : windingTurns N (fun j => n * j / N) = n
theorem thetaM_eq_turns (n j : ℤ) : thetaM N n j = 2 * π * ((n * j / N : ℚ) : ℝ)

example : windingTurns 5 (fun j => (3 : ℤ) * j / (5 : ℕ)) = 3 := windingTurns_thetaM 3
#eval windingTurns 5 (fun j => 3 * j / 5)     -- 3
#eval windingTurns 7 (fun j => -2 * j / 7)    -- -2
#eval windingTurns 4 perturbedLift            -- 2   (τ_j = 2j/4 + a period-4 perturbation)
```

The winding of every lift is an integer by its type (`winding θ : ℤ`), and it is
(θ_N − θ_0)/2π by `winding_eq_div` (card 24).

## Differences from the paper

1. **Only the computational content.** The type-theoretic part of Thm 4.9 (the class of σ in
   π_{k+1}(ΠÊ_ω), the term of the second-order identity type that cancels the obstruction) is
   out of reach (docs/Roadmap.md, P3 §3–§4). What is formalized is the U(1) computation the
   proof rests on.
2. **Lifts in turns, with rational values.** Real numbers are not computable in Lean, so an
   executable function cannot take θ : ℤ → ℝ. A lift is given as θ = 2πτ with τ rational,
   which covers the winding sectors θ⁽ⁿ⁾ (`thetaM_eq_turns`). `winding_eq_windingTurns` proves
   that the computed value is the winding whenever θ = 2πτ is a lifted gauge transformation.
3. **The floor.** τ_N − τ_0 is already an integer for a genuine lift. The floor only produces a
   value of type ℤ; it changes nothing for genuine lifts.
4. **No new axiom for the examples.** The `example` is proved by `windingTurns_thetaM`, not by
   `native_decide` (which would add an axiom). The `#eval`s run the compiled function.

**Sign-off:** ☐ approved ☐ changes requested
