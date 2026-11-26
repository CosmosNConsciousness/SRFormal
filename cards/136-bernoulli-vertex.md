# Card 136 — The lattice gauge generator at all orders: Bernoulli coefficients

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P2 §sec:sdr-lift: "{ℓ_k}_{k≥2} … for 𝔤-valued fields it is the cyclic
L∞-structure of the BV master action of lattice gauge theory on the causal base". Author decision
(Stage 17): the vertices come from the BCH/Bernoulli series of lattice gauge transformations. P2
Cor cor:delta-derived: "the interaction vertices are the brackets ℓ_k for k ≥ 2". Stage 19, item 3,
extending card 133 to all orders.

**Lean file:** `SRFormal/HDA/BernoulliVertex.lean`

## Lean statements

```lean
evalT N f a := aeval a (trunc N f)                   -- f(a) for aᴺ = 0
theorem evalT_mul (ha : a ^ N = 0) : evalT N (f * g) a = evalT N f a * evalT N g a
β := bernoulliPowerSeries ℚ                           -- z/(eᶻ − 1) = Σ Bₙ zⁿ/n!
φt := mk (fun n => (-1)^n / (n+1)!)                   -- (1 − e⁻ᶻ)/z
theorem φt_mul_β : φt * β = evalNegHom (exp ℚ)        -- φ̃ β = e⁻ᶻ
theorem φt_mul_βneg : φt * evalNegHom β = 1           -- φ̃ β(−z) = 1
adOp A := mulLeft A − mulRight A                      -- ad_A
genB N A X Y := β(ad_A) X − β(−ad_A) Y
dexpB N A W := e^A · φ̃(ad_A) W
theorem gauge_generator_bernoulli (hA : IsNilpotent A) (hN : adOp A ^ N = 0) :
    X * exp A - exp A * Y = dexpB N A (genB N A X Y)
-- agreement with card 133 in the cubic truncation (I³ = 0, A ∈ I)
theorem adOp_cube : adOp A ^ 3 = 0
theorem genB_eq_gen : genB 3 A X Y = gen A X Y        -- the Bernoulli generator is card 133's gen
theorem dexpB_eq_dexp : dexpB 3 A W = dexp A W        -- e^A φ̃(ad_A) is card 133's derivative of exp
```

The ℓ_{k+1}-vertex is the ad_Aᵏ coefficient:
(Bₖ/k!)(ad_Aᵏ X − (−1)ᵏ ad_Aᵏ Y), with X = −c(src), Y = −c(tgt).

## Non-vacuity

- **The Bernoulli coefficients are forced, not chosen.** The identity uses φ̃β = e^{−z} and
  φ̃β(−z) = 1, derived from Mathlib's `bernoulliPowerSeries_mul_exp_sub_one`, together with the
  conjugation e^{−A}Xe^{A} = e^{−ad_A}X (exp of the commuting operators L_A, R_A).
- **Through cubic order it is card 133's generator,** which card 133 showed is the unique solution.
- **With any other coefficients the identity fails:** the β(z)-coefficients are determined by
  φ̃β = e^{−z} in ℚ⟦z⟧.

## Differences from the paper

1. **dexp at all orders is taken in the form e^A φ̃(ad_A)** (the classical derivative of exp).
   Its agreement with the directly written derivative Σ_k Σ_{i+j=k} A^iWA^j/(k+1)! is proved
   through cubic order (`dexpB_eq_dexp`, card 133). At all orders, that identification is the
   classical formula. It is not proved here; it needs a two-variable divided-difference
   identity for commuting nilpotent operators. *(Stage 21: proved at all orders, for any
   derivation-like D, in card 140, `der_exp`.)*
2. **The ghost–field component only.** The L∞-relations of the structure extending ℓ₁ involve the
   antifield components and the ghost bracket ½[c,c]. That bracket vanishes for even ghosts, so
   the relations need Grassmann-odd ghosts (deferred, Roadmap). Not attempted. *(Stage 21: done
   in cards 140, 141.)*
3. **A nilpotent:** the series are finite. This is the setting of the perturbative (ϰ-adic)
   expansion on a finite base.

**Sign-off:** ☒ approved — 2026-11-26
