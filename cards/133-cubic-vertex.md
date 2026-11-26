# Card 133 — The interaction vertices on C_N through ℓ₃, from the lattice gauge generator

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:**
- P2 §sec:sdr-lift: "{ℓ_k}_{k≥2} denotes an L∞-structure on A^{BV}_𝒢 extending Q_free: for
  𝔤-valued fields it is the cyclic L∞-structure of the BV master action of lattice gauge theory
  on the causal base, whose restriction to the field sector Ω⁰_red⊗𝔤 ⊕ Ω¹⊗𝔤 is the restriction
  of the brackets of Theorem [brackets] along the inclusion of the worldline C_N into the HDA".
- P2 Cor cor:delta-derived (The interaction vertices): "The free differential is ℓ₁, and the
  interaction vertices are the brackets ℓ_k for k ≥ 2."

Author decision (Stage 17 brief, item 2): ℓ_k are the cyclic L∞-structure of the lattice gauge
BV master action, restricted along C_N ↪ HDA, with vertices from the BCH/Bernoulli series of
lattice gauge transformations. Stage 17, item (d) (phase E content form).

**Lean file:** `SRFormal/HDA/GaugeVertex.lean`

## Lean statements

```lean
-- an associative ℚ-algebra R, a two-sided ideal I with I³ = 0, A ∈ I (truncation at cubic order)
expT3 A := 1 + A + ½A²
dexp A W := W + ½(AW + WA) + ⅙(A²W + AWA + WA²)          -- e^{A+εW} = e^A + ε·dexp A W
gen A X Y := (X − Y) + ½[X + Y, A] + (1/12)[A, [A, X − Y]]
theorem gauge_generator : X * expT3 A - expT3 A * Y = dexp A (gen A X Y)
                                           -- e^{εX} e^A e^{−εY} = e^{A + ε·gen}, to first order in ε
theorem dexp_eq_zero : dexp A V = 0 → V = 0
theorem gauge_generator_unique : X e^A − e^A Y = dexp A W → W = gen A X Y
-- on a precubical set, gauge transformation e^{−c}: X = −c(src e), Y = −c(tgt e)
def vertex3 P A c e := (1/12) • ⁅A e, ⁅A e, d₀c e⁆⁆
theorem generator_on_edge :
    gen (A e) (−c (src e)) (−c (tgt e)) = d₀ c e + P.l10 ℚ A c e + vertex3 P A c e
theorem vertex3_ne_zero (P) (e) (src e ≠ tgt e) : ∃ A c, vertex3 P A c e ≠ 0      -- 𝔤 = 𝔤𝔩₂(ℚ)
```

## Non-vacuity

- **The coefficients are computed, not chosen.**
  - `gen` is the unique solution of the exponential equation (`gauge_generator_unique`).
  - Its quadratic coefficient ½ and cubic coefficient 1/12 (Bernoulli B₂/2!) come from an
    identity in the truncated algebra.
  - With another cubic coefficient the identity fails: the A²(X−Y) terms do not match.
- **The ℓ₂ match is P2's claim, proved.** The quadratic part of the gauge generator is card 72's
  ℓ₂ (`l10`), the restriction of the brackets of Thm "The brackets" to the field sector. The
  generator is defined by the gauge action, not by the cup product. So `generator_on_edge` checks
  P2's sentence, rather than restating it.
- **ℓ₃ is non-zero for non-abelian 𝔤** (`vertex3_ne_zero`). For abelian 𝔤 it vanishes, with ℓ₂
  (card 79).

## Differences from the paper

1. **The ghost–field component only:** the part of the master action's Hamiltonian vector field
   acting on (c, A). The antifield components and the cyclic pairing are not built.
2. **Through cubic order** (ℓ₁, ℓ₂, ℓ₃). The full Bernoulli series ad_A/(e^{ad_A} − 1) is not
   stated; the truncation I³ = 0 is the order needed for ℓ₃.
3. **Normalization:** `vertex3` is the cubic Taylor coefficient of the generator, i.e. the vertex
   as it enters δ. In the convention δ(x) = Σ ℓ_k(x,…,x)/k!, with the ghost in one of three
   slots, ℓ₃(A, A, c) = 2 · vertex3.
4. **𝔤 is realized in an associative ℚ-algebra** (the commutator bracket), as for a matrix group.

**Sign-off:** ☐ approved ☐ changes requested
