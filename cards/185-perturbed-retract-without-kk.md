# Card 185 — The perturbed retract without K̂² = 0: a counterexample to P2's sentence

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.
**Paper finding:** the sentence below is false as written, for (SDR1) p_δ i_δ = 1.

**Paper reference:** P2 §6.6 (sec:sdr-lift). Text of 2 December. Step 1 of 3 December.

**Lean files:** `SRFormal/HPL/NoKK.lean`, `SRFormal/HPL/HEData.lean`

## Paper statement

> "The replacement $\hat K\mapsto\hat K\partial\hat K$ preserves these identities and yields
> $\hat K^{2}=0$. The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
> $\hat K^{2}=0$, which only $K_\delta$ requires."

In plain language: the paper says the perturbed inclusion, projection and differential are fine
without K̂² = 0. That holds for their chain-map properties and for (∂_B^δ)² = 0. It fails for the
retract identity p_δ i_δ = 1: without K̂² = 0, the perturbed projection after the perturbed
inclusion need not be the identity.

## Lean statements

```lean
-- general identity, no K² = 0
theorem pδ_iδ_of_noKK (p_i : p ∘ₗ i = id) (K_i : K ∘ₗ i = 0) (p_K : p ∘ₗ K = 0) :
    (p - p ∘ₗ 𝒜 ∘ₗ K) ∘ₗ (i - K ∘ₗ 𝒜 ∘ₗ i) = id + p ∘ₗ 𝒜 ∘ₗ (K ∘ₗ K) ∘ₗ 𝒜 ∘ₗ i
-- the counterexample, 6 × 6 over ℚ, basis b₀, b₁, u, v, s, t in degrees 0, 1, −1, 0, 1, 2
theorem d_sq, dB_sq, i_chain, p_chain, p_i, homotopy, K_i, p_K   -- an SDR except K² = 0
theorem K_sq_ne_zero : K * K ≠ 0
theorem pert_sq : (d + δ) * (d + δ) = 0                           -- δ a perturbation
theorem X_left, X_right                                           -- X = (1 + δK)⁻¹
theorem iδ_chain : (d + δ) * iδ = iδ * dBδ                        -- holds
theorem pδ_chain : dBδ * pδ = pδ * (d + δ)                        -- holds
theorem dBδ_sq : dBδ * dBδ = 0                                    -- holds
theorem homotopyδ : 1 - iδ * pδ = (d + δ) * Kδ + Kδ * (d + δ)     -- (SDR2) holds
theorem pδ_iδ : pδ * iδ = (1 / 2 : ℚ) • 1                         -- (SDR1) fails
theorem pδ_iδ_ne_one : pδ * iδ ≠ 1
theorem Kδ_iδ_ne_zero : Kδ * iδ ≠ 0                              -- (SDR3) fails too
theorem pδ_Kδ_ne_zero : pδ * Kδ ≠ 0
theorem Kδ_sq_ne_zero : Kδ * Kδ ≠ 0
-- HPL/HEData.lean: the general statement without (SDR1), (SDR3)
def HEData.Perturbation.perturbed : HEData (dA + P.δ) P.dBδ
```

The data: ∂ b₀ = b₁, ∂ u = v, ∂ s = t; K v = u, K s = v, K t = s (so K² s = u, K² t = v);
i, p the inclusion of and projection to span(b₀, b₁), with ∂_B b₀ = b₁. The perturbation is
δ = N∂ − ∂N − N∂N for the degree-0 map N with N v = b₀, N b₁ = −s, so that
∂ + δ = (1 + N)∂(1 + N)⁻¹ squares to zero. The perturbed data are
i_δ = i − K𝒜i, p_δ = p − p𝒜K, ∂_B^δ = ∂_B + p𝒜i, K_δ = K − K𝒜K, with 𝒜 = (1 + δK)⁻¹δ.

## Proof

`pδ_iδ_of_noKK` expands the product: p i = 1, K i = 0 and p K = 0 kill every term except
p𝒜(KK)𝒜i. The counterexample is checked entry by entry (`mat_check`), through the explicit
matrices `Aop_eq`, `iδ_eq`, `pδ_eq`, `Kδ_eq`, `dBδ_eq`.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `pδ_iδ`, `pδ_iδ_ne_one` | (a), **refutes** | "The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use $\hat K^{2}=0$" (for (SDR1)) |
| `pδ_iδ_of_noKK` | (a) | the same sentence: the defect is exactly p𝒜K²𝒜i |
| `iδ_chain`, `pδ_chain`, `dBδ_sq`, `homotopyδ` | (a), confirms | the same sentence, for the chain-map properties, (∂_B^δ)² = 0 and (SDR2) |
| `K_sq_ne_zero`, hypothesis lemmas | non-vacuity | — |

**Non-vacuity.** Every hypothesis of the perturbation lemma except K² = 0 holds (`d_sq` …
`X_right`), and K² ≠ 0 (`K_sq_ne_zero`). The failure needs both ∂_B ≠ 0 and K² ≠ 0.

## Paper finding (Step 1 of 3 December, for the author)

The sentence "The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
$\hat K^{2}=0$, which only $K_\delta$ requires" is false for (SDR1). Without K̂² = 0,
p_δ i_δ = 1 + p𝒜K̂²𝒜i, and the counterexample has p_δ i_δ = ½ · 1. What holds without
K̂² = 0: i_δ and p_δ are chain maps, (∂_B^δ)² = 0, and (SDR2) for K_δ.

A possible correction: "The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ are chain
maps and $(\partial_B^\delta)^2=0$ without $\hat K^{2}=0$; the identity $p_\delta i_\delta=\id$
uses it." The paper's previous sentence, the replacement K̂ ↦ K̂∂K̂ (card 53, `SDR.ofNoKK`),
supplies K̂² = 0, so the construction of §6.6 is not affected. On Ŝ(A[1]) the replacement is
built into `SDR.symSDR` (card 190); card 191 shows K∂K = K − K²∂ and settles when the
replacement preserves a coalgebra homotopy.

## Wording check (after Step 7 of 3 December)

A proposed replacement for the sentence: "Without K̂²=0 the perturbed i_δ and p_δ are still chain
maps, ∂_B^δ still squares to zero and K_δ is still a homotopy; the identity p_δ i_δ=1 uses K̂²=0,
which the replacement supplies."

- **"still chain maps", "still squares to zero", "still a homotopy"**: proved in general,
  `HPL/HEData.lean`. `HEData.Perturbation.perturbed` assumes only chain complexes, chain maps
  i, p, K with 1 − ip = ∂K + K∂ and a perturbation; no (SDR1), no Ki = 0, pK = 0, no K² = 0.
  It returns i_δ, p_δ chain maps, (∂_B^δ)² = 0 and 1 − i_δ p_δ = (∂ + δ)K_δ + K_δ(∂ + δ).
- **"p_δ i_δ = 1 uses K̂² = 0"**: `pδ_iδ_of_noKK` (the defect is p𝒜K²𝒜i) and `pδ_iδ_ne_one`.
- **Not in the draft:** the side conditions (SDR3) also use K̂² = 0. In the counterexample
  K_δ i_δ ≠ 0, p_δ K_δ ≠ 0 and K_δ² ≠ 0 (`Kδ_iδ_ne_zero`, `pδ_Kδ_ne_zero`, `Kδ_sq_ne_zero`).
  Since P2's Def SDR includes (SDR3), "K_δ is still a homotopy" is right only in the sense of
  (SDR2). Suggested completion: "… the identity p_δ i_δ = 1 and the side conditions
  K_δ i_δ = 0, p_δ K_δ = 0, K_δ² = 0 use K̂² = 0, which the replacement supplies."

## Differences from the paper

1. **Finite-dimensional, over ℚ.** The counterexample is a 6-dimensional graded complex. The
   paper's setting is Ŝ(A[1]) over ℝ[[ϰ]]; the general identity `pδ_iδ_of_noKK` holds over any
   commutative ring.
2. **δ is linear here.** A linear perturbation is a special case of the paper's δ.

**Sign-off:** ☒ approved — 2026-12-02
