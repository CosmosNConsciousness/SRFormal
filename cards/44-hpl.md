# Card 44 — The Homological Perturbation Lemma

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §2.3, Thm "Homological Perturbation Lemma (HPL)" (thm:HPL), eqs.
(HPL-i)–(HPL-dB). Stage 5 brief, item a.

**Lean file:** `SRFormal/HPL/Lemma.lean`

**Mathlib check.** Mathlib has no homological perturbation lemma; it is proved here from the SDR
structure of card 32.

## Paper statement (plain language)

Let (A, B, i, p, K) be an SDR and δ a perturbation of degree +1 with (∂_A + δ)² = 0 such that
id + δK is invertible. Then i_δ = Σ(−Kδ)^k i, p_δ = p Σ(−δK)^k, K_δ = K Σ(−δK)^k and
∂_B^δ = ∂_B + p Σ(−δK)^k δ i form an SDR between (A, ∂_A + δ) and (B, ∂_B^δ).

## Lean statements

```lean
structure SDR.Perturbation (S : SDR dA dB) where
  δ : A →ₗ[R] A
  sq : (dA + δ) ∘ₗ (dA + δ) = 0
  X : A →ₗ[R] A                                       -- (id + δK)⁻¹
  X_left : X ∘ₗ (id + δ ∘ₗ S.K) = id
  X_right : (id + δ ∘ₗ S.K) ∘ₗ X = id

def Aop := X ∘ₗ δ                                     -- 𝒜 = (id + δK)⁻¹ δ
theorem key (x) : dA (𝒜 x) + 𝒜 (dA x) + 𝒜 (i (p (𝒜 x))) = 0      -- ∂𝒜 + 𝒜∂ = −𝒜ip𝒜
def iδ := i − K ∘ₗ 𝒜 ∘ₗ i;   def pδ := p − p ∘ₗ 𝒜 ∘ₗ K
def Kδ := K − K ∘ₗ 𝒜 ∘ₗ K;   def dBδ := dB + p ∘ₗ 𝒜 ∘ₗ i
def perturbed : SDR (dA + P.δ) P.dBδ                  -- the HPL

theorem iδ_inverse_form (b) : iδ b + K (δ (iδ b)) = i b                 -- i_δ = (id + Kδ)⁻¹ i
theorem invKδ_left (y) / invKδ_right (y)                                 -- (id + Kδ)⁻¹ = id − K𝒜
theorem pδ_eq (x) : pδ x = p (X x)                                       -- p_δ = p (id + δK)⁻¹
theorem Kδ_eq (x) : Kδ x = K (X x)                                       -- K_δ = K (id + δK)⁻¹
theorem dBδ_eq (b) : dBδ b = dB b + p (X (δ (i b)))                      -- ∂_B + p (id + δK)⁻¹ δ i
```

## Differences from the paper

1. **Inverses in place of the series**, as the brief asks. "id + δK is invertible" is the data of
   a two-sided inverse X. Then id + Kδ is invertible too, with inverse id − K𝒜 (`invKδ_left`,
   `invKδ_right`). i_δ is (id + Kδ)⁻¹ i, and p_δ, K_δ, ∂_B^δ use (id + δK)⁻¹, matching the series
   term by term. Card 45 gives the series form.
2. **The proof.** Everything follows from one identity, ∂𝒜 + 𝒜∂ = −𝒜 i p 𝒜. It is proved by
   multiplying ∂𝒜 + 𝒜∂ + 𝒜ip𝒜 by (id + δK) on the left and (id + Kδ) on the right.
3. **No degrees.** As in card 32, the lemma is stated on total modules. The degree of δ is not
   used.

**Sign-off:** ☐ approved ☐ changes requested
