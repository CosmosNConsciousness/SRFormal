# Card 19 — The spectrum of Δ₀ on C_N

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.3, eq. (LCN-eigenvalues) and the orthonormal eigenvectors; P1 §4.7
(the spectrum is discrete, real, non-negative, bounded in [0,4]); P1 §4.8, eq.
(kinetic-spectrum). Stage 3 brief, item c.

**Lean file:** `SRFormal/U1/Spectrum.lean`

Conventions for all U(1) cards (16–31): `N` is a natural number with `0 < N`, written
`[NeZero N]`. Vertices and edges are `Fin N`, with `+` and `−` taken mod N. Edge j runs from
vertex j to vertex j+1.

## Paper statement (plain language)

The eigenvalues of Δ₀ are λ_k = 4 sin²(πk/N), k = 0, …, N−1, with orthonormal eigenvectors
ψ_k(j) = N^{-1/2} e^{2πijk/N}. As a symmetric matrix of size N, Δ₀ has exactly N eigenvalues,
and they are real, non-negative and lie in [0, 4]. So Spec(Δ₀) = {4 sin²(πk/N) | k = 0, …, N−1}.

## Lean statements

```lean
noncomputable def chi (N : ℕ) (x : ℤ) : ℂ := Complex.exp (2 * π * I * x / N)
noncomputable def psi (k : ℤ) (j : Fin N) : ℂ := ((√N)⁻¹ : ℝ) * chi N (j.val * k)
noncomputable def eigenvalue (N : ℕ) (k : ℤ) : ℝ := 4 * Real.sin (π * k / N) ^ 2
def herm (u v : Fin N → ℂ) : ℂ := ∑ j, star (u j) * v j

theorem lap0_psi (k : ℤ) : lap0 N ℂ *ᵥ psi k = (eigenvalue N k : ℂ) • psi k
theorem psi_modEq {k l : ℤ} (h : k ≡ l [ZMOD N]) : psi k = psi l
theorem herm_psi (k l : ℤ) : herm (psi k) (psi l) = if k ≡ l [ZMOD N] then 1 else 0
theorem herm_psi_fin (k l : Fin N) : herm (psi k) (psi l) = if k = l then 1 else 0
theorem sum_psi (i j : Fin N) : ∑ k : Fin N, star (psi k i) * psi k j = if i = j then 1 else 0
theorem fourier_inversion (v) (j) : v j = ∑ k : Fin N, herm (psi k) v * psi k j
theorem herm_lap0 (u v) : herm u (lap0 N ℂ *ᵥ v) = herm (lap0 N ℂ *ᵥ u) v

theorem lap0_eigenvalue_iff (μ : ℂ) :
    (∃ v, v ≠ 0 ∧ lap0 N ℂ *ᵥ v = μ • v) ↔ ∃ k : Fin N, μ = (eigenvalue N k : ℂ)
theorem eigenvalue_nonneg (N) (k) : 0 ≤ eigenvalue N k
theorem eigenvalue_le_four (N) (k) : eigenvalue N k ≤ 4
theorem lap0_eigenvalue_real_bounds (μ) (h : μ is an eigenvalue of lap0 N ℂ) :
    ∃ r : ℝ, μ = r ∧ 0 ≤ r ∧ r ≤ 4
```

## Differences from the paper

1. **The full spectrum, not only the eigenpairs.** Besides Δ₀ψ_k = λ_kψ_k, the Lean proves that
   these are *all* the eigenvalues (`lap0_eigenvalue_iff`, eq. (kinetic-spectrum)). The proof
   uses orthonormality, completeness (`sum_psi`, `fourier_inversion`) and the Hermitian symmetry
   of Δ₀. "Real, non-negative, in [0, 4]" then follows from the formula for λ_k.
2. **"Exactly N eigenvalues counted with multiplicity".** This is represented by the N
   orthonormal eigenvectors ψ_0, …, ψ_{N−1}, which form a basis by Fourier inversion. A
   characteristic polynomial is not used.
3. **Integer mode index.** ψ_k and λ_k are defined for every integer k. They depend on k only
   mod N (`psi_modEq`), and orthonormality is stated both mod N and for k ∈ {0, …, N−1}.
4. **The non-negativity proof.** The paper derives it from Δ₀ = dᵀd being a Gram matrix. Here it
   follows from the explicit eigenvalues. The Gram-matrix fact φᵀΔ₀φ = Σ(dφ)_j² ≥ 0 is proved
   separately in card 21 (`lap0_nonneg`).
5. **Pairing convention.** `herm` is conjugate-linear in the first argument.

**Sign-off:** ☐ approved ☐ changes requested
