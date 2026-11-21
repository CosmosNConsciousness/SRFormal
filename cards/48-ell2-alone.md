# Card 48 — The leading coefficient of each pass is built from ℓ₂ alone

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Thm "The n-th pass contributes at filtration degree n", second sentence,
and its proof (the tree count). Stage 5 brief, item c.

**Lean file:** `SRFormal/HPL/Ell2.lean`

## Paper statement (plain language)

The κ^{n+1}-coefficient of O_{n+1} − O_n is built from ℓ₂ alone: a tree of depth n+1 with weight
exactly κ^{n+1} has n+1 internal vertices, all binary.

## Lean statements

```lean
def BilinRaises (B : (ℕ → V) →ₗ (ℕ → V) →ₗ (ℕ → V)) : Prop :=   -- B(F^a, F^b) ⊆ F^{a+b+1}
structure Raises2 (E) : Prop where                                -- E x ∈ F², Lipschitz by 2
  into : ∀ x, E x ∈ Fil R V 2
  lip : ∀ m x y, x - y ∈ Fil R V m → E x - E y ∈ Fil R V (m + 2)
theorem raises1_bilin_add (hB) (hE) : Raises1 (fun x => B x x + E x)

theorem ell2_alone (hK) (hB) (hE) (a n) :
    (O S (fun x => B x x + E x) a (n+1) - O S (fun x => B x x + E x) a n) -
      (O S (fun x => B x x) a (n+1) - O S (fun x => B x x) a n) ∈ Fil R V (n + 2)

-- the concrete κℓ₂ term for a bilinear ℓ : V → V → V
def cauchyKappa (ℓ) : (ℕ → V) →ₗ (ℕ → V) →ₗ (ℕ → V)     -- (κ (x ⋆ y))_m = Σ_{i<m} ℓ(x_i, y_{m−1−i})
theorem cauchyKappa_raises (ℓ) : BilinRaises (cauchyKappa ℓ)
```

## Differences from the paper

1. **Stated by comparison, not by trees.** δ is split as B(x, x) + E(x): B is the κℓ₂ part
   (bilinear, raising degree by one), and E is the rest, with the estimates by two that the terms
   κ^{k−1}ℓ_k, k ≥ 3, have. The theorem says that the increments for δ and for δ₂ = B(x, x) agree
   modulo F^{n+2}. So their κ^{n+1}-coefficients coincide, and that coefficient depends on ℓ₂
   alone. The tree expansion itself is not formalized.
2. **The k ≥ 3 terms are not constructed.** Building κ^{k−1}ℓ_k(x, …, x)/k! from multilinear ℓ_k on
   V⟦κ⟧ (multiple Cauchy products, with 1/k!) is not formalized. Any E with the two estimates may be
   used. The κℓ₂ term is constructed concretely (`cauchyKappa`), without the factor 1/2, which can
   be absorbed into ℓ.

**Sign-off:** ☐ approved ☐ changes requested
