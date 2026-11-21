# Card 18 — The Hodge decomposition and the Coulomb gauge on C_N

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.4 (ℋ¹ = ker dᵀ ⟂ im d); P2 §6.2 (pr_ℋ¹, the orthogonal projection
onto ℋ¹) and P2 Rem 6.15. Stage 3 brief, item b.

**Lean file:** `SRFormal/U1/Hodge.lean`

Conventions for all U(1) cards (16–31): `N` is a natural number with `0 < N`, written
`[NeZero N]`. Vertices and edges are `Fin N`, with `+` and `−` taken mod N. Edge j runs from
vertex j to vertex j+1.

## Paper statement (plain language)

The 1-cochains split orthogonally as im d ⊕ ker dᵀ. The harmonic projection of a 1-cochain is
its constant part. In gauge terms (discrete Coulomb gauge dᵀA = 0), each connection is
equivalent under small gauge transformations, A ↦ A + dφ, to exactly one harmonic one, namely
its mean.

## Lean statements

```lean
-- over ℝ, with the standard dot product ⬝ᵥ
theorem exact_dotProduct_harmonic (φ h) (hh : dᵀ *ᵥ h = 0) : (d *ᵥ φ) ⬝ᵥ h = 0   -- im d ⟂ ker dᵀ
theorem isCompl_range_ker : IsCompl (range d) (ker dᵀ)                         -- Ω¹ = im d ⊕ ker dᵀ
theorem exact_iff_orthogonal_harmonic (ψ) :
    (∃ φ, d *ᵥ φ = ψ) ↔ ∀ h, dᵀ *ᵥ h = 0 → ψ ⬝ᵥ h = 0                         -- im d = (ker dᵀ)ᗮ

noncomputable def mean (ψ : Fin N → ℝ) : ℝ := (∑ j, ψ j) / N
noncomputable def harmonicProj : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)                 -- ψ ↦ const N (mean ψ)
theorem harmonicProj_harmonic (ψ) : dᵀ *ᵥ harmonicProj ψ = 0
theorem sub_harmonicProj_exact (ψ) : ∃ φ, d *ᵥ φ = ψ - harmonicProj ψ
theorem harmonicProj_idem (ψ) : harmonicProj (harmonicProj ψ) = harmonicProj ψ
theorem sub_harmonicProj_orthogonal (ψ h) (hh : dᵀ *ᵥ h = 0) : (ψ - harmonicProj ψ) ⬝ᵥ h = 0

theorem hodge_decomposition (ψ : Fin N → ℝ) :                                  -- Coulomb gauge
    ∃! h, dᵀ *ᵥ h = 0 ∧ ∃ φ, ψ = d *ᵥ φ + h
```

## Differences from the paper

1. **The orthogonal projection is given explicitly.** pr_ℋ¹ is the map ψ ↦ (mean ψ)·𝟙. The
   Lean proves the properties that characterize the orthogonal projection onto ker dᵀ: its image
   is harmonic, it is idempotent, and ψ − pr ψ is exact and orthogonal to every harmonic
   cochain. It does not use Mathlib's `orthogonalProjection` on a Euclidean space.
2. **The Coulomb gauge as a uniqueness statement.** "Harmonic projection = the constant part"
   is stated as: the harmonic summand h in ψ = dφ + h exists and is unique, and it is
   `harmonicProj ψ` (the proof shows this).
3. **Real scalars and the standard inner product.** Connections are 𝔲(1)-valued; here they are
   recorded by their real coefficient (card 21), with ⟨a, b⟩ = Σ_j a_j b_j.

**Sign-off:** ☐ approved ☐ changes requested
