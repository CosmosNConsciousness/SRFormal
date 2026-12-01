# Card 160 — Spectra: Ω-spectra, shifts, Hℤ, and the abelian group of classes

**Status:** definitions, plus one generic theorem. Checked with `--cubical --safe --guardedness`.
No postulates. Classes: (b) for the definitions, (a) generic for `classesAb`. Step 3 of the build
order (L-S).

**Paper reference:**
- P1 §2.3: "the stable enhancement $\mathrm{Stab}(\mathcal{E}_\omega)\hookrightarrow
  T\mathcal{E}_\omega$ …, where fiber and cofiber sequences coincide";
- eq. (u1-shape): "$\Pi\widehat{\mathbb{E}}_\omega\simeq\Sigma^2H\mathbb{Z}$";
- eq. (left-corner): "$\Sigma^{-1}\Pi\flat_{dR}\Ebom$";
- Def being-becoming: "Because $\mathcal{E}_\omega(X,-)$ … is additive on
  $\mathrm{Stab}(\mathcal{E}_\omega)$, these are abelian groups".

**Agda file:** `agda/SRFormal/Spectra.agda` (generic, no `--cohesion`)

## Agda statements

```agda
record ΩSpectrum : space : ℕ → Pointed ;  σ : (n : ℕ) → space n ≃∙ Ω (space (suc n))
toSpectrum : ΩSpectrum → Spectrum ℓ-zero       -- cubical's ℤ-indexed spectra (after van Doorn)
Σ¹, Σ[_], Σ⁻¹                                    -- shift and desuspension
H : AbGroup → ΩSpectrum                          -- levels EM A n, σ = EM≃ΩEM+1
Σ²Hℤ = Σ[ 2 ] (H ℤAbGroup)                       -- level n is EM ℤ (n + 2), definitionally
record SpEquiv E F : e : space E n ≃∙ space F n ;  square : Ω(e_{n+1}) ∘ σ^E_n ≡ σ^F_n ∘ e_n
classes E X = ∥ (X → typ (space E 0)) ∥₂
classesAb E X : AbGroup ;  classes≅ : Iso (classes E X) (fst (classesAb E X))
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `ΩSpectrum`, `toSpectrum` | (b) | "Stab(𝓔_ω)": a spectrum object is a sequence of pointed objects with Eₙ ≃ ΩEₙ₊₁ |
| `Σ[_]`, `Σ⁻¹`, `H`, `Σ²Hℤ` | (b) | "Σ²Hℤ", "Σ⁻¹" |
| `SpEquiv` | (b) | "≃" between spectra |
| `classesAb`, `classes≅` | (a), generic | "these are abelian groups": π₀ of maps into E₀ ≃ Ω²E₂ is abelian (Eckmann–Hilton, pointwise) |

## Non-vacuity

`H ℤAbGroup` and `Σ²Hℤ` are instances. Card 163 builds Ê_U(1) and proves ΠÊ ≃ Σ²Hℤ as a
`SpEquiv`. The zero spectrum is card 161's `0Sp`.

## Differences from the paper

1. **Ω-spectra** are given by their levels n ≥ 0. `toSpectrum` supplies the negative levels as
   iterated loop spaces. This is the internal form of Stab for the connective spectra P1 uses.
2. **"Fiber and cofiber sequences coincide"** is not proved: it needs spectrification (survey §5.A,
   step S5, optional). The cofibre is not defined here.
3. **Equivalences of spectra** are levelwise pointed equivalences with pointwise commuting
   squares. The 2-cells of the squares are not required to be coherent with the base points.

**Sign-off:** ☒ approved — 2026-12-01
