# Card 135 — P1 Lem "Failure modes of the compactness condition", part (iii): the vector factor

**Status:** proved, for part (iii). Parts (i) and (ii) stay out of reach (PaperMap, out-of-reach
table). Checked with `--cubical --safe --guardedness --cohesion`. No postulates. Class (a)
content.

**Paper reference:** P1 Lem compactness-failure (iii): "(Vector factor.) If G ≅ K × ℝᵐ with K
compact and m > 0, the factor ℝᵐ is contractible. It contributes nothing to E = π_k(G), so the
delooping algorithm … finds no obstruction along it, while the corresponding directions of
ℋ¹⊗𝔤 admit no large gauge quotient … so the flat output along those directions is an unbounded
continuum and the charge vanishes." And: "Only (iii) removes the trigger itself: along the
vector directions the level returns no discrete class in hofib(Γη_X) and no charge". Stage 19,
item 2.

**Agda file:** `agda/SRFormal/Cohesion/VectorFactor.agda`

## Agda statements

```agda
Rᵐ m = Fin m → R
ʃRᵐ-contr : isContr (Null S (Rᵐ m))                         -- ʃℝᵐ ≃ 1
vec-const : isNull S N → (h : Rᵐ m → N) (v : Rᵐ m) → h v ≡ h 0ᵐ
proj-cell : (X → N) → (X × Rᵐ m → N)                        -- the cell along the vector directions
proj-cell-invertible : isNull S N → isEquiv proj-cell        -- invertible at every discrete family
no-class : isNull S N → (g : X × Rᵐ m → N) → isContr (fiber proj-cell g)   -- no discrete class
no-charge : (X : Type) → isContr ∥ (X → Null S (Rᵐ m)) ∥₂     -- no charge
```

## Non-vacuity

- **ʃRᵐ ≃ 1 is proved, not assumed:** every vector is joined to 0 by the R-path t ↦ t·v, and an
  R-null type sees R-paths as constant.
- **Contrast:** the same cell along BR → BU(1) is not invertible (card 124), because
  ʃBU(1) ≃ K(ℤ,2) is not contractible. Contractibility of the shape is the hypothesis that makes
  the cell invertible here.
- **Without the R-null hypothesis** on the target, maps out of Rᵐ need not be constant, and the
  cell is not invertible.

## Differences from the paper

1. **ℝᵐ is Rᵐ = (Fin m → R),** and "contractible" is ʃRᵐ ≃ 1.
2. **"No class"** is invertibility of the cell along X × Rᵐ → X at every discrete family. Every
   fibre, hence every π₀ of a fibre, is trivial.
3. **"No charge"** is π₀(X → ʃRᵐ) = 0. The degenerate sequence
   0 → 0 → ℋ¹⊗ℝᵐ ≃ ℝᵐ → 0 and "unbounded continuum" are not stated.
4. **Parts (i) and (ii)** need spectral theory on non-compact bases and invariant forms on
   non-compact semisimple Lie algebras. They stay out of reach.
5. **Axioms used:** the ring R only.

**Sign-off:** ☒ approved — 2026-11-26
