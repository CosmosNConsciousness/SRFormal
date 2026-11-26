# Card 42 — Q_BV is Hamiltonian

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.6 (sec:antibracket), the odd pairing, and Prop "Q_BV is
Hamiltonian" (prop:hamiltonian). Stage 4 brief, item g.

**Lean file:** `SRFormal/SDR/TwoTerm.lean`

## Paper statement (plain language)

The odd pairing is ⟨⟨A, A‡⟩⟩ = ⟨A, A‡⟩, ⟨⟨c, c‡⟩⟩ = −⟨c, c‡⟩. For S_BV = ⟨A‡, dc⟩, the
Hamiltonian vector field s has sc = 0, sA = dc, sA‡ = 0, sc‡ = d*A‡, which is Q_BV. Hence
{S_BV, S_BV} = 0, the classical master equation. In the proof: sA = ∂S/∂A‡, sA‡ = −∂S/∂A,
sc = −∂S/∂c‡, sc‡ = ∂S/∂c.

## Lean statements

```lean
def SBV (x : C × F × F × C) : ℝ := ⟪x.2.2.1, R.d x.1⟫_ℝ                   -- S_BV = ⟨A‡, dc⟩
gradC, gradA, gradA', gradC' : partial gradients (Mathlib `gradient` in each slot)
noncomputable def hamiltonian (S) (x) := (-gradC' S x, gradA' S x, -gradA S x, gradC S x)
noncomputable def antibracket (S T) (x) :=
  ⟪∂S/∂A, ∂T/∂A‡⟫ - ⟪∂S/∂A‡, ∂T/∂A⟫ - ⟪∂S/∂c, ∂T/∂c‡⟫ + ⟪∂S/∂c‡, ∂T/∂c⟫

theorem gradC_SBV (x) : gradC R.SBV x = R.d.adjoint x.2.2.1      -- ∂S/∂c = d*A‡
theorem gradA_SBV (x) : gradA R.SBV x = 0
theorem gradA'_SBV (x) : gradA' R.SBV x = R.d x.1                 -- ∂S/∂A‡ = dc
theorem gradC'_SBV (x) : gradC' R.SBV x = 0
theorem hamiltonian_SBV : hamiltonian R.SBV = R.QBV
theorem master_equation (x) : antibracket R.SBV R.SBV x = 0
```

## Differences from the paper

1. **Stated with partial gradients, without a super-vector-space formalism.** The fields are
   ordinary real vector spaces, and their parities are not modelled. The Hamiltonian vector field is
   *defined* by the four gradient formulas of the paper's proof, with the sign on the ghost pair
   put in by hand. This is the clean finite-dimensional statement the brief asked for. A graded
   odd-symplectic structure, and the definition s(X) = {S_BV, X} on coordinate functions, are not
   formalized.
2. **The master equation holds term by term.** Every term of {S_BV, S_BV} contains ∂S/∂A = 0 or
   ∂S/∂c‡ = 0. So it vanishes whatever signs are chosen for the terms. The paper's sentence that the
   master equation is *equivalent* to Q_BV² = 0 ("standard BV formalism") is not formalized.
   Nilpotency is proved directly (card 37).
3. **Abstract.** S_BV and the result are stated for every `TwoTermRetract`, hence for both the
   Hodge and the based-ghost complexes.

## Audit note (Stage 17)

`master_equation` is **vacuous in this model**. The antibracket is
⟨∂S/∂A, ∂T/∂A‡⟩ − ⟨∂S/∂A‡, ∂T/∂A⟩ − ⟨∂S/∂c, ∂T/∂c‡⟩ + ⟨∂S/∂c‡, ∂T/∂c⟩, on real inner product
spaces. So {S, S} = 0 for *every* S, by symmetry of the inner product. The fields, ghosts
included, are modelled as even (real) vectors, and the odd signs that make {S, S} non-trivial are
absent.
- `master_equation`: class (c).
- `hamiltonian_SBV` (Q_BV is the Hamiltonian vector field of S_BV): class (a), unchanged.

**P2's "{S,S} = 0 ⇔ Q_BV² = 0"** needs a graded-commutative model: Grassmann-odd ghosts, and odd
derivations on a polynomial superalgebra. Mathlib does not have one. That is out of reach here
(estimate 3–4 weeks to build).

## Stage 21 note

Superseded for the master equation by **card 139**. With Grassmann-odd ghosts and antifields
(cards 137, 138), P2's four formulas hold exactly, and `(S, S) = 0 ↔ Q_BV² = 0` is proved as content
(`master_iff_Qsq`). `master_equation` here stays (c), as a record of the even model;
`hamiltonian_SBV` stays (a).

**Sign-off:** ☒ approved — 2026-11-21
