# Card 37 — The doubled BV complex and its nilpotency

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.4.1 (sec:doub-com), eq. (bv-complex), eq. (Qbv), Prop "Nilpotency"
(prop:nilpotent), and B^BV with zero differential. Stage 4 brief, item c.

**Lean files:** `SRFormal/SDR/TwoTerm.lean`, `SRFormal/SDR/Graph.lean`

**How the BV statements are organized.** P2's DEC-level data are first stated abstractly, as a
`TwoTermRetract C F`: real inner product spaces C (ghosts) and F (fields), `d : C → F`, a subspace
H ⊆ F (harmonic fields, orthogonal projection pr) and `K : F → C`, with `dK = id − pr`, `Kd = id`,
`K = 0` on H and `pr ∘ d = 0`. Every BV statement is proved once for this data (file
`SDR/TwoTerm.lean`). The Hodge propagator on any finite directed graph (`hodgeRetract`, C = Ω⁰_red,
K = G₀d*) and the forward propagator on C_N (`fwdRetract`, card 41) are the two instances.

## Paper statement (plain language)

A^BV_𝒢 = Ω⁰_red (c, degree −1) ⊕ Ω¹ (A, degree 0) ⊕ Ω¹ (A‡, degree 1) ⊕ Ω⁰_red (c‡, degree 2),
with each space identified with its dual by the inner product. Q_BV(c, A, A‡, c‡) =
(0, dc, 0, d*A‡), and Q_BV² = 0. B^BV := ℋ¹_(0) ⊕ ℋ¹_(1) with zero differential.

## Lean statements

```lean
-- abstract
noncomputable def QBV : C × F × F × C →ₗ[ℝ] C × F × F × C     -- (c, A, A‡, c‡) ↦ (0, dc, 0, d†A‡)
theorem QBV_sq : R.QBV ∘ₗ R.QBV = 0                            -- Prop "Nilpotency"
noncomputable def gradingBV : Grading ℝ (C × F × F × C)        -- degrees −1, 0, 1, 2
noncomputable def gradingBBV : Grading ℝ (R.H × R.H)            -- B^BV in degrees 0, 1, zero differential

-- the Hodge instance on a graph: C = Ω⁰_red, F = Ω¹
noncomputable def hodgeRetract : TwoTermRetract G.Omega0red G.Omega1
theorem dRed_adjoint_apply (A) : (G.dRed.adjoint A : G.Omega0) = G.dstar A
theorem hodge_QBV (x) : G.hodgeRetract.QBV x = (0, G.d x.1, 0, ⟨G.dstar x.2.2.1, _⟩)
```

## Differences from the paper

1. **d* on the reduced ghosts.** The antifield component of Q_BV is the transpose of d restricted
   to Ω⁰_red. `dRed_adjoint_apply` proves that this is d* itself, which lands in Ω⁰_red. So
   `hodge_QBV` is eq. (Qbv) exactly.
2. **Abstract first.** The complex, its grading and its nilpotency are defined for every
   `TwoTermRetract`, then specialized.

**Sign-off:** ☐ approved ☐ changes requested
