# Card 38 — The cohomology of the BV complex

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.4.1, Prop "Cohomology" (prop:bv-cohomology). Stage 4 brief, item c.

**Lean files:** `SRFormal/SDR/TwoTerm.lean`, `SRFormal/SDR/Graph.lean`

## Paper statement (plain language)

H⁻¹(A^BV) = H²(A^BV) = 0, and H⁰(A^BV) ≅ H¹(A^BV) ≅ ℋ¹.

## Lean statements

```lean
-- the degree components of Q_BV are d (−1 → 0), 0 (0 → 1), d† (1 → 2), 0 (2 → 3)
theorem QBV_degree_components (c a a' c') :
    QBV (c,0,0,0) = (0, d c, 0, 0) ∧ QBV (0,a,0,0) = 0 ∧ QBV (0,0,a',0) = (0,0,0, d† a') ∧ QBV (0,0,0,c') = 0
theorem ker_d : ker R.d = ⊥                                       -- H⁻¹ = ker d = 0
noncomputable def H0Equiv : (F ⧸ range R.d) ≃ₗ[ℝ] R.H              -- H⁰ = F ⧸ im d ≅ H
theorem ker_adjd : ker R.d.adjoint = R.H                           -- H¹ = ker d† = H
theorem H2_subsingleton : Subsingleton (C ⧸ range R.d.adjoint)    -- H² = C ⧸ im d† = 0

-- on a graph
theorem range_dRed : range G.dRed = range G.d
theorem hodge_cohomology :
    ker G.dRed = ⊥ ∧ Nonempty ((G.Omega1 ⧸ range G.d) ≃ₗ[ℝ] G.H1) ∧
      ker G.dRed.adjoint = G.H1 ∧ Subsingleton (G.Omega0red ⧸ range G.dRed.adjoint)
```

## Differences from the paper

1. **Cohomology computed degree by degree.** There is no general cohomology functor here. Each
   H^k is written as (kernel of the outgoing component) ⧸ (image of the incoming component), using
   the degree components of Q_BV (`QBV_degree_components`). This is exactly the paper's proof.
2. **H¹ ≅ ℋ¹ is an equality.** ker(d* : Ω¹ → Ω⁰_red) and ℋ¹ are the same subspace.
3. **Valid for both instances.** The proof uses only the `TwoTermRetract` identities, so it also
   gives the cohomology of the doubled complex with based ghosts (card 41).

**Sign-off:** ☐ approved ☐ changes requested
