# Card 43 — Linearity of the inclusion and the vanishing additivity defect

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.5, Rem "Linearity of the inclusion" (rem:i-linear), with P1 Def "The
additivity defect" (Def_h(x, y) := h(x+y) − h(x) − h(y)). Stage 4 brief, item h.

**Lean file:** `SRFormal/SDR/TwoTerm.lean`

## Paper statement (plain language)

i^BV is the inclusion of ℋ¹ into Ω¹ and p^BV the orthogonal projection pr_ℋ¹. Both are linear.
So the gauge-fixing section h at this level, the harmonic projection, is additive on classes, and
its additivity defect Def_h vanishes identically. The composite of two gauge-fixed states is
gauge-fixed.

## Lean statements

```lean
-- i^BV, p^BV (inclBV, projBV) are linear maps by construction (→ₗ[ℝ])
theorem H0Equiv_mk (a) : R.H0Equiv (mk a) = R.H.orthogonalProjectionOnto a
noncomputable def gaugeFix : (F ⧸ range R.d) →ₗ[ℝ] F        -- h: a class ↦ its harmonic representative
theorem gaugeFix_mk (a) : R.gaugeFix (mk a) = R.H.starProjection a
theorem gaugeFix_section (x) : mk (R.gaugeFix x) = x
theorem additivityDefect_eq_zero (x y) : R.gaugeFix (x + y) - R.gaugeFix x - R.gaugeFix y = 0
theorem starProjection_add (a b) : pr (a + b) = pr a + pr b
theorem harm_add_mem (ha : a ∈ R.H) (hb : b ∈ R.H) : a + b ∈ R.H
```

## Differences from the paper

1. **h is defined on H⁰ = Ω¹ ⧸ im d.** The gauge-fixing section sends a class to its harmonic
   representative (`gaugeFix`). It is linear, it is a section (`gaugeFix_section`), and on a
   representative it is pr_ℋ¹ (`gaugeFix_mk`). Def_h = 0 is then immediate.
2. **Not formalized:** the consequences in the remark about non-abelian structure groups (Singer's
   theorem), and P1's general Def_h on the fracture-square classes (that is Stage 6).

**Sign-off:** ☐ approved ☐ changes requested
