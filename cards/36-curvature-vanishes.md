# Card 36 — The curvature sector vanishes on a graph

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.4, Prop "Vanishing of the Curvature Sector on a Graph"
(prop:curvature-vanishes). Stage 4 brief, item b.

**Lean file:** `SRFormal/SDR/Graph.lean`

## Paper statement (plain language)

For any finite directed graph, Ω²(𝒢) = 0, so d : Ω¹ → Ω² is zero and the curvature-based
Koszul–Tate map d*d : Ω¹ → Ω¹ vanishes.

## Lean statement

```lean
abbrev Omega2 : Type := EuclideanSpace ℝ PEmpty            -- cochains on the (empty) set of 2-cells
theorem curvature_vanishes (d₁ : G.Omega1 →ₗ[ℝ] Omega2) : d₁ = 0 ∧ d₁.adjoint ∘ₗ d₁ = 0
```

## Differences from the paper

1. **The statement is as trivial in Lean as in the paper.** A graph is modelled as a
   1-dimensional cell complex with no 2-cells, so Ω² is the zero space. Every map into it is zero,
   and so is d₁†d₁. The Lean says nothing about higher-dimensional bases, where the paper notes
   the term is non-zero.

**Sign-off:** ☐ approved ☐ changes requested
