# Card 152 — P2 §4 remarks on the HDA: ∂_□ of a square, and C²(HDA)

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper references:**
- P2 Rem "Physical Interpretation of the Cubes": "The boundary of the square consists of two causal
  paths from its initial to its final vertex, and $\partial_\square(x)$ records their formal
  difference as chains; it is non-zero whenever the four edges are distinct."
- P2 Rem rem:carrier-grading: "Consequently $C^{2}(\HDA)$ is in general non-zero even though the
  curvature $\theta_{\hat{\mathbb{E}}_\omega}$ evaluated on a one-dimensional worldline vanishes
  \cite[\S 4.4]{Shaw2026P1}."

Step 0 audit (pending → Step 1).

**Lean file:** `SRFormal/HDA/Remarks.lean`

## Lean statements

```lean
theorem bdGen_two_ne_zero (P) (x : P.X 2) (h1 h2 h3 : ∂¹₁x differs from the other three edges) :
    P.bdGen 1 x ≠ 0
theorem bdGen_two_ne_zero_of_distinct (P) (x : P.X 2) (h : [the four edges].Nodup) : P.bdGen 1 x ≠ 0
def twoProc N M := 𝒞_N ⊗ 𝒞_M                     -- two concurrent pass graphs (card 90)
theorem C2_nontrivial (N M) (K) [Nontrivial K] : Nontrivial ((twoProc N M).X 2 → K)
theorem C2_worldline_trivial (N) (K) : Subsingleton ((cycle N).X 2 → K)
```

## Non-vacuity

- **The first remark needs only one edge distinct from the other three.** If all four faces agree,
  ∂_□ x is 0, so some distinctness hypothesis is necessary.
- **The second contrasts two HDAs.** C² is non-zero for two concurrent processes and zero on the
  single worldline C_N, which is the remark's contrast.

## Differences from the paper

1. **"In general non-zero"** is shown on the product of two pass graphs. Any HDA with a square
   behaves the same way.

**Sign-off:** ☒ approved — 2026-12-01
