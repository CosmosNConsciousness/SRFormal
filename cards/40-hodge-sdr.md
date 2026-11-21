# Card 40 — The antifield-doubled DEC-level SDR, and the un-doubled SDR

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Defs "The Inclusion i" (def:incl-i), "The Projection p" (def:proj-p),
"The Chain Homotopy K" (def:homotopy-K), eq. (extended-sdr-data), Thm "Antifield-Doubled
DEC-Level SDR" (thm:extended-sdr), and the sentence after it (the un-doubled SDR as the case
A‡ = c‡ = 0). Stage 4 brief, item e.

**Lean files:** `SRFormal/SDR/TwoTerm.lean`, `SRFormal/SDR/Graph.lean`

## Paper statement (plain language)

With i^BV(a, a‡) = (0, a, a‡, 0), p^BV(c, A, A‡, c‡) = (pr_ℋ¹A, pr_ℋ¹A‡) and
K^BV(c, A, A‡, c‡) = (G₀d*A, 0, dG₀c‡, 0), the data (A^BV, B^BV, i^BV, p^BV, K^BV) satisfy
(SDR1)–(SDR3). Restricting to A‡ = c‡ = 0 gives the un-doubled SDR (A, B, i, p, K) with
i a = (0, a), p = pr_ℋ¹ and K = G₀d*.

## Lean statements

```lean
-- abstract (for every TwoTermRetract R)
noncomputable def sdrBV : SDR (R := ℝ) R.QBV (0 : R.H × R.H →ₗ[ℝ] R.H × R.H)   -- i^BV, p^BV, K^BV
noncomputable def sdr : SDR (R := ℝ) R.Q (0 : R.H →ₗ[ℝ] R.H)                    -- i, p, K on C ⊕ F
theorem sdrBV_isGraded : R.sdrBV.IsGraded gradingBV R.gradingBBV
theorem sdr_isGraded : R.sdr.IsGraded gradingA R.gradingB
-- the un-doubled SDR is the sub-complex A‡ = c‡ = 0
theorem restrict_Q (x) : restrictBV (R.Q x) = R.QBV (restrictBV x)
theorem restrict_homot (x) : restrictBV (R.homot x) = R.homotBV (restrictBV x)
theorem projBV_restrict (x) : R.projBV (restrictBV x) = (R.proj x, 0)
theorem inclBV_zero (h) : R.inclBV (h, 0) = restrictBV (R.incl h)

-- the Hodge instance: G.hodgeRetract.sdrBV and G.hodgeRetract.sdr, with
theorem hodge_homotBV (x) : G.hodgeRetract.homotBV x = (⟨G₀ (d* A), _⟩, 0, d (G₀ c‡), 0)
theorem KHodge_adjoint_apply (c) : G.KHodge.adjoint c = G.d (G.G0 c)
```

## Differences from the paper

1. **Proved for the abstract data.** The SDR conditions are checked once for every
   `TwoTermRetract`, using dK = id − pr, Kd = id, K = 0 on H and pr d = 0, together with their
   transposes. For the Hodge instance these four identities are exactly the paper's computations
   (1st)–(4th) via Lemmas "Finite Green's Operators" and "Commutation". The antifield component of
   K^BV is the transpose K† of K, and `KHodge_adjoint_apply` proves K† = dG₀, as in
   eq. (extended-sdr-data).
2. **The degree side conditions are proved.** Both SDRs are graded in the sense of card 32.
3. **The un-doubled SDR is a separate SDR, plus a restriction statement.** `sdr` is an SDR in its
   own right. `restrictBV` shows that it is the sub-complex A‡ = c‡ = 0 of the doubled one.

**Sign-off:** ☐ approved ☐ changes requested
