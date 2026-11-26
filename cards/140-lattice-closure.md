# Card 140 — The lattice gauge algebra closes with odd ghosts (non-abelian 𝔤)

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P2 §sec:sdr-lift: "for $\mathfrak{g}$-valued fields it is the cyclic
$L_\infty$-structure of the BV master action of lattice gauge theory on the causal base". Author
decision (Stage 17): vertices from the BCH/Bernoulli series of lattice gauge transformations; Stage 21
decision: ghosts based at v₀, c(v₀) = 0, P2's convention for the forward propagator ("take the ghosts
based at $v_0$, $c(v_0)=0$"). P2 eq. (delta-def): "$\delta \;:=\; \sum_{k\geq 2}
\varkappa^{\,k-1}\ell_{k}$". Stage 20 survey, M4.

**Lean files:** `SRFormal/HDA/DexpDerivation.lean`, `SRFormal/BV/LatticeClosure.lean`,
`SRFormal/BV/LatticeMaster.lean`

## Lean statements

```lean
-- the derivative of exp at all orders (closes card 136's difference 1)
theorem der_exp (hA : IsNilpotent A) (h1 : D 1 = 0) (hD : ∀ X, D (A * X) = D A * X + A * D X)
    (hm : adOp A ^ m = 0) : D (IsNilpotent.exp A) = dexpB m A (D A)
-- abstract closure, in any ℚ-algebra
theorem closure_exp : D P = genB N P Cs Ct → D Cs = Cs * Cs → D Ct = Ct * Ct → (odd Leibniz for Cs) →
    D (D (exp P)) = 0
theorem closure_P : ... → D (D P) = 0
theorem even_ghost_defect : (even ghosts: D C = 0, even Leibniz) →
    D (D (exp P)) = Cs Cs e^P − 2 Cs e^P Ct + e^P Ct Ct
theorem even_ghost_defect_ne_zero      -- = (Cs − Ct)² ≠ 0 at P = 0 in gl₂(ℚ)
-- the model: graph E, vertices Option G (none = v₀), gl_n, coefficients ℚ[ϰ]/(ϰᴺ)
Vlat : V A_e = β(ad_{ϰA_e}) c_{s(e)} − β(−ad_{ϰA_e}) c_{t(e)},  V c_g = ϰ c_g²
theorem Vlat_odd : IsOddDer Vlat
theorem lattice_closure_A (hN0 : 0 < N) (e) : ϰ · V²(A_e) = 0
theorem lattice_closure_c (g) : V²(c_g) = 0
```

## Non-vacuity

- **With even ghosts the algebra does not close.** `even_ghost_defect` computes `V²(e^{ϰA})` when
  the ghosts commute (so ½[c, c] = 0): it is `(C_s − C_t)²` at A = 0, and
  `even_ghost_defect_ne_zero` evaluates it to `−1 ≠ 0` for `C_s = E₁₂`, `C_t = E₂₁` in `gl₂`. With
  odd ghosts the cross terms cancel by the odd Leibniz rule and `V(C) = C²`.
- **The Bernoulli generator is essential.** The closure uses card 136's identity
  `C_s e^P − e^P C_t = e^P φ̃(ad_P) genB(P, C_s, C_t)` and the new `der_exp`. Any other generator
  changes `V(e^P)` and breaks `closure_exp`.
- **`V²(A) = 0` is not a formal consequence of `V` being odd:** `V²` is an even derivation whose
  vanishing on `A` requires the injectivity of `dexp` (`dexpB_injective`).

## Differences from the paper

1. **𝔤 = gl_n** (a matrix Lie algebra, as in cards 133 and 136; subalgebras are not treated
   separately) on any finite graph with based ghosts, in particular C_N.
2. **Order by order in ϰ.** The connection enters as ϰA with ϰᴺ = 0, P2's interaction weighting
   (`ℓ_k` carries `ϰ^{k−1}`). The result is `ϰ V²(A) = 0`, i.e. V² vanishes modulo ϰ^{N−1} (card 141
   reads off the coefficients); since N is arbitrary, every finite order holds.
3. **`der_exp` is proved for any `D` with the left Leibniz rule for `A`;** this covers odd
   derivations.

**Sign-off:** ☒ approved — 2026-11-26
