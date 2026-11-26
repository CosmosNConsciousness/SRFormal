# Card 141 — The master action of lattice gauge theory and the L∞ relations on C_N

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.
**Paper finding recorded (awaiting the author):** see below.

**Paper reference:** P2 §sec:sdr-lift: "An $L_\infty$-structure on $A$ with brackets $\{\ell_{k}\}$ is
exactly a degree $+1$ coderivation $D$ of $\hat S(A[1])$ with $D^{2}=0$"; "for $\mathfrak{g}$-valued
fields it is the cyclic $L_\infty$-structure of the BV master action of lattice gauge theory on the
causal base". P2 Thm "The brackets" (iii): "the Jacobiator of $\ell_{2}$ does not vanish at cochain
level: on arguments $\alpha\otimes X$, $f\otimes Y$, $g\otimes Z$ with $\alpha$ a $1$-cochain and $f,g$
$0$-cochains, its value on an edge is $\tfrac14\,\alpha\,(d_\square f)(d_\square g)\otimes[[Y,Z],X]$ …
the interaction data of \S\ref{sec:HPL} are drawn from an $L_\infty$-structure extending $\ell_1$".
Stage 20 survey, M5.

**Lean files:** `SRFormal/BV/MasterLinear.lean`, `SRFormal/BV/LatticeLinfty.lean`,
`SRFormal/HDA/HomotopyJacobi.lean`

## Lean statements

```lean
-- general: S = Σ A‡_a V_a − Σ c‡_b W_b with V odd, W even field functions; 𝒱 = Σ V ∂_A + Σ W ∂_c
theorem ham_Slin_field (hF : FF C F) : (S, F) = 𝒱 F
theorem selfBr_Slin : (S, S) = (-2) • (Σ_a A‡_a · 𝒱(V_a) + Σ_b c‡_b · 𝒱(W_b))
-- the lattice master action S_lat = ⟨A‡, V A⟩ − ⟨c‡, V c⟩ with card 140's V
theorem ham_Slat_field (hF) : (S_lat, F) = Vlat F          -- the BV differential on fields
theorem lattice_master (hN0) : ϰ · (S_lat, S_lat) = 0
theorem lattice_QS_sq (hN0) (F) : ϰ · Q_S(Q_S F) = 0         -- all functions, antifields included
theorem coeff_eq_zero_of_ϰ_mul (hj : j + 1 < N) : ϰ y = 0 → cO N j m y = 0
theorem lattice_master_coeff, lattice_QS_sq_coeff         -- every ϰʲ-coefficient, j < N − 1, vanishes
-- the arity-3 relation on P2's own inputs
l3 b A₁ A₂ c := b • ([A₁,[A₂, d c]] + [A₂,[A₁, d c]])     -- Bernoulli: b = 1/12 = B₂/2!
theorem homotopy_jacobi : jacobiator u v w = l3 (1/12) u (d w) v − l3 (1/12) u (d v) w
theorem homotopy_jacobi_iff (hne : jacobiator ≠ 0) : (… with coefficient b …) ↔ b = 1/12
```

**Reading.** P2 defines an L∞-structure as `D² = 0`. Dually, on functions, this is the odd vector
field `Q_S = (S_lat, −)` squaring to zero. The brackets `ϰ^{k−1}ℓ_k` are its Taylor coefficients:
- the connection–ghost vertices of card 136;
- the ghost bracket from `V c = ϰc²`;
- the antifield components, which come from the cyclic pairing.

The relation of arity n is the ϰ^{n−1}-coefficient. `lattice_QS_sq_coeff` therefore gives every
relation of arity ≤ N − 1, for every N. `homotopy_jacobi` is the arity-3 relation on the inputs of
Thm "The brackets" (iii): the Jacobiator P2 computes is exactly the ℓ₁ℓ₃ homotopy term.
- On C_N, `ℓ₁` vanishes on 1-cochains (no 2-cells).
- `ℓ₃(α, f, g) = 0`, because the generator is linear in the ghost.
- `ℓ₃(u, v, ℓ₁w) = −ℓ₃(u, ℓ₁w, v)` by graded antisymmetry.

## Non-vacuity

- **The master equation is not automatic.** By `selfBr_Slin`, `(S, S)` is `−2⟨A‡, V²A⟩ − 2⟨c‡, V²c⟩`.
  It vanishes because the lattice gauge algebra closes (card 140), which fails for even ghosts
  (`even_ghost_defect_ne_zero`).
- **Only the Bernoulli coefficient cancels P2's Jacobiator** (`homotopy_jacobi_iff`). P2 proved the
  Jacobiator non-zero (card 74), so the relation is non-trivial and pins `b = 1/12`.
- **`coeff_eq_zero_of_ϰ_mul` is not a tautology.** It shifts coefficients
  (`cK (j+1) (ϰ a) = cK j a`), so `ϰy = 0` kills exactly the coefficients below the top order.

## Paper finding (awaiting the author)

**P2 §sec:sdr-lift, line 978:** "for $\mathfrak{g}$-valued fields it is the cyclic $L_\infty$-structure
of the BV master action of lattice gauge theory on the causal base, whose restriction to the field
sector $\Omega^0_{\mathrm{red}}\otimes\mathfrak{g}\oplus\Omega^1\otimes\mathfrak{g}$ is the restriction of
the brackets of Theorem~\ref{thm:brackets} along the inclusion of the worldline $C_N$ into the HDA".

For non-abelian 𝔤, the reduced ghosts Ω⁰_red ⊗ 𝔤 (the orthogonal complement of the constants,
Σ_v f(v) = 0) are not closed under the ghost bracket.
- On C_N with N ≥ 3, f = (X, −X, 0, …) and g = (Y, 0, −Y, …) are reduced.
- But [f, g] = ([X,Y], 0, …) has sum [X,Y] ≠ 0, so it is not reduced.

So the master action does not restrict to Ω⁰_red ⊗ 𝔤 as written. Per the Stage 21 decision, this
card uses **based ghosts** c(v₀) = 0, P2's own convention for the forward propagator. Based ghosts
are closed under the pointwise bracket. At U(1) the sentence is unaffected. The author may wish to
replace Ω⁰_red by the based ghosts, or by all of Ω⁰, in this sentence for non-abelian 𝔤.

## Differences from the paper

1. **gl_n, based ghosts, any finite graph, order by order in ϰ** (as card 140).
2. **The L∞ relations in P2's own form (`D² = 0`, dually `Q² = 0`).** The explicit unshuffle form at
   every arity is not written out; the arity-3 relation is written out on P2's inputs.
3. **`homotopy_jacobi` is stated for any Lie algebra over a field of characteristic 0,** on any
   precubical set, with card 74's ℓ₂.

**Sign-off:** ☒ approved — 2026-11-26
