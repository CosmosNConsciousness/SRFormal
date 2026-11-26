# Card 144 — P1 Cor "Emergence of the BRST Operator": d̂ = d + s on a local patch

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P1 §5.4, Cor cor:BRST: "Under the canonical identification
$\mathcal{A}\equiv L_{g_{ij}}$, the Lie algebroid differential $\hat{d}$ of $\mathcal{A}$ decomposes in
the consistent splitting as: $\hat{d} \;=\; d + s$, where $d$ is the de~Rham differential on $X$ and $s$
is the Chevalley--Eilenberg differential acting along the isotropy directions~\cite[eq.~(31)]{JWZ2026}.
The operator $s$ is the BRST operator." P1 §5.2: "they act on the connection data $\{b_i\}$ of
$\mathcal{O}$; the BRST transformations of \S\ref{sec:canonical-identification} are the infinitesimal
form of that action." Stage 24 survey (8a); Stage 24 review, decision 2.

**Lean files:** `SRFormal/Atiyah/Local.lean`, `SRFormal/Atiyah/BRST.lean`

## Statement (plain language)

**The algebroid.** On a patch U with coordinates x^μ, the bundle is trivial and the Atiyah algebroid
is TU ⊕ (U × 𝔲(1)): a section is a pair (v, f), the anchor is v, and the bracket is
[(v, f), (w, g)] = ([v, w], v g − w f). The file proves that this is a Lie algebroid. Two facts
follow from its bracket:
- the isotropy, the sections (0, f), is abelian;
- the Lie derivative of a connection's splitting σ_b(w) = (w, b(w)) along (0, f) is vertical, and it
  moves b to b − df.

That second fact is the action on the connection data that P1 §5.2 names.

**The CE complex.** Take finitely many isotropy sections with polynomial coefficients (the gauge
modes φ_k) and connections with polynomial coefficients b_μ = Σ_j b_{μj} ψ_j. The CE complex of the
algebroid "base directions × (connections ⋊ isotropy)" lives in Stage 21's super algebra (card 137):
- even coordinates x^μ and b_{μj};
- odd coordinates dx^μ, dual to the base directions;
- odd ghosts c_k, dual to the isotropy directions.

Its differential d̂ is the anchor on functions and minus the structure functions on the odd
generators. Those vanish here: the base frame is a coordinate frame and the isotropy is abelian.

**The result.** d̂ splits along the two kinds of direction as d + s:
- d = Σ dx^μ ∂_μ is de Rham;
- s = Σ c_k ρ_k is the CE differential along the isotropy.

Also d̂² = 0, d² = 0, s² = 0 and ds + sd = 0.

## Lean statements

```lean
-- Atiyah/Local.lean: R any commutative ℚ-algebra, vector fields = Derivation ℚ R R
Sec R := Derivation ℚ R R × R           br a b := (⁅a.1, b.1⁆, a.1 b.2 − b.1 a.2)      anchor a := a.1
theorem anchor_br : anchor (br a b) = ⁅anchor a, anchor b⁆
theorem br_skew, br_jacobi, br_leibniz : br a (r • b) = r • br a b + (anchor a r) • b
theorem br_iso (f g) : br (iso f) (iso g) = 0                       -- the isotropy is abelian
theorem lieDeriv_iso (f b w) : lieDeriv (iso f) (split b) w = (0, −(w f))
theorem lieDeriv_iso_gauge : lieDeriv (iso f) (split b) w = split (b − dF f) w − split b w
theorem lieDeriv_iso_coord : (lieDeriv (iso f) (split b) (pderiv μ)).2 = −pderiv μ f

-- Atiyah/BRST.lean
structure Modes n K J := (φ : K → ℚ[x]) (ψ : J → ℚ[x]) (A) (hA : ∂_μ φ_k = Σ_j A μ k j • ψ_j)
ρD M k := mkDerivation (x^ν ↦ 0, b_{μj} ↦ −A μ k j)              -- the motion under (0, φ_k)
dhat M := vf θ (Sum.elim ∂ ρ) 0       dR := vf dx ∂ 0       sB M := vf c ρ 0
theorem dhat_eq : dhat M = dR + sB M                                 -- **d̂ = d + s**
theorem dhat_sq : dhat M ∘ₗ dhat M = 0
theorem dR_sq : dR ∘ₗ dR = 0          theorem sB_sq : sB M ∘ₗ sB M = 0
theorem dR_sB_anticomm : dR ∘ₗ sB M + sB M ∘ₗ dR = 0
theorem vf_sq_zero : (Σ θ_{e k} ∂_{u k})² = 0  when the u k commute    -- generic
noncomputable def derivModes (φ : K → ℚ[x]) : Modes n K (K × Fin n)  -- every finite family of gauge modes
```

## Non-vacuity

- **s is not zero.** `s_b_ne_zero` (card 146): s b ≠ 0 as soon as one gauge mode is not constant. The
  instance `M₂` (two dimensions, gauge mode x⁰x¹) has s b ≠ 0 (`M₂_s_b_ne_zero`).
- **The splitting is not a definition.** d̂ is defined from the algebroid data, one anchor component
  per odd generator. `dhat_eq` shows that it is the sum of the de Rham part and the isotropy part.
  `dhat_sq` uses that the anchor components commute (`deriv_comm_of_const`). For the isotropy part
  that is the abelian bracket `br_iso`.
- **The isotropy bracket is computed, not assumed.** `br_iso` follows from the Atiyah bracket formula,
  and the motion ρ_k from the Lie derivative of the splitting (`lieDeriv_iso`). The sign of ρ_k is the
  one that formula gives.

## Differences from the paper

1. **A local patch.** The bundle is trivial (one patch U_i), and the coefficients are polynomials:
   finitely many gauge modes, and connections in finitely many field modes. Every finite family of
   polynomial gauge modes gives a model (`derivModes`).
2. **The algebroid whose CE differential is d̂.** P1's 𝒜 acts on the connection data (P1 §5.2). The
   CE complex here is that of the base directions × (connections ⋊ isotropy sections). In it the ghost
   is a field c(x) and the connection varies. In the CE complex of the Atiyah algebroid of one fixed
   bundle with one fixed connection, in a constant isotropy frame, s vanishes on everything in the
   abelian case. There P1's laws hold only as 0 = 0. The card takes P1 §5.2's reading: the BRST
   transformations are the infinitesimal action on the connection data. This is a reading, not a
   finding: no sentence of P1 is false.
3. **The base directions act only on x.** The diffeomorphism part of Γ(𝒜) (with its ghosts) is not
   included. d is de Rham on the explicit x-dependence, as in P1's "d is the de Rham differential on X".
4. **"Under the canonical identification 𝒜 ≡ L_{g_ij}"** (Thm 5.1) is not used. On one patch there is
   no gluing, and the corollaries are stated for the local algebroid.

**Sign-off:** ☒ approved — 2026-11-26
