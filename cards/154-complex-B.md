# Card 154 — P2 Def "The IR Complex B"

**Status:** stated (definition); its differential is shown to vanish. No `sorry`. Axioms:
`propext, Classical.choice, Quot.sound`. Class (b) specification: a faithful definition is recorded
as specified (Stage 26 review, decision 1).

**Paper reference:** P2 Def def:complex-B: "The underlying cochain complex is the \emph{tangent
complex} of the flat sector, the space of gauge-fixed (harmonic) representatives selected by the
Synthesis lift …, which at the DEC level is $\mathcal H^{1}\otimes\mathfrak g$ together with its
antifield double … The differential $\partial_{\mathrm{free}}$ is the restriction of
$Q_{\mathrm{free}}$ to the flat/harmonic sector …, and it vanishes there by
Proposition~\ref{prop:bv-cohomology}." Step 0 (pending definition → Step 1).

**Lean file:** `SRFormal/SDR/ComplexB.lean`

## Lean statements

```lean
abbrev complexB (R : TwoTermRetract C F) := R.H × R.H            -- ℋ¹ ⊕ its antifield double
noncomputable def dB R := R.projBV ∘ₗ R.QBV ∘ₗ R.inclBV          -- ∂_free: Q restricted
theorem QBV_inclBV : R.QBV ∘ₗ R.inclBV = 0
theorem dB_eq_zero : dB R = 0                                      -- "it vanishes there"
theorem complexB_is_target : R.sdrBV.i = R.inclBV ∧ R.sdrBV.p = R.projBV
```

## Differences from the paper

1. **Abelian 𝔤, the DEC level** (Stage 4's two-term retracts: the Hodge and forward SDRs on C_N and
   on finite graphs).

**Sign-off:** ☒ approved — 2026-12-01
