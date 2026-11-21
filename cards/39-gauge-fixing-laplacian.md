# Card 39 — The gauge-fixing operator gives the Hodge Laplacian, and K^BV = G ∘ Q^GF

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Def "The Free BV Complex A" (def:complex-A), the claim
[Q_free, Q^GF] = Δ₀ ⊕ Δ₁, made concrete in P2 Rem "Consistency with the General SDR Data"
(rem:consistency). Stage 4 brief, item d.

**Lean files:** `SRFormal/SDR/TwoTerm.lean`, `SRFormal/SDR/Graph.lean`

## Paper statement (plain language)

With Q^GF(c, A, A‡, c‡) := (d*A, 0, dc‡, 0), the anticommutator
[Q_BV, Q^GF] = Q_BV Q^GF + Q^GF Q_BV is the degreewise Hodge Laplacian
(Δ₀c, Δ₁A, Δ₁A‡, Δ₀c‡). Moreover K^BV = G ∘ Q^GF, with G the degreewise Green's operator
(G₀, G₁, G₁, G₀).

## Lean statements

```lean
noncomputable def QGF : C × F × F × C →ₗ[ℝ] C × F × F × C       -- (c, A, A‡, c‡) ↦ (d†A, 0, dc‡, 0)
theorem QBV_QGF_anticomm (x) :
    QBV (QGF x) + QGF (QBV x) = (d†(d c), d (d† A), d (d† A‡), d†(d c‡))
theorem hodge_QBV_QGF (x) :
    QBV (QGF x) + QGF (QBV x) = (⟨Δ₀ c, _⟩, Δ₁ A, Δ₁ A‡, ⟨Δ₀ c‡, _⟩)
noncomputable def greenBV (x) := (⟨G₀ c, _⟩, G₁ A, G₁ A‡, ⟨G₀ c‡, _⟩)
theorem homotBV_eq_green_QGF (x) : G.hodgeRetract.homotBV x = G.greenBV (G.hodgeRetract.QGF x)
```

## Differences from the paper

1. **G on the reduced ghosts.** The degreewise Green's operator acts on Ω⁰_red by G₀. This is
   well defined because G₀ maps into (ℋ⁰)^⊥ = Ω⁰_red (`G0_mem_Omega0red`).
2. **K^BV = G ∘ Q^GF uses commutation.** On the antifield sector G₁d = dG₀ (card 35), as the
   paper says.

**Sign-off:** ☐ approved ☐ changes requested
