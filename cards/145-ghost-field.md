# Card 145 — P1 Cor "Emergence of the Ghost Field": ϖ is the Maurer–Cartan form of the isotropy

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P1 §5.4, Cor cor:ghost: "The Maurer--Cartan form on the isotropy bundle
$\mathfrak{l}$ of~$\mathcal{A}$, $\varpi := e^{a}\otimes e_{a} \in \Omega^{1}(\mathcal{A};\,\mathfrak{l})$,
is the \emph{ghost field} of the BRST formalism \cite[eq.~(29)]{JWZ2026}. It arises as the connection
form's isotropy component in the consistent splitting~\eqref{eq:BRST-decomp}: the extended connection
$\omega = b_{i} - \varpi$ is the algebroid-theoretic realization of the gauge field combined with the
ghost. Neither~$\varpi$ nor the ghost-number grading is introduced by hand; both emerge from the
structure of~$L_{g_{ij}}$." Stage 24 survey (8a).

**Lean file:** `SRFormal/Atiyah/BRST.lean` (the model of card 144)

## Statement (plain language)

The ghosts c_k are the odd generators dual to the isotropy directions of the CE complex. The ghost
field is ϖ = Σ_k c_k φ_k(x), the element e^a ⊗ e_a pairing the dual basis with the basis.
- **Maurer–Cartan form.** Contracting ϖ with an isotropy section f = Σ f_k φ_k returns f.
- **Isotropy component of the connection form.** In the consistent splitting, ω̂ = b − ϖ has isotropy
  component −f (that is, −ϖ) and base component b_μ.
- **Maurer–Cartan equation.** s ϖ = −½[ϖ, ϖ] = 0, since the isotropy bracket vanishes (card 146,
  `s_ϖ`).
- **The ghost number** is the degree in the isotropy generators, N = Σ c_k ∂/∂c_k:
  - s raises it by one: [N, s] = s;
  - d keeps it: [N, d] = 0;
  - ϖ has ghost number 1, and b has ghost number 0.

## Lean statements

```lean
ϖ M := Σ_k c_k · φ_k(x)                    bF M := Σ_μ dx^μ · b_μ(x)      ωh M := bF M − ϖ M
ιf f := Σ_k f k • ∂/∂c_k                   -- contraction with the isotropy section Σ f_k φ_k
theorem ϖ_MC (f) : ιf f (ϖ M) = scal (emb (Σ_k f k • φ_k))          -- **ϖ = e^a ⊗ e_a**
theorem ωh_iso (f) : ιf f (ωh M) = −scal (emb (Σ_k f k • φ_k))      -- isotropy component of ω̂
theorem ωh_base (μ) : ∂/∂dx^μ (ωh M) = scal (b_μ)                    -- base component of ω̂
Ngh := Σ_k c_k ∂/∂c_k
theorem Ngh_sB : Ngh ∘ₗ sB M − sB M ∘ₗ Ngh = sB M                     -- s has ghost number +1
theorem Ngh_dR : Ngh ∘ₗ dR − dR ∘ₗ Ngh = 0
theorem Ngh_ϖ : Ngh (ϖ M) = ϖ M          theorem Ngh_bF : Ngh (bF M) = 0
theorem comm_isSDer : IsEvenDer N → IsOddDer F → IsSDer (−1) (N ∘ F − F ∘ N)   -- generic
```

## Non-vacuity

- **ϖ is not zero, and it is not constant along the base.** By `NF_coeff` (card 146), dϖ has the
  dx^μ c_k-coefficient ∂_μ φ_k. So ϖ is a field c(x) and not a constant ghost, as soon as one gauge
  mode is not constant (`M₂`).
- **The grading is forced, not chosen.** `Ngh_sB` is an equality of superderivations, checked on all
  generators (`SDer_ext`). It holds because the coefficients of s are the ghosts, i.e. the isotropy
  generators of the CE complex.
- **The sign in ω̂ = b − ϖ is P1's.** With b + ϖ, the isotropy component would be +f, and the Russian
  formula fails (`russian_wrong_sign`, card 146).

## Differences from the paper

1. **Local, polynomial, abelian** (card 144). The isotropy bundle 𝔩 is U × 𝔲(1) with finitely many
   polynomial sections. Ω¹(𝒜; 𝔩) is represented by the odd elements of the CE algebra.
2. **"From the structure of L_{g_ij}".** The ghosts come from the CE complex of card 144's local
   algebroid, not from the Čech presentation (Thm 5.1, card 147).

**Sign-off:** ☒ approved — 2026-11-26
