# Card 146 — P1 Cor "The Russian Formula": (d + s)(b − ϖ) = db, with s b = dϖ and s ϖ = 0 derived

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.
The BRST laws are **computed from the CE differential** d̂ of card 144. They are not inputs.

**Paper reference:** P1 §5.4, Cor cor:russian: "Let $\hat{b} = b_{i} - \varpi$ … be the connection
form. The curvature of~$\hat{b}$ is \cite[eq.~(39)]{JWZ2026} $\Omega := \hat{d}\,\hat{b} +
\tfrac{1}{2}[\hat{b},\hat{b}]_{\mathfrak{l}}$. The curvature $\Omega$ is \emph{horizontal}~\cite[Prop.~A.1]{JWZ2026}.
In the abelian case $G = U(1)$, the Lie bracket on $\mathfrak{l}$ vanishes and horizontality gives:
$(d + s)(b_{i} - \varpi) \;=\; F_{i}, \qquad F_{i} \;:=\; db_{i}.$" Its proof: "using $\hat{d}=d+s$ from
Corollary~\ref{cor:BRST} and the BRST transformation laws $sb_{i} = d\varpi$, $s\varpi = 0$
\cite[eq.~(37)--(38)]{JWZ2026} in the abelian case". Stage 24 review, decision 2: "The BRST laws s b =
dϖ and s ϖ = 0 must be derived from the Chevalley–Eilenberg differential of the (local) Atiyah
algebroid, with Stage 21's odd variables for the ghosts."

**Lean file:** `SRFormal/Atiyah/BRST.lean` (the model of card 144)

## Statement (plain language)

**The BRST laws.** In card 144's CE complex:
- s b = dϖ. Both sides equal Σ dx^μ c_k ∂_μ φ_k (`NF`). On s b this comes from the motion
  δ_f b = −df of the connection under the isotropy (`lieDeriv_iso`), through the anchor of d̂.
- s ϖ = 0. The isotropy does not move the base functions, and its bracket vanishes.

**The Russian formula.**
- (d + s)(b − ϖ) = db.
- The curvature Ω = d̂ ω̂ + ½[ω̂, ω̂]_𝔩, whose bracket term is zero, equals db.
- Ω is horizontal: it has no ghost component.
- In components, F_{μν} = ∂_μ b_ν − ∂_ν b_μ.

## Lean statements

```lean
theorem s_b : sB M (bF M) = dR (ϖ M)                       -- **s b = dϖ**, from d̂
theorem s_ϖ : sB M (ϖ M) = 0                                -- **s ϖ = 0**, from d̂
theorem sB_bF : sB M (bF M) = NF M      theorem dR_ϖ : dR (ϖ M) = NF M
theorem ρD_bμ : ρD M k (b_μ) = −emb (∂_μ φ_k)               -- the gauge motion on the connection
theorem russian : (dR + sB M) (bF M − ϖ M) = dR (bF M)      -- **P1 Cor Russian**
theorem russian_dhat : dhat M (ωh M) = dR (bF M)
Ω M := dhat M (ωh M)
theorem Ω_horizontal (k) : ∂/∂c_k (Ω M) = 0                 -- **horizontality**
theorem db_coeff (μ ν) : ∂/∂dx^ν ∂/∂dx^μ (dR (bF M)) = scal (∂_μ b_ν − ∂_ν b_μ)
-- non-vacuity
theorem NF_coeff (μ k) : ∂/∂c_k ∂/∂dx^μ (NF M) = scal (emb (∂_μ φ_k))
theorem s_b_ne_zero (h : pderiv μ (φ k) ≠ 0) : sB M (bF M) ≠ 0
theorem russian_wrong_sign (h : pderiv μ (φ k) ≠ 0) : dhat M (bF M + ϖ M) ≠ dR (bF M)
theorem M₂_s_b_ne_zero : sB M₂ (bF M₂) ≠ 0      -- n = 2, gauge mode x⁰x¹
theorem M₂_F_ne_zero : dR (bF M₂) ≠ 0
theorem M₂_wrong_sign : dhat M₂ (bF M₂ + ϖ M₂) ≠ dR (bF M₂)
```

## Non-vacuity

- **s b = dϖ is not 0 = 0** (`s_b_ne_zero`). It is non-zero as soon as one gauge mode is not constant.
  In the CE complex of the Atiyah algebroid of a fixed bundle with a fixed connection, in a constant
  isotropy frame, both sides vanish (card 144, difference 2). The formalization avoids that
  degenerate reading.
- **F is not zero** (`M₂_F_ne_zero`). The curvature of the general polynomial connection of the
  instance has F₀₁ = b_{1,(x⁰)} − b_{0,(x¹)}. So the Russian formula is not 0 = 0 on its right either.
- **The ghost sign is needed** (`russian_wrong_sign`). With ω̂ = b + ϖ, d̂ ω̂ = db + 2 dϖ ≠ db.
- **Horizontality is a statement.** `Ω_horizontal` says that every ghost contraction of Ω vanishes,
  whereas d̂ applied to the ghost-number-one part of ω̂ alone, d̂ϖ = dϖ, has ghost components
  (`NF_coeff`).

## Differences from the paper

1. **Local, polynomial, abelian** (card 144).
2. **The BRST laws are theorems.** P1's proof cites them (JWZ eqs. (37)–(38)). Here they are
   computed from d̂, and the Russian formula follows.
3. **Horizontality is proved after the formula.** P1 derives the formula from horizontality (JWZ
   Prop. A.1). Here Ω = d̂ω̂ is computed to be db, and then shown to have no ghost component. In the
   abelian case the two are equivalent: Ω = db + (ghost terms), and horizontality kills the ghost
   terms.
4. **Sign conventions.** d and s are odd left derivations (total degree), and d̂'s anchor term is
   (d̂F)(ξ) = ρ(ξ)F. The Lie derivative of the splitting σ_b(w) = (w, b(w)) for P1's ω̂ = b − ϖ gives
   δ_f b = −df. P1 §5.2 writes "δb_i = df_i", which is the same motion for the section (0, −f). With
   these conventions P1's s b = dϖ comes out exactly. This is a convention, not a finding.

**Sign-off:** ☒ approved — 2026-11-26
