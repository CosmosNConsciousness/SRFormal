# Card 157 — P1 Prop "The relational obstruction is carried by the data", internally

**Status:** stated. Each clause is proved, by unfolding the definition, as P1's own proof does.
Checked with `--cubical --safe --guardedness`. No postulates. Class (c): the paper's proof is "Since
μ is an equivalence, so is μ … The remaining statements are Definition~\ref{def:mech-obs-gen}". It is
recorded as specified (Stage 26 review, decision 1). Non-vacuity: a non-invertible relational cell.

**Paper reference:** P1 Prop prop:mu-eta: "At a promotion the comparison $\mu_{\omega_1,\omega_2}$
is an equivalence (Definition~\ref{def:minimal-resolving}), and so is every cell formed from the
classifiers alone: the Cartesian square of \S\ref{sec:slice_stab} detects nothing, and neither does
the mate along $\mu$. The relational cell $\etarel$ is therefore carried by the accumulated test
data, and it is non-invertible exactly where those data do not extend over the product. The
intrinsic cell $\etacov$ is independent of this comparison, being determined by $A_\omega$ alone".

**Agda files:** `agda/SRFormal/Cohesion/TowerMechanisms.agda`; `μ` in `TowerContexts.agda` (card
121); `extends-uniquely`, `datum-trivial` in `TowerCells.agda` (card 123)

## Agda statements

```agda
μ ω₁ ω₂ : (A[ ω₁ ] × A[ ω₂ ]) ≃ A[ ω₁ ++ ω₂ ]                         -- card 121
μ-mate-invertible : (X : Fam A[ ω₁ ++ ω₂ ]) → ηInvertible (equivFun (μ ω₁ ω₂)) X
cartesian : π𝕊* (λ _ → Y) ≡ π𝔸* (λ _ → Y)                          -- the two pullback routes
ηrel a₂ X₁ X₂ = cell (s a₂) (Cmp X₁ X₂)
extends-uniquely : invertibleAt q X ≃ ((σ : _) → isContr (fiber (cell q X) σ))   -- card 123
helix-no-extension : (f : (x : S¹) → helix x → ℤ) → ¬ (f base ≡ idfun ℤ)
helix-not-invertible : ¬ isEquiv (ηrel {A₁ = Unit} {A₂ = S¹} base (λ _ → ℤ) helix)
passive-invertible : isEquiv (ηrel {A₁ = A₁} tt X₁ X₂)               -- no new symmetry
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `μ` | (c): products associate | "the comparison μ_{ω₁,ω₂} is an equivalence" |
| `cartesian` | (c): definitional | "the Cartesian square … detects nothing" ("its two compositional pullback routes agree canonically", §2.3.1) |
| `μ-mate-invertible` | (c): `equiv→η-invertible` at μ | "and neither does the mate along μ" |
| `ηrel`, `extends-uniquely` | (b), (c) | "it is non-invertible exactly where those data do not extend over the product" |
| `ηcov` (card 156) | (b) | "The intrinsic cell η_cov … being determined by A_ω alone": its definition takes only q and Y |
| `helix-not-invertible`, `passive-invertible` | (a): non-vacuity | — |

## Non-vacuity

`helix-not-invertible` is P1's situation "read on data on which the new symmetry acts". The data are
the helix over S¹ = ʃU(1), on which the loop acts by the deck transformation n ↦ n + 1. They are
compared with constant ℤ. The comparison id : ℤ → ℤ, with the new symmetry forgotten, does not
extend to a comparison over the product: transporting along the loop would force id(1) = id(0).
So the promotion datum (card 123) at that σ is empty. `passive-invertible` is P1's passive case:
with no new symmetry every comparison extends.

## Differences from the paper

1. **The cells are fibrewise maps of families** (card 155). The mate along μ is invertible at every
   family and every point.
2. **The helix is a model of the data**, in shape form (S¹ for ʃU(1)). It is not one of P1's or
   P5's accumulated spectra. It shows that the relational cell can fail, which is all the
   proposition's last clause needs.

**Sign-off:** ☒ approved — 2026-12-01
