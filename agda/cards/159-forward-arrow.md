# Card 159 — P3 Def "Causal Forward Arrow"

**Status:** stated (definition). Checked with `--cubical --safe --guardedness`. No postulates.
Class (b) specification, recorded as specified (Stage 26 review, decision 1). Step 2 of the build
order (L-T).

**Paper reference:** P3 Def def:forward-arrow: "When the generative tower appends a new slice by
transitioning from $\mathcal{E}_{\omega_n}$ to $\mathcal{E}_{\omega_{n+1}}$, it creates a
\emph{causal forward arrow}: a directed physical transition $A\xrightarrow{\text{causal slice}}B$
where $A=\mathrm{Vac}_{\omega_n}$ and $B=\mathrm{Vac}_{\omega_{n+1}}$ denote the respective vacuum
states, the terminal objects of the two levels. The topological obstruction the tower must
discharge at this transition is a directed $2$-morphism: the functorial Beck--Chevalley base-change
$2$-cell $\eta$, of either mechanism of [P1, Def.~2.1]."

**Agda file:** `agda/SRFormal/Cohesion/TowerInternal.agda`

## Agda statements

```agda
record ForwardArrow : A, A′ : A → Type, node : NodeMap, datum : Fam (target node)
  Vac₀ = λ _ → Unit : Fam A ;  Vac₁ = λ _ → Unit : Fam (Σ A A′)
  p = fst ;  slice = q* p
  arrow : slice Vac₀ ≡ Vac₁                       -- the forward arrow carries Vac_{ω_n} to Vac_{ω_{n+1}}
  Vac₀-terminal, Vac₁-terminal : isContr (Hom/ X Vac)
  cellη = η (nodeMap node) datum                  -- the 2-cell, of either mechanism (card 155)
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `ForwardArrow` (`A`, `A′`, `p`, `slice`) | (b) | "transitioning from 𝓔_{ω_n} to 𝓔_{ω_{n+1}}" (𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′, card 158) |
| `Vac₀`, `Vac₁`, `*-terminal` | (b), (c) | "the respective vacuum states, the terminal objects of the two levels" |
| `arrow` | (c): definitional | "a directed physical transition A → B" |
| `node`, `cellη` | (b) | "the functorial Beck–Chevalley base-change 2-cell η, of either mechanism" |

## Non-vacuity

`Example.arrow` (card 158) is a forward arrow appending S¹ over the base. Its cell is the relational
cell of card 157, which is not invertible: the transition has an obstruction to discharge.

## Differences from the paper

1. **"Directed"** is not a property proved here. The arrow is the pullback functor along the tower
   map, and nothing inverts it. P3's point that the identity type has no canceling term of class
   −n is P3 Prop defect (card 84).

**Sign-off:** ☒ approved — 2026-12-01
