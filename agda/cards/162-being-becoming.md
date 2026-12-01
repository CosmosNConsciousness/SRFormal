# Card 162 — P1 Def "Being and Becoming"

**Status:** stated (definition), with the abelian group structure proved. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. Class (b) specification (Stage 26
review, decision 1). Its "these are abelian groups" is card 160's `classesAb`, which is (a)
generic. Step 3 of the build order (L-S).

**Paper reference:** P1 Def def:being-becoming: "Let $\Being_\omega:=\mathrm{Stab}(\mathcal{E}_\omega)$,
and let $\Becoming_\omega:=\{A\in\mathrm{Stab}(\mathcal{E}_\omega)\mid\text{the counit }\flat A\to A
\text{ is an equivalence}\}$, so that $\Becoming_\omega$ is the full subcategory of $\flat$-modal
(equivalently, discrete) stable types … $\Being_\omega(X):=\mathcal{E}_\omega(X,\Ebom)$,
$\Becoming_\omega(X):=\mathcal{E}_\omega(X,\Pi\Ebom)$ … Because $\mathcal{E}_\omega(X,-)$ preserves
the homotopy pullback of Figure~\ref{fig:hex} and is additive on $\mathrm{Stab}(\mathcal{E}_\omega)$,
these are abelian groups". P1 §2.2, Convention: "We write $\mathrm{Stab}(\mathcal{E}_\omega)$ … for
$\mathrm{Stab}(\mathcal{E}_{dSt})$ … with this level fixed."

**Agda files:** `agda/SRFormal/Cohesion/StableLayer.agda`; `agda/SRFormal/Spectra.agda`

## Agda statements

```agda
Being = ΩSpectrum
isBecoming (@♭ E) = (@♭ m : ℕ) → isEquiv (ε {A = typ (space E m)})
Becoming = Σ[ E ∈ ♭ ΩSpectrum ] ♭-ind (λ _ → Type) isBecoming E
Being-at E X = classesAb E X ;  Becoming-at ΠE X = classesAb ΠE X      -- abelian groups
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `Being` | (b) | "Being_ω := Stab(𝓔_ω)" (with P1's convention, Stab(𝓔_dSt)) |
| `isBecoming`, `Becoming` | (b) | "{A ∈ Stab(𝓔_ω) \| the counit ♭A → A is an equivalence}" |
| `Being-at`, `Becoming-at` | (b), with (a) `classesAb` (card 160) | "Being_ω(X) := 𝓔_ω(X, Ê_ω), Becoming_ω(X) := 𝓔_ω(X, ΠÊ_ω) … these are abelian groups" |

## Non-vacuity

`0Sp-becoming` (card 161). At U(1), Being(X) is card 116's group on π₀(X → BU(1)_conn), and
Becoming uses ΠÊ_U(1) of card 163.

## Differences from the paper

1. **"Canonically equivalent to Stab(∞Grpd) via Disc ⊣ Γ"** is not stated. Internally the ♭-modal
   crisp types are the discrete ones, and Stab(∞Grpd) has no separate internal form.
2. **Becoming consists of crisp spectra**, since ♭ applies to crisp types.
3. **The classes** are π₀ of maps into level 0 (Ω^∞). The group structure comes from the
   deloopings (E₀ ≃ Ω²E₂). P1's additivity on Stab is this.

**Sign-off:** ☒ approved — 2026-12-01
