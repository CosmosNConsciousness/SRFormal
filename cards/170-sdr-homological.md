# Card 170 — P2 Def "Strong Deformation Retract" on Mathlib's homological complexes

**Status:** stated (definition), with one consequence proved. Built with Lean 4 and Mathlib. No
`sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Class (b) specification (Stage 26
review, decision 1). Step 6 of the build order (moved from Step 1).

**Paper reference:** P2 Def "Strong Deformation Retract", eqs. (SDR1)–(SDR3): chain maps $i$, $p$
and a degree $-1$ map $K$ with $p\,i=\mathrm{id}$, $\mathrm{id}-i\,p=\partial K+K\partial$,
$K i=0$, $pK=0$, $KK=0$.

**Lean file:** `SRFormal/SDR/Homological.lean`

## Lean statements

```lean
structure SDRC (A B : HomologicalComplex V c) where      -- V preadditive, c any complex shape
  i : B ⟶ A ;  p : A ⟶ B ;  i_p : i ≫ p = 𝟙 B
  K : Homotopy (𝟙 A) (p ≫ i)
  K_i : ∀ j k, i.f j ≫ K.hom j k = 0 ;  p_K : ∀ j k, K.hom j k ≫ p.f k = 0
  K_K : ∀ j k l, K.hom j k ≫ K.hom k l = 0
def SDRC.toHomotopyEquiv (S : SDRC A B) : HomotopyEquiv A B
def SDRC.refl (A) : SDRC A A ;  theorem SDRC.refl_K_hom : (refl A).K.hom j k = 0
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `SDRC` | (b) | (SDR1)–(SDR3), with i, p chain maps of complexes and K a degree −1 map (Mathlib's `Homotopy` has components only between related degrees) |
| `toHomotopyEquiv` | (c): an SDR is a homotopy equivalence | — |
| `refl` | non-vacuity | — |

## Differences from the paper

1. **The SDRs of P2's instances** (the BV SDR on C_N, card 37; the forward SDR, card 51) are still
   built on total modules (card 32). Their transfer to `SDRC` is not done. This card removes the
   modelling gap of the *definition* (gap M in the survey).

**Sign-off:** ☒ approved — 2026-12-02
