# Card 156 — P1 §2.3.1: "It is an equivalence precisely when c_ω is"

**Status:** proved for every map of classifying objects. Checked with `--cubical --safe
--guardedness`. No postulates, no axioms. Class (a). Step 2 of the build order (L-T).

This card extends the counted row "P1 §2.3.1, the intrinsic cell" (card 124). The clause
"precisely when π₁(G) = 0", and E ≅ Hom(π₁G, π₁G), remain at U(1) until general G (Step 4).

**Paper reference:** P1 §2.3.1, the intrinsic comparison: "The associated comparison is the mate of
this triangle, namely the unit of $c_\omega^{*}\dashv(c_\omega)_{*}$ whiskered by $\pi_\omega^{*}$:
$\etacov\colon\pi_{\omega}^{*}\Longrightarrow(c_{\omega})_{*}\,c_{\omega}^{*}\,\pi_{\omega}^{*}\simeq
(c_{\omega})_{*}\,\pi_{\tilde\omega}^{*}$. It is an equivalence precisely when $c_\omega$ is, that is,
precisely when $\pi_1(G)=0$."

**Agda file:** `agda/SRFormal/Cohesion/TowerMechanisms.agda`

## Agda statements

```agda
ηcov q Y = η q (π* q Y)          -- the unit whiskered by π_ω^*: component at each Y : Type
equiv→η-invertible   : isEquiv q → (X : Fam D) → ηInvertible q X
ηcov-invertible≃equiv : ((Y : Type) → ηInvertible q (π* q Y)) ≃ isEquiv q
equiv→pullback-equiv : isEquiv q → isEquiv (q* q)            -- then c_q^* is an equivalence
cover-not-invertible : ¬ ((Y : Type) → ηInvertible (λ (_ : Unit) → base) (π* _ Y))
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `ηcov` | (b) | "the unit of c_ω^* ⊣ (c_ω)_* whiskered by π_ω^*" |
| `ηcov-invertible≃equiv` | (a) | "It is an equivalence precisely when c_ω is". Proof of the hard direction: at Y = fib(q)(d), the identity of the fibre has a preimage under the cell, which contracts the fibre. |
| `equiv→η-invertible`, `equiv→pullback-equiv` | (c): transport along the contraction of the fibre; precomposition with an equivalence | (the converse direction; c_q^* an equivalence) |
| `cover-not-invertible` | (a): non-vacuity | "The worked U(1) computation … is this cell, with c_ω the exponential covering" (in shape form, 1 = ʃℝ → ʃU(1) = S¹; the delooped form is card 124) |

**Verdict:** P1's first clause is proved for every map q of classifying objects, with the cell an
equivalence in the slice (at every point of D, at every Y). The second clause is card 124's U(1)
case.

## Non-vacuity

`cover-not-invertible`: for the shape of the universal cover of U(1), 1 → S¹, the cell is not an
equivalence, since S¹ is not contractible (winding of `loop` is 1). Card 124 proves the delooped
case BR → BU(1) at the test object K(ℤ,2).

## Differences from the paper

1. **"c_ω is an equivalence"** is read as "q is an equivalence". Then c_q^* = q* is an equivalence
   of slices (`equiv→pullback-equiv`). The converse, that c_q^* being an equivalence forces q to be
   one, is not stated.
2. **"An equivalence"** of natural transformations is invertibility at every component Y and every
   point d. That is the internal reading of an invertible 2-cell between functors 𝓔_dSt → 𝓔_ω.

**Sign-off:** ☒ approved — 2026-12-01
