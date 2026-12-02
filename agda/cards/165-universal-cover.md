# Card 165 — Universal covers through a shape map

**Status:** proved, generic HoTT. Checked with `--cubical --safe --guardedness`. No postulates.
Class (a), generic. Step 4 of the build order (L-G).

**Paper reference:** P1 §2.3.1: "Let $\tilde A_\omega\to A_\omega$ be the map of classifying objects
induced by the universal cover of the structure group of a level, $\mathbf{B}\tilde G\to\mathbf{B}G$
for $A_\omega\simeq\mathbf{B}G$ … It is an equivalence precisely when $c_\omega$ is, that is,
precisely when $\pi_1(G)=0$."

**Agda file:** `agda/SRFormal/UniversalCover.agda`

## Agda statements

```agda
fiber-fst : fiber (fst {B = P}) b ≃ P b
fst-equiv≃ : isEquiv (fst {B = P}) ≃ ((b : B) → isContr (P b))
Cov X u b = ∥ pt X ≡ u b ∥ 3 ;  B̃ X u = Σ B (Cov X u) ;  c X u = fst      -- pullback of X⟨2⟩
c-equiv≃ΩX : Conn X → u b₀ ≡ pt X → isEquiv (c X u) ≃ isContr (∥ pt X ≡ pt X ∥ 3)
contr-trunc≃π₁ : Conn Y → isContr (∥ Y ∥ 3) ≃ isContr ∥ pt Y ≡ pt Y ∥₂
cover-equiv≃π₁ : … → Conn (pt X ≡ pt X) → isEquiv (c X u) ≃ isContr ∥ Path (pt X ≡ pt X) refl refl ∥₂
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `Cov`, `B̃`, `c` | (b) | "BG̃ → BG", with X = ʃBG and u its unit (card 166): the pullback of the 2-connected cover; its loop map is the pullback of the 1-connected cover of ʃG |
| `cover-equiv≃π₁` (with `c-equiv≃ΩX`, `contr-trunc≃π₁`) | (a), generic | "c_ω is an equivalence … precisely when π₁(G) = 0" |

## Non-vacuity

Card 166: not an equivalence at U(1), an equivalence at the additive line.

## Differences from the paper

1. **The universal cover** is constructed from the shape: G̃ is the pullback of the universal cover
   of ʃG along the unit. In the model this is the smooth universal cover of a Lie group.

**Sign-off:** ☒ approved — 2026-12-02
