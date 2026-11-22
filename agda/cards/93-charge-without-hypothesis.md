# Card 93 — Φ_G with E = π_k(G): π_k of a connected H-space is abelian

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm "Charge-as-Witness, single-stage general case"
(thm:charge-witness-general): "π_k(G) ≃ E", and "the map G → K(E, k) that the Postnikov stage
supplies". Stage 9 brief, item 7. Upgrades card 88.

**Agda file:** `agda/SRFormal/ChargeGroup.agda`

## Paper statement (plain language)

The obstruction group E is π_k(G). The Postnikov stage supplies a map G → K(E, k), which carries
the charge to the tautological class.

## Agda statements

```agda
cong₂Funct' : cong₂ f p q ≡ cong (f x) q ∙ cong (λ z → f z v) p
EH-H' : conj (μₗ e₀) (cong₂ μ a b) ≡ b ∙ a
loop-comm : (a b : e₀ ≡ e₀) → a ∙ b ≡ b ∙ a          -- loops in an H-space commute
π-ab : (j : ℕ) → AbGroup ℓ                            -- π_k(G) as an abelian group, k = j + 1
π-ab-iso : (j : ℕ) → GroupIso (πGr j G) (AbGroup→Group (π-ab j))
Φ-G-π : (j : ℕ) → Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc (suc j)) (EM∙ (π-ab j) (suc (suc j))))
```

## Library results used

`Cubical.Homotopy.Group.Base` (`π-comm`, for k ≥ 2), `Cubical.Algebra.AbGroup`
(`Group→AbGroup`), card 92 (`EH-H`).

## Differences from the paper

1. **Partial: the hypothesis π_k(G) ≅ E is removed by taking E := π_k(G).** π_k(G) is abelian
   for a connected H-space: `loop-comm` for k = 1, the library's `π-comm` for k ≥ 2. `Φ-G-π` states
   the charge-as-witness bijection with no hypothesis.
2. **The Postnikov map G → K(π_k G, k) is card 98** (Stage 10). agda/cubical v0.9 has no
   recognition theorem for Eilenberg–MacLane spaces, so Stage 10 proves one (cards 95, 96): a
   pointed, (k−1)-connected, k-truncated type is K(π_k, k). The Postnikov map is G → τ_{≤k} G
   followed by that equivalence: `postnikov-map₁` for k = 1, `postnikov-map` for k ≥ 2. The k = 1
   case needs no torsor description of EM₁; it goes through the loop space instead. The paper
   uses the map only in its naturality argument for the class of the charge, which is not
   formalized beyond U(1) (card 85).

**Sign-off:** ☒ approved — 2026-11-22
