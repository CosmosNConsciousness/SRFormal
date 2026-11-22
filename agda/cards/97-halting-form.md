# Card 97 — The halting form: τ_{≤k+1} X ≃∙ K(E, k+1)

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P1 eq. (halting), §2.4.4: "𝐁^{k+1} E ≃ τ_{≤k+1} Π Ê_ω." "The first
delooping exists for any group E, and further ones require E abelian, so k ≥ 1 forces E
abelian." Stage 10 brief, item 1, milestone (c).

**Agda file:** `agda/SRFormal/EMCorollaries.agda`

## Paper statement (plain language)

After k+1 deloopings of the extracted obstruction group E, the (k+1)-truncation of the shape
corner is 𝐁^{k+1}E = K(E, k+1).

## Agda statements

```agda
-- E : AbGroup ℓ, k : ℕ, X : Pointed ℓ, conn : isConnected (2 + k) (typ X),
-- e : GroupIso (πGr k X) (AbGroup→Group E)
halting : EM∙ E (suc k) ≃∙ hLevelTrunc∙ (3 + k) X        -- K(E, k+1) ≃∙ τ_{≤k+1} X
τ₂S²≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ hLevelTrunc∙ 4 (S₊∙ 2)       -- the U(1) instance, k = 1
-- k = 0 for any group: postnikov₁ (card 98) and EM₁-recognition (card 95)
```

## Library results used

`Cubical.HITs.Truncation` (`truncOfTruncIso`, `isOfHLevelTrunc`), `Cubical.Homotopy.Group.Base`
(`πTruncGroupIso`), card 96.

## Differences from the paper

1. **The shape is a parameter.** X stands for Π Ê_ω. The shape modality is out of reach (no
   cohesive ∞-toposes), so what is proved is: *whenever* the shape corner is k-connected with
   π_{k+1} ≅ E, its (k+1)-truncation is K(E, k+1). This turns card 83's halting *hypothesis*
   (corner = K(E, k+1)) into a condition on the corner's homotopy groups.
2. **The k-connectedness of the corner is a hypothesis.** The paper gets it from the construction
   (E is the first non-trivial stage: "the first non-trivial Postnikov stage of the shape it
   detects").
3. **𝐁^{k+1}E is K(E, k+1)** (`EM E (k+1)`), as in cards 83 and 87.
4. **Stable form not stated.** Σ^{k+1}HE ≃ τ_{≤k+1} Π Ê_ω needs spectra, which are out of reach.

**Sign-off:** ☒ approved — 2026-11-22
