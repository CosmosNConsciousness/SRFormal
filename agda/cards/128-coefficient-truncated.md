# Card 128 — P1 Lem "The extracted coefficient object is 1-truncated", at n = 1

**Status:** proved, for Ê_ω's underlying object BU(1)_conn (unstable). Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. Uses the cited form classifiers with
FormResolution (card 109), as card 118 does. Class (a) content.

**Paper reference:** P1 Lem coefficient-truncated: "For the U(1) spectrum object Ê_ω of §…, on
underlying objects, Ω^∞Γ(♭Ê_ω) ≃ Ω^∞ΓÊ_ω ≃ 𝐁U(1)^disc, the delooping of U(1) as a discrete group.
In particular π_k(ΓÊ_ω) = 0 for every k ≥ 2, so the Analysis output of a pass carries no datum in
degree two or above, and the map π₂(ΓÊ_ω) → π₂(ΠÊ_ω) induced by reg^intra is zero." Stage 17,
item (b).

**Agda file:** `agda/SRFormal/Cohesion/CoefficientTruncated.agda`

## Agda statements

```agda
Γ♭≃Γ : ♭ (♭ BU1conn) ≃ ♭ BU1conn                -- Γ♭ ≃ Γ ([Sh] Thm 6.18)
ΓÊ≃B♭U : ♭ BU1conn ≃ K♭U                        -- ΓÊ ≃ 𝐁U(1)^disc, K♭U = EM₁ (♭ U(1))
isGroupoid-ΓÊ : isGroupoid (♭ BU1conn)          -- 1-truncated
π-vanish : (k : ℕ) → isContr (π (2 + k) ΓÊ∙)     -- π_k(ΓÊ) = 0, k ≥ 2
reg∙ : ΓÊ∙ →∙ ʃBU1conn∙                          -- reg^intra = σε, u ↦ |ε u|
reg-π₂-zero : fst (πHom 1 reg∙) x ≡ 1g           -- π₂(reg^intra) = 0
Φʃ : GroupIso ℤ (πGr 1 ʃBU1conn∙)                -- the target π₂(ΠÊ) is ℤ (card 111, card 83)
```

## Non-vacuity

- **The truncation is a property of Γ = ♭, not of the object.** The Π side of the same object is
  not 1-truncated: π₂(ʃBU(1)_conn) ≅ ℤ (`Φʃ`). So "π_k = 0 for k ≥ 2" does not follow from what
  BU(1)_conn is. It needs ♭BU(1)_conn ≃ ♭BU(1) (♭Λ¹ = ∗, from FormResolution: the statement
  fails without `Infinitesimal`), and ♭BU(1) ≃ K(♭U(1),1) ([My] Lemma 2.1.4, card 118's
  `♭EM₁`).
- **reg's π₂ map is zero for the source's reason, not the target's.** The target π₂ is ℤ, which
  is not trivial.

## Differences from the paper

1. **Unstable, n = 1:** the underlying object BU(1)_conn, not the spectrum Ê_ω. "Ω^∞" is the
   identity here.
2. **Γ is ♭ on crisp data** (risk R2). "BU(1)^disc" is K(♭U(1),1): U(1) with the discrete
   topology, as a group.
3. **Axioms used:** those of card 118.

**Sign-off:** ☐ approved ☐ changes requested
