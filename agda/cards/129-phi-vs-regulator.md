# Card 129 — P3 Cor "Φ and the regulator close the pass on different data", at U(1)

**Status:** proved, at U(1) (unstable). Checked with `--cubical --safe --guardedness --cohesion`. No
postulates. Class (a) content.

**Paper reference:** P3 Cor phi-vs-reg: "A pass is closed twice over, and the two closures act on
the two outputs of Remark spec-correction. Neither map substitutes for the other. The cohesive
regulator reg^intra … is a map of spaces, Γ(♭Ê_ω) → ΠÊ_ω. It carries the flat output σ^♭ back to
the shape corner, returning the datum that seeds the next Synthesis (Lemma roundtrip). Because
ΓÊ_ω ≃ 𝐁U(1)^disc is 1-truncated, it transports nothing in degree two, and the charge is not among
the data it moves … The semantic function Φ is a map of groups, Spec(Ê_ω) → π_{k+1}(ΠÊ_ω). It
carries the charge n … to the 2-cell class that inhabits the obstructed identity type." Stage 17,
item (b).

**Agda file:** `agda/SRFormal/Cohesion/CoefficientTruncated.agda` (with card 128)

## Agda statements

```agda
reg-π₂-zero : fst (πHom 1 reg∙) x ≡ 1g                  -- reg transports nothing in degree two
Φʃ : GroupIso ℤ (πGr 1 ʃBU1conn∙)                       -- Φ : ℤ ≅ π₂(ΠÊ), a map of groups
no-factorization : ¬ (Σ[ h ∈ (ℤ → π 2 ΓÊ∙) ] ((n : ℤ) → π₂(reg) (h n) ≡ Φ n))
                                                        -- Φ does not factor through reg
```

## Non-vacuity

`no-factorization` uses two facts:
- π₂(reg) = 0, which rests on card 128's 1-truncation of ♭BU(1)_conn;
- Φ is injective, since it is an isomorphism, and Φ(1) ≠ Φ(0).

Neither is a definition. If the source were not 1-truncated, a lift h could exist, as it does for
the identity of ʃBU(1)_conn. The statement is the formal content of "Neither map substitutes for
the other" in degree two.

## Differences from the paper

1. **Only one direction of "neither substitutes" is stated:** Φ is not obtained through reg. The
   other half, that reg returns the shape datum seeding the next Synthesis, is the roundtrip:
   Lean card 62, with A_eq at U(1) in Agda card 120. It is not restated here.
2. **"The charge is not among the data it moves"** is read as the non-factorization in degree two.
3. **At U(1), unstable;** Γ is ♭ (risk R2). Axioms: those of card 118.

**Sign-off:** ☐ approved ☐ changes requested
