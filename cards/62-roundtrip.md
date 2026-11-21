# Card 62 — The Synthesis–Analysis roundtrip on classes

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3 §3, Lem "Synthesis–Analysis Roundtrip" (lem:roundtrip); P1 Rem "Why A is
the shape unit" (rem:A-is-u). Stage 6 brief, item i.

**Lean file:** `SRFormal/Classes/Roundtrip.lean`

## Paper statement (plain language)

Let O = S(p) be the Synthesis output built by gluing p to the harmonic representative 0, and
suppose θ(O) ≃ 0 (flatness). Let σ♭ be the flat output of the Analysis phase. Then
reg^intra(σ♭) ≃ p.

## Lean statements

```lean
structure RegulatorData (H) (Γ) where           -- flat outputs and the regulator, on classes
  flatOut : H.θ.ker →+ Γ
  reg : Γ →+ Bc
  A_eq : ∀ O : H.θ.ker, H.A O = reg (flatOut O)   -- Rem "Why A is the shape unit", a hypothesis
theorem S_flat_iff (S) (p) : θ (S.S p) = 0 ↔ σ.h (ch p) = 0
theorem roundtrip (R : RegulatorData H Γ) (S) (p) (hflat : θ (S.S p) = 0) :
    R.reg (R.flatOut ⟨S.S p, hflat⟩) = p
```

## Differences from the paper

1. **Classes, not points.** The paper's statement is about points of the pullback and a witnessing
   path for θ(O) ≃ 0. On classes it reduces to A(S_h p) = p (card 55) together with the
   identification A = reg^intra ∘ (flat output) on flat classes. That identification is P1 Rem
   "Why A is the shape unit", taken as a hypothesis as the brief says.
2. **Out of reach** (docs/Roadmap.md): the homotopy-level statement (points of the pullback, the
   witnessing path, the descent along Disc), and P3 Cor "Constructive Sufficiency".

**Sign-off:** ☐ approved ☐ changes requested
