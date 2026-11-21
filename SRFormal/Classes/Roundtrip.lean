/-
# The Synthesis–Analysis roundtrip on classes (P3 Lem "Synthesis–Analysis Roundtrip",
P1 Rem "Why A is the shape unit")

At the level of classes: let `O = S_h(p)` be gauge-fixed over `p` with `θ O = 0` (flatness; the
harmonic representative is `0`). Its Analysis output is `p` (Thm unit (ii)). The regulator step is
the identification of Rem "Why A is the shape unit": for flat `O`, `A O = reg^intra(flat output
of O)`. It is taken as a hypothesis (`RegulatorData`). Then `reg^intra(σ♭) = p`.

The homotopy-level statement (points of the pullback, the witnessing path, the descent along the
full faithfulness of `Disc`) and P3 Cor "Constructive Sufficiency" are out of reach
(`docs/Roadmap.md`).
-/
import SRFormal.Classes.Basic

namespace SRFormal.Classes

variable {Be Bc F P L D : Type*} [AddCommGroup Be] [AddCommGroup Bc] [AddCommGroup F]
  [AddCommGroup P] [AddCommGroup L] [AddCommGroup D]

namespace Hexagon

variable {H : Hexagon Be Bc F P L D}

/-- The regulator data on classes: a group `Γ` of flat outputs, the flat-output map on flat
classes, and the intra-node regulator, with the identification `A = reg ∘ (flat output)` on flat
classes (P1 Rem "Why A is the shape unit"). -/
structure RegulatorData (H : Hexagon Be Bc F P L D) (Γ : Type*) [AddCommGroup Γ] where
  flatOut : H.θ.ker →+ Γ
  reg : Γ →+ Bc
  A_eq : ∀ O : H.θ.ker, H.A O = reg (flatOut O)

variable (σ : H.Section)

/-- Flatness of a synthesized class: `θ(S_h p) = 0` iff `h(ch p) = 0`. -/
theorem S_flat_iff (S : SynthesisMap σ) (p : Bc) : H.θ (S.S p) = 0 ↔ σ.h (H.ch p) = 0 := by
  rw [(S.gf p).2]

/-- **P3 Lem "Synthesis–Analysis Roundtrip"** on classes: for `O = S_h(p)` flat,
`reg^intra(σ♭) = p`. -/
theorem roundtrip {Γ : Type*} [AddCommGroup Γ] (R : RegulatorData H Γ) (S : SynthesisMap σ)
    (p : Bc) (hflat : H.θ (S.S p) = 0) : R.reg (R.flatOut ⟨S.S p, hflat⟩) = p := by
  rw [← R.A_eq]
  exact A_S σ S p

end Hexagon

end SRFormal.Classes
