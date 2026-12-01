/-
Step 1 (card 154): P2 Def complex-B (the IR complex B).

P2 Def "The IR Complex $B$": "The underlying cochain complex is the \emph{tangent complex} of the flat
sector, the space of gauge-fixed (harmonic) representatives selected by the Synthesis lift …, which
at the DEC level is $\mathcal H^{1}\otimes\mathfrak g$ together with its antifield double … The
differential $\partial_{\mathrm{free}}$ is the restriction of $Q_{\mathrm{free}}$ to the flat/harmonic
sector …, and it vanishes there by Proposition~\ref{prop:bv-cohomology}."

* `complexB R`: the carrier `H ⊕ H` (harmonic fields and their antifields), with the differential
  `dB R`, defined as the restriction of `Q_BV` along the inclusion `i^BV` (a definition, class (b));
* `dB_eq_zero`: that restriction vanishes (the claim "it vanishes there", from `sdrBV`'s chain-map
  condition);
* `complexB_is_target`: B with this differential is the target of the SDR of card 49 (`sdrBV`).
-/
import SRFormal.SDR.TwoTerm

namespace SRFormal.DEC

variable {C F : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (R : TwoTermRetract C F)

/-- the carrier of the IR complex: harmonic fields and their antifield double -/
abbrev complexB := R.H × R.H

/-- `∂_free`: the restriction of `Q_BV` to the harmonic sector, read back in `B` through `p^BV` -/
noncomputable def dB : complexB R →ₗ[ℝ] complexB R := R.projBV ∘ₗ R.QBV ∘ₗ R.inclBV

/-- `Q_BV` maps the harmonic sector to zero … -/
theorem QBV_inclBV : R.QBV ∘ₗ R.inclBV = 0 := by
  have h := R.sdrBV.i_chain
  change R.QBV ∘ₗ R.inclBV = R.inclBV ∘ₗ 0 at h
  rw [h, LinearMap.comp_zero]

/-- … so **`∂_free` vanishes** -/
theorem dB_eq_zero : dB R = 0 := by
  rw [dB, ← LinearMap.comp_assoc, LinearMap.comp_assoc, QBV_inclBV]; simp

/-- B with `∂_free` is the target of the antifield-doubled SDR (card 49) -/
theorem complexB_is_target : (R.sdrBV).i = R.inclBV ∧ (R.sdrBV).p = R.projBV := ⟨rfl, rfl⟩

end SRFormal.DEC
