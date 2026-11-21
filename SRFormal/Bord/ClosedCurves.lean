/-
# No closed causal curves (P3 Cor 5.5(ii))

* `End_{Bord}(𝟙)` has exactly one element, the identity: a closed causal curve would be a
  bordism from the empty set to itself other than the empty bordism.
* `Hom(𝟙, x^{⊗n})` and `Hom(x^{⊗n}, 𝟙)` are empty for `n ≥ 1`: nothing creates points out of
  nothing (cups / coevaluations) or annihilates them (caps / evaluations).
-/
import SRFormal.Bord.Theorems

namespace SRFormal

open CategoryTheory MonoidalCategory BordDir

namespace BordDir

/-- **No closed causal curves** (P3 Cor 5.5(ii)): the only endomorphism of the empty
bordism `𝟙` is the identity. -/
theorem end_unit_eq_id (φ : 𝟙_ BordDir ⟶ 𝟙_ BordDir) : φ = 𝟙 _ := by
  apply hom_ext
  · ext i; exact i.elim0
  · funext i; exact i.elim0

/-- `End(𝟙)` is a singleton. -/
instance : Unique (𝟙_ BordDir ⟶ 𝟙_ BordDir) where
  default := 𝟙 _
  uniq := end_unit_eq_id

/-- No bordism creates points from nothing: `Hom(𝟙, x^{⊗n}) = ∅` for `n ≥ 1`. -/
theorem isEmpty_hom_unit_xPow {n : ℕ} (hn : 1 ≤ n) : IsEmpty (𝟙_ BordDir ⟶ xPow n) := by
  rw [xPow_eq]; exact isEmpty_hom_of_ne (by simp; omega)

/-- No bordism annihilates points: `Hom(x^{⊗n}, 𝟙) = ∅` for `n ≥ 1`. -/
theorem isEmpty_hom_xPow_unit {n : ℕ} (hn : 1 ≤ n) : IsEmpty (xPow n ⟶ 𝟙_ BordDir) := by
  rw [xPow_eq]; exact isEmpty_hom_of_ne (by simp; omega)

end BordDir

end SRFormal
