/-
# C1. Tower maps (P1 §2.4.3)

For `k ≤ l` the tower map `active l ⟶ active k` projects the classifier reached at step `l`
onto the classifier at step `k`. One step `active (k+1) ⟶ active k` is the inverse of
`activeSuccIso k` followed by the first product projection. The tower maps assemble into a
*strict* functor `ℕᵒᵖ ⥤ V` (Mathlib's `Functor.ofOpSequence`).
-/
import SRFormal.Generative.Classifier
import Mathlib.CategoryTheory.Functor.OfSequence

universe v u

namespace SRFormal

open CategoryTheory MonoidalCategory Opposite

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {C : Type*} (a : C → V) (entry : ℕ → List C)

/-- One step of the tower: `active (k+1) ≅ active k ⊗ (entering) ⟶ active k`. -/
def towerStep (k : ℕ) : active a entry (k + 1) ⟶ active a entry k :=
  (activeSuccIso a entry k).inv ≫ CartesianMonoidalCategory.fst _ _

/-- **The tower** as a functor `(ℕ, ≤)ᵒᵖ ⥤ V`, `k ↦ active k`, built from the one-step maps.
It is strictly functorial. -/
def tower : ℕᵒᵖ ⥤ V := Functor.ofOpSequence (towerStep a entry)

@[simp] lemma tower_obj (k : ℕ) : (tower a entry).obj (op k) = active a entry k := rfl

/-- The tower map `active l ⟶ active k` for `k ≤ l`. -/
def towerMap {k l : ℕ} (h : k ≤ l) : active a entry l ⟶ active a entry k :=
  (tower a entry).map (homOfLE h).op

lemma towerMap_succ (k : ℕ) : towerMap a entry (Nat.le_succ k) = towerStep a entry k :=
  Functor.ofOpSequence_map_homOfLE_succ _ k

@[simp] lemma towerMap_refl (k : ℕ) : towerMap a entry (le_refl k) = 𝟙 _ := by
  exact (tower a entry).map_id (op k)

/-- **Strict functoriality**: the tower map of a composite run is the composite of the tower
maps. -/
lemma towerMap_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    towerMap a entry (hkl.trans hlm) = towerMap a entry hlm ≫ towerMap a entry hkl := by
  exact (tower a entry).map_comp (homOfLE hlm).op (homOfLE hkl).op

end SRFormal
