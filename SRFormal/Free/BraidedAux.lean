/-
# Checking that a strong monoidal functor preserves the braiding

For a strong monoidal functor `F` between braided monoidal categories, say that `F` *preserves
the braiding at* `(A, B)` if `F (β_{A,B}) = δ ≫ β_{F A, F B} ≫ μ`. The hexagon identities show
that this property is closed under tensor products in either variable, and it always holds when
one of the objects is the unit.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe v₁ v₂ u₁ u₂

namespace SRFormal

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- `F` preserves the braiding at `(A, B)`. -/
def BraidOK (A B : C) : Prop :=
  F.map (β_ A B).hom = δ F A B ≫ (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A

lemma braidOK_iff (A B : C) :
    BraidOK F A B ↔ μ F A B ≫ F.map (β_ A B).hom = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A := by
  unfold BraidOK
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h]; simp

lemma braidOK_tensor_right {A B C' : C} (h₁ : BraidOK F A B) (h₂ : BraidOK F A C') :
    BraidOK F A (B ⊗ C') := by
  unfold BraidOK at *
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp only [Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, h₁, h₂]
  have nat : (β_ (F.obj A) (F.obj (B ⊗ C'))).hom =
      F.obj A ◁ δ F B C' ≫ (β_ (F.obj A) (F.obj B ⊗ F.obj C')).hom ≫ μ F B C' ▷ F.obj A := by
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.comp_id]
  rw [nat, BraidedCategory.braiding_tensor_right_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc]

lemma braidOK_tensor_left {A B C' : C} (h₁ : BraidOK F A C') (h₂ : BraidOK F B C') :
    BraidOK F (A ⊗ B) C' := by
  unfold BraidOK at *
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, h₁, h₂]
  have nat : (β_ (F.obj (A ⊗ B)) (F.obj C')).hom =
      δ F A B ▷ F.obj C' ≫ (β_ (F.obj A ⊗ F.obj B) (F.obj C')).hom ≫ F.obj C' ◁ μ F A B := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp,
      Functor.Monoidal.δ_μ, whiskerLeft_id, Category.comp_id]
  rw [nat, BraidedCategory.braiding_tensor_left_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc]

lemma braiding_unit_right_eq (A : C) : (β_ A (𝟙_ C)).hom = (ρ_ A).hom ≫ (λ_ A).inv := by
  rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma braiding_unit_left_eq (A : C) : (β_ (𝟙_ C) A).hom = (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma braidOK_unit_right (A : C) : BraidOK F A (𝟙_ C) := by
  unfold BraidOK
  have h2 : (β_ (F.obj A) (F.obj (𝟙_ C))).hom =
      F.obj A ◁ η F ≫ (β_ (F.obj A) (𝟙_ D)).hom ≫ ε F ▷ F.obj A := by
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.comp_id]
  rw [braiding_unit_right_eq, F.map_comp, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_leftUnitor_inv, h2, braiding_unit_right_eq]
  simp only [Category.assoc]

lemma braidOK_unit_left (A : C) : BraidOK F (𝟙_ C) A := by
  unfold BraidOK
  have h2 : (β_ (F.obj (𝟙_ C)) (F.obj A)).hom =
      η F ▷ F.obj A ≫ (β_ (𝟙_ D) (F.obj A)).hom ≫ F.obj A ◁ ε F := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp,
      Functor.Monoidal.η_ε, whiskerLeft_id, Category.comp_id]
  rw [braiding_unit_left_eq, F.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor_inv, h2, braiding_unit_left_eq]
  simp only [Category.assoc]

end SRFormal
