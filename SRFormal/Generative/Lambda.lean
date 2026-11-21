/-
# B1. The generative functor Λ : 𝒟 ⥤ V (P1 §2.1)

For a monoidal category `V` and an object `D : V`, `Λ D : 𝒟 ⥤ V` sends `n ↦ D^{⊗n}` and is
strong monoidal. It is unique: any two strong monoidal functors `𝒟 ⥤ V` whose value at `1` is
isomorphic to `D` are monoidally isomorphic. So `Λ` is fixed by `Λ(x)` alone.
-/
import SRFormal.Bord.Syntax
import SRFormal.Free.TensorPow
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

universe v u

namespace SRFormal

open CategoryTheory MonoidalCategory FreeSym
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

namespace Syntax

/-- In `𝒟` every morphism is an identity. -/
lemma eq_of_hom {m n : Syntax} (φ : m ⟶ n) : m = n := Discrete.ext (Discrete.eq_of_hom φ)

end Syntax

variable (D : V)

/-- **Λ** (P1 §2.1): the functor `𝒟 ⥤ V`, `n ↦ D^{⊗n}`. -/
def Lambda : Syntax ⥤ V := Discrete.functor (fun n => T D n)

@[simp] lemma Lambda_obj (n : ℕ) : (Lambda D).obj ⟨n⟩ = T D n := rfl

lemma Lambda_map {m n : Syntax} (φ : m ⟶ n) :
    (Lambda D).map φ = eqToHom (congrArg (T D) (congrArg Discrete.as (Syntax.eq_of_hom φ))) := by
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  obtain rfl : m = n := Discrete.eq_of_hom φ
  rw [Subsingleton.elim φ (𝟙 _), CategoryTheory.Functor.map_id]
  exact (eqToHom_refl _ _).symm

/-- `Λ` is strong monoidal. -/
def Lambda.coreMonoidal : (Lambda D).CoreMonoidal where
  εIso := Iso.refl _
  μIso m n := μ D m.as n.as
  μIso_hom_natural_left {m m'} φ n := by
    obtain rfl := Syntax.eq_of_hom φ
    rw [Subsingleton.elim φ (𝟙 _)]
    simp
  μIso_hom_natural_right {n n'} m φ := by
    obtain rfl := Syntax.eq_of_hom φ
    rw [Subsingleton.elim φ (𝟙 _)]
    simp
  associativity m n p := by
    rw [Lambda_map]
    exact μ_assoc D m.as n.as p.as
  left_unitality n := by
    rw [Lambda_map]
    show (λ_ (T D n.as)).hom = (𝟙 (𝟙_ V) ▷ T D n.as) ≫ (μ D 0 n.as).hom ≫
      eqToHom (congrArg (T D) (Nat.zero_add n.as))
    rw [id_whiskerRight, Category.id_comp]
    exact μ_left_unit D n.as
  right_unitality m := by
    rw [Lambda_map]
    have : eqToHom (congrArg (T D) (Nat.add_zero m.as)) = 𝟙 (T D m.as) := eqToHom_refl _ _
    show (ρ_ (T D m.as)).hom = (T D m.as ◁ 𝟙 (𝟙_ V)) ≫ (ρ_ (T D m.as)).hom ≫
      eqToHom (congrArg (T D) (Nat.add_zero m.as))
    rw [this, whiskerLeft_id, Category.id_comp, Category.comp_id]

instance Lambda.monoidal : (Lambda D).Monoidal := (Lambda.coreMonoidal D).toMonoidal

lemma Lambda_μ (m n : Syntax) : μ (Lambda D) m n = (FreeSym.μ D m.as n.as).hom := rfl
lemma Lambda_ε : ε (Lambda D) = 𝟙 (𝟙_ V) := rfl

/-- `Λ(1) ≅ D` (the value at the generator `x`). -/
def Lambda_one : (Lambda D).obj ⟨1⟩ ≅ D := λ_ D

/-! ### Uniqueness -/

variable {D}

section uniqueness

variable (F : Syntax ⥤ V) [F.Monoidal] (j : F.obj ⟨1⟩ ≅ D)

/-- The comparison `D^{⊗n} ≅ F ⟨n⟩` built from `j` and the structure maps of `F`. -/
def chi : (n : ℕ) → (T D n ≅ F.obj ⟨n⟩)
  | 0 => Functor.Monoidal.εIso F
  | n + 1 => tensorIso (chi n) j.symm ≪≫ Functor.Monoidal.μIso F ⟨n⟩ ⟨1⟩

lemma chi_zero_hom : (chi F j 0).hom = ε F := rfl
lemma chi_succ_hom (n : ℕ) :
    (chi F j (n + 1)).hom = ((chi F j n).hom ⊗ₘ j.inv) ≫ μ F ⟨n⟩ ⟨1⟩ := rfl

lemma rightUnitor_syntax (m : ℕ) : (ρ_ (⟨m⟩ : Syntax)).hom = 𝟙 _ := Subsingleton.elim _ _

lemma associator_syntax (m n : ℕ) :
    (α_ (⟨m⟩ : Syntax) ⟨n⟩ ⟨1⟩).hom = 𝟙 (⟨m + n + 1⟩ : Syntax) := Subsingleton.elim _ _

/-- `chi` is compatible with the tensor structures. -/
lemma chi_tensor (m : ℕ) : ∀ n : ℕ,
    (FreeSym.μ D m n).hom ≫ (chi F j (m + n)).hom =
      ((chi F j m).hom ⊗ₘ (chi F j n).hom) ≫ μ F ⟨m⟩ ⟨n⟩
  | 0 => by
    have hru := Functor.LaxMonoidal.right_unitality F (⟨m⟩ : Syntax)
    rw [rightUnitor_syntax] at hru
    erw [F.map_id, Category.comp_id] at hru
    show (ρ_ (T D m)).hom ≫ (chi F j m).hom =
      ((chi F j m).hom ⊗ₘ ε F) ≫ μ F ⟨m⟩ (𝟙_ Syntax)
    rw [tensorHom_def, Category.assoc, ← hru]
    exact (rightUnitor_naturality _).symm
  | n + 1 => by
    have hassoc := Functor.LaxMonoidal.associativity F (⟨m⟩ : Syntax) ⟨n⟩ ⟨1⟩
    rw [associator_syntax] at hassoc
    erw [F.map_id, Category.comp_id] at hassoc
    show (FreeSym.μ D m (n + 1)).hom ≫ (chi F j (m + n + 1)).hom =
      ((chi F j m).hom ⊗ₘ (chi F j (n + 1)).hom) ≫ μ F ⟨m⟩ ⟨n + 1⟩
    rw [μ_succ_hom, chi_succ_hom, chi_succ_hom, Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, chi_tensor m n]
    have h2 : F.obj ⟨m⟩ ◁ μ F ⟨n⟩ ⟨1⟩ ≫ μ F ⟨m⟩ ⟨n + 1⟩ =
        (α_ _ _ _).inv ≫ μ F ⟨m⟩ ⟨n⟩ ▷ F.obj ⟨1⟩ ≫ μ F ⟨m + n⟩ ⟨1⟩ := by
      rw [← cancel_epi (α_ (F.obj ⟨m⟩) (F.obj ⟨n⟩) (F.obj ⟨1⟩)).hom, Iso.hom_inv_id_assoc]
      exact hassoc.symm
    have h3 : ((chi F j m).hom ⊗ₘ (((chi F j n).hom ⊗ₘ j.inv) ≫ μ F ⟨n⟩ ⟨1⟩)) =
        ((chi F j m).hom ⊗ₘ ((chi F j n).hom ⊗ₘ j.inv)) ≫ F.obj ⟨m⟩ ◁ μ F ⟨n⟩ ⟨1⟩ := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h3, Category.assoc, h2]
    monoidal

/-- Every strong monoidal functor `F : 𝒟 ⥤ V` with `F(1) ≅ D` is monoidally isomorphic to
`Λ D`. -/
def lambdaIso : LaxMonoidalFunctor.of (Lambda D) ≅ LaxMonoidalFunctor.of F :=
  LaxMonoidalFunctor.isoOfComponents (fun n => chi F j n.as)
    (fun φ => by
      obtain rfl := Syntax.eq_of_hom φ
      rw [Subsingleton.elim φ (𝟙 _)]
      simp)
    (by show 𝟙 (𝟙_ V) ≫ ε F = ε F; simp)
    (fun m n => chi_tensor F j m.as n.as)

end uniqueness

/-- **Uniqueness of Λ** (B1). Any two strong monoidal functors `𝒟 ⥤ V` whose values at `1`
are isomorphic to `D` are isomorphic as monoidal functors. In particular each is monoidally
isomorphic to `Λ D`: Λ is fixed by its value on the generator. -/
theorem lambda_unique (F G : Syntax ⥤ V) [F.Monoidal] [G.Monoidal]
    (jF : F.obj ⟨1⟩ ≅ D) (jG : G.obj ⟨1⟩ ≅ D) :
    Nonempty (LaxMonoidalFunctor.of F ≅ LaxMonoidalFunctor.of G) :=
  ⟨(lambdaIso F jF).symm ≪≫ lambdaIso G jG⟩

/-- **Existence of Λ** (B1): a strong monoidal functor `𝒟 ⥤ V` with `Λ(1) ≅ D`. -/
theorem lambda_exists (D : V) :
    ∃ (L : Syntax ⥤ V) (_ : L.Monoidal), Nonempty (L.obj ⟨1⟩ ≅ D) :=
  ⟨Lambda D, inferInstance, ⟨Lambda_one D⟩⟩

end SRFormal
