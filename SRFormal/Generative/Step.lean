/-
# B2. The input: a step map for every step (P1 §2.1)

A specification assigns to every step `k` an object `A` (the classifier active at that step)
and a map `D ⟶ A` from the formal disk `D` into it.

Yoneda reading: `D ⟶ A` is the value at `A` of the corepresentable functor `coyoneda D`
("maps out of `D`"). So a step map is an *element* (a point) of `coyoneda D`, and a step
specification is a sequence of such points. By the Yoneda lemma the same datum is a natural
transformation `coyoneda A ⟶ coyoneda D`.
-/
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Elements

universe v u

namespace SRFormal

open CategoryTheory Opposite

variable {V : Type u} [Category.{v} V] (D : V)

/-- A step specification: for every step `k`, an object `A` and a step map `D ⟶ A`. -/
abbrev StepSpec : Type (max u v) := ℕ → Σ A : V, (D ⟶ A)

variable {D}

/-- A step specification defined by a rule: classifiers `cls k` and maps `map k : D ⟶ cls k`. -/
def StepSpec.ofRule (cls : ℕ → V) (map : ∀ k, D ⟶ cls k) : StepSpec D := fun k => ⟨cls k, map k⟩

@[simp] lemma StepSpec.ofRule_fst (cls : ℕ → V) (map : ∀ k, D ⟶ cls k) (k : ℕ) :
    (StepSpec.ofRule cls map k).1 = cls k := rfl

variable (D)

/-- **Yoneda reading, value form.** `D ⟶ A` *is* the value at `A` of the corepresentable
functor of `D` (definitionally). -/
lemma hom_eq_coyoneda_obj (A : V) : (D ⟶ A) = (coyoneda.obj (op D)).obj A := rfl

/-- **Yoneda reading, point form.** A step specification is the same as a sequence of
elements (points) of the corepresentable functor `coyoneda D`. -/
def stepSpecEquivElements : StepSpec D ≃ (ℕ → (coyoneda.obj (op D)).Elements) where
  toFun s k := Functor.elementsMk _ (s k).1 (s k).2
  invFun e k := ⟨(e k).obj, (e k).val⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Yoneda reading, natural-transformation form.** A step map `D ⟶ A` is the same as a
natural transformation `coyoneda A ⟶ coyoneda D`: precomposition with it turns maps out of
`A` into maps out of `D`. -/
def stepMapEquivNatTrans (A : V) : (D ⟶ A) ≃ (coyoneda.obj (op A) ⟶ coyoneda.obj (op D)) :=
  (coyonedaEquiv (X := A) (F := coyoneda.obj (op D))).symm

@[simp] lemma stepMapEquivNatTrans_app (A : V) (s : D ⟶ A) (B : V) (g : A ⟶ B) :
    (stepMapEquivNatTrans D A s).app B g = s ≫ g := by
  simp [stepMapEquivNatTrans, coyonedaEquiv]

end SRFormal
