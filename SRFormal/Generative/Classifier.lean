/-
# B4. The classifier of a word (P1 eq. (laxator), Def 2.4; P4 Thm 8.1, first part)

`V` is cartesian monoidal (`⊗` is the categorical product) and `a : C → V` assigns an object to
each letter of the classifier alphabet. The classifier of a word `ω` is the product of `a` over
its letters. This defines a strong monoidal functor `Discrete (FreeMonoid C) ⥤ V` whose
comparison `μ_{ω₁,ω₂} : cls ω₁ ⊗ cls ω₂ ⟶ cls (ω₁ ω₂)` is an isomorphism.

On top of it: the classifier `active k` of the run `0 ≤ k`, compatible steps (a map from `D`
into `active k` for each `k`), and the validity interface (definition only).
-/
import SRFormal.Generative.Runs
import SRFormal.Generative.Step
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace SRFormal

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {C : Type*} (a : C → V)

/-- The product of `a` over the letters of a list: `[] ↦ 𝟙`, `c :: w ↦ a c ⊗ (product of w)`.
(In a cartesian monoidal category `⊗` is the categorical product and `𝟙` is terminal.)
Reducible, so that tactics identify `clsList a (c :: w)` with `a c ⊗ clsList a w`. -/
@[reducible] def clsList : List C → V
  | [] => 𝟙_ V
  | c :: w => a c ⊗ clsList w

@[simp] lemma clsList_nil : clsList a [] = 𝟙_ V := rfl
@[simp] lemma clsList_cons (c : C) (w : List C) : clsList a (c :: w) = a c ⊗ clsList a w := rfl

/-- The comparison `cls u ⊗ cls v ≅ cls (u ++ v)`. -/
def clsMu : (u v : List C) → (clsList a u ⊗ clsList a v ≅ clsList a (u ++ v))
  | [], v => λ_ (clsList a v)
  | c :: u, v => α_ (a c) (clsList a u) (clsList a v) ≪≫ whiskerLeftIso (a c) (clsMu u v)

lemma clsMu_nil (v : List C) : clsMu a [] v = λ_ (clsList a v) := rfl
lemma clsMu_cons_hom (c : C) (u v : List C) :
    (clsMu a (c :: u) v).hom =
      (α_ (a c) (clsList a u) (clsList a v)).hom ≫ a c ◁ (clsMu a u v).hom := rfl

lemma eqToHom_clsList_cons (c : C) {u v : List C} (h : c :: u = c :: v) (h' : u = v) :
    eqToHom (congrArg (clsList a) h) =
      (a c ◁ eqToHom (congrArg (clsList a) h') : clsList a (c :: u) ⟶ clsList a (c :: v)) := by
  subst h'; rw [eqToHom_refl, eqToHom_refl, whiskerLeft_id]

lemma clsMu_assoc : ∀ (u v w : List C),
    ((clsMu a u v).hom ▷ clsList a w) ≫ (clsMu a (u ++ v) w).hom ≫
        eqToHom (congrArg (clsList a) (List.append_assoc u v w)) =
      (α_ (clsList a u) (clsList a v) (clsList a w)).hom ≫
        (clsList a u ◁ (clsMu a v w).hom) ≫ (clsMu a u (v ++ w)).hom
  | [], v, w => by
    have : eqToHom (congrArg (clsList a) (List.append_assoc [] v w)) =
        𝟙 (clsList a (v ++ w)) := eqToHom_refl _ _
    show ((λ_ (clsList a v)).hom ▷ clsList a w) ≫ (clsMu a v w).hom ≫ _ =
      _ ≫ (𝟙_ V ◁ (clsMu a v w).hom) ≫ (λ_ (clsList a (v ++ w))).hom
    rw [this, Category.comp_id, leftUnitor_naturality]
    simp only [leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc]
  | c :: u, v, w => by
    rw [eqToHom_clsList_cons a c (List.append_assoc (c :: u) v w) (List.append_assoc u v w)]
    show _ ≫ (clsMu a (c :: (u ++ v)) w).hom ≫ _ = _
    rw [clsMu_cons_hom, clsMu_cons_hom, clsMu_cons_hom]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc]
    simp only [← whiskerLeft_comp]
    rw [clsMu_assoc u v w]
    monoidal

lemma clsMu_right_unit : ∀ w : List C,
    (ρ_ (clsList a w)).hom =
      (clsMu a w []).hom ≫ eqToHom (congrArg (clsList a) (List.append_nil w))
  | [] => by
    have : eqToHom (congrArg (clsList a) (List.append_nil ([] : List C))) = 𝟙 (𝟙_ V) :=
      eqToHom_refl _ _
    show (ρ_ (𝟙_ V)).hom =
      (λ_ (𝟙_ V)).hom ≫ eqToHom (congrArg (clsList a) (List.append_nil ([] : List C)))
    rw [this, Category.comp_id]
    exact unitors_equal.symm
  | c :: w => by
    rw [eqToHom_clsList_cons a c (List.append_nil (c :: w)) (List.append_nil w), clsMu_cons_hom,
      Category.assoc, ← whiskerLeft_comp, ← clsMu_right_unit w, rightUnitor_tensor_hom]

/-- The classifier functor `Discrete (FreeMonoid C) ⥤ V`, `ω ↦ ∏_{c ∈ ω} a c`. -/
def cls : Discrete (FreeMonoid C) ⥤ V :=
  Discrete.functor (fun ω => clsList a (FreeMonoid.toList ω))

@[simp] lemma cls_obj (ω : FreeMonoid C) : (cls a).obj ⟨ω⟩ = clsList a ω.toList := rfl

lemma cls_map {ω₁ ω₂ : Discrete (FreeMonoid C)} (φ : ω₁ ⟶ ω₂) :
    (cls a).map φ = eqToHom (congrArg (fun ω => clsList a (FreeMonoid.toList ω))
      (congrArg Discrete.as (Discrete.ext (Discrete.eq_of_hom φ)))) := by
  obtain ⟨ω₁⟩ := ω₁
  obtain ⟨ω₂⟩ := ω₂
  obtain rfl : ω₁ = ω₂ := Discrete.eq_of_hom φ
  rw [Subsingleton.elim φ (𝟙 _), CategoryTheory.Functor.map_id]
  exact (eqToHom_refl _ _).symm

/-- The strong monoidal structure on `cls`. -/
def cls.coreMonoidal : (cls a).CoreMonoidal where
  εIso := Iso.refl _
  μIso ω₁ ω₂ := clsMu a ω₁.as.toList ω₂.as.toList
  μIso_hom_natural_left {ω ω'} φ ω₂ := by
    obtain rfl : ω = ω' := Discrete.ext (Discrete.eq_of_hom φ)
    rw [Subsingleton.elim φ (𝟙 _)]
    simp
  μIso_hom_natural_right {ω ω'} ω₁ φ := by
    obtain rfl : ω = ω' := Discrete.ext (Discrete.eq_of_hom φ)
    rw [Subsingleton.elim φ (𝟙 _)]
    simp
  associativity ω₁ ω₂ ω₃ := by
    rw [cls_map]
    exact clsMu_assoc a ω₁.as.toList ω₂.as.toList ω₃.as.toList
  left_unitality ω := by
    rw [cls_map]
    show (λ_ (clsList a ω.as.toList)).hom =
      (𝟙 (𝟙_ V) ▷ clsList a ω.as.toList) ≫ (λ_ (clsList a ω.as.toList)).hom ≫ eqToHom _
    rw [eqToHom_refl, Category.comp_id, id_whiskerRight, Category.id_comp]
  right_unitality ω := by
    rw [cls_map]
    show (ρ_ (clsList a ω.as.toList)).hom =
      (clsList a ω.as.toList ◁ 𝟙 (𝟙_ V)) ≫ (clsMu a ω.as.toList []).hom ≫ eqToHom _
    rw [whiskerLeft_id, Category.id_comp]
    exact clsMu_right_unit a ω.as.toList

instance cls.monoidal : (cls a).Monoidal := (cls.coreMonoidal a).toMonoidal

lemma cls_μ (ω₁ ω₂ : Discrete (FreeMonoid C)) :
    μ (cls a) ω₁ ω₂ = (clsMu a ω₁.as.toList ω₂.as.toList).hom := rfl

/-- **The laxator is an isomorphism** (P1 Def 2.4; P4 Thm 8.1, first part, on classifier
words): the classifier of a concatenated word is the product of the classifiers. -/
theorem cls_μ_isIso (ω₁ ω₂ : Discrete (FreeMonoid C)) : IsIso (μ (cls a) ω₁ ω₂) := by
  rw [cls_μ]; exact Iso.isIso_hom _

/-! ### The active classifier, compatibility, validity -/

variable (entry : ℕ → List C)

/-- The classifier active at step `k`: the classifier of the index of the run `0 ≤ k`. -/
def active (k : ℕ) : V :=
  (cls a).obj ⟨runIndex entry (homOfLE (Nat.zero_le k))⟩

lemma active_eq (k : ℕ) : active a entry k = clsList a (word entry 0 k) := rfl

/-- The classifier at step `k + 1` is the product of the classifier at step `k` and the
classifiers entering at step `k + 1`. -/
def activeSuccIso (k : ℕ) :
    active a entry k ⊗ clsList a (entry (k + 1)) ≅ active a entry (k + 1) :=
  clsMu a (word entry 0 k) (entry (k + 1)) ≪≫ eqToIso (by
    rw [active_eq, word_trans entry (Nat.zero_le k) (Nat.le_succ k), word_succ])

/-- **Compatible steps**: the input chooses, at each step `k`, one map from `D` into the
classifier `active k` in force at that step. -/
def CompatibleSteps (D : V) : Type v := ∀ k, D ⟶ active a entry k

variable {a entry}

/-- Compatible steps are in particular a step specification (each step lands in `active k`). -/
def CompatibleSteps.toStepSpec {D : V} (s : CompatibleSteps a entry D) : StepSpec D :=
  fun k => ⟨active a entry k, s k⟩

@[simp] lemma CompatibleSteps.toStepSpec_fst {D : V} (s : CompatibleSteps a entry D) (k : ℕ) :
    (s.toStepSpec k).1 = active a entry k := rfl

@[simp] lemma CompatibleSteps.toStepSpec_snd {D : V} (s : CompatibleSteps a entry D) (k : ℕ) :
    (s.toStepSpec k).2 = s k := rfl

/-- A step specification together with isomorphisms `(step k).1 ≅ active k` gives compatible
steps: compose each step map with the isomorphism. -/
def StepSpec.toCompatibleSteps {D : V} (step : StepSpec D)
    (e : ∀ k, (step k).1 ≅ active a entry k) : CompatibleSteps a entry D :=
  fun k => (step k).2 ≫ (e k).hom

/-- Going from compatible steps to a step specification and back (with identity isomorphisms)
recovers the compatible steps. -/
@[simp] lemma CompatibleSteps.toStepSpec_toCompatibleSteps {D : V}
    (s : CompatibleSteps a entry D) :
    s.toStepSpec.toCompatibleSteps (fun _ => Iso.refl _) = s := by
  funext k
  simp [StepSpec.toCompatibleSteps]

variable (a entry)

/-- **Validity interface** (definition only): an obstruction at step `k` forces an entry at
step `k + 1`. Entries may also be silent: an entry is allowed without an obstruction. The
obstruction itself is not computed here. -/
def Valid (obstructed : ℕ → Prop) : Prop :=
  ∀ k, obstructed k → entry (k + 1) ≠ []

end SRFormal
