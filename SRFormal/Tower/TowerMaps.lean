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

/-! ### The tower map is the projection onto the first factor (P1 §2.4.3) -/

/-- Projection of `∏ (u ++ v) ≅ ∏ u × ∏ v` onto its first factor. -/
def projList (u v : List C) : clsList a (u ++ v) ⟶ clsList a u :=
  (clsMu a u v).inv ≫ CartesianMonoidalCategory.fst _ _

lemma projList_nil (u : List C) :
    projList a u [] = eqToHom (congrArg (clsList a) (List.append_nil u)) := by
  rw [← cancel_epi (clsMu a u []).hom, projList, Iso.hom_inv_id_assoc,
    ← CartesianMonoidalCategory.rightUnitor_hom, clsMu_right_unit]

lemma projList_assoc (u v w : List C) :
    projList a (u ++ v) w ≫ projList a u v =
      eqToHom (congrArg (clsList a) (List.append_assoc u v w)) ≫ projList a u (v ++ w) := by
  rw [← cancel_epi ((clsMu a u v).hom ▷ clsList a w ≫ (clsMu a (u ++ v) w).hom)]
  simp only [projList, Category.assoc, Iso.hom_inv_id_assoc]
  rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc ((clsMu a u v).hom ▷ clsList a w), ← Category.assoc,
    Category.assoc ((clsMu a u v).hom ▷ clsList a w), clsMu_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.associator_hom_fst]

lemma projList_congr {u u' : List C} (h : u = u') (v : List C) :
    projList a u v ≫ eqToHom (congrArg (clsList a) h) =
      eqToHom (congrArg (clsList a) (congrArg (· ++ v) h)) ≫ projList a u' v := by
  subst h; simp

lemma projList_congr_right (u : List C) {v v' : List C} (h : v = v') :
    projList a u v =
      eqToHom (congrArg (clsList a) (congrArg (u ++ ·) h)) ≫ projList a u v' := by
  subst h; simp

lemma projList_nil' (u : List C) {v : List C} (hv : v = []) :
    projList a u v =
      eqToHom (congrArg (clsList a) ((congrArg (u ++ ·) hv).trans (List.append_nil u))) := by
  subst hv; exact projList_nil a u

lemma word_zero_succ (l : ℕ) : word entry 0 (l + 1) = word entry 0 l ++ entry (l + 1) := by
  rw [word_trans entry (Nat.zero_le l) (Nat.le_succ l), word_succ]

lemma word_succ_right {k l : ℕ} (h : k ≤ l) : word entry k l ++ entry (l + 1) = word entry k (l + 1) := by
  rw [word_trans entry h (Nat.le_succ l), word_succ]

lemma towerStep_eq_projList (l : ℕ) :
    towerStep a entry l =
      (eqToHom (congrArg (clsList a) (word_zero_succ entry l)) :
        active a entry (l + 1) ⟶ clsList a (word entry 0 l ++ entry (l + 1))) ≫
        projList a (word entry 0 l) (entry (l + 1)) := by
  show ((eqToIso _).inv ≫ (clsMu a _ _).inv) ≫ _ = _
  erw [Category.assoc]
  rfl

/-- **The tower map is the product projection** (P1 §2.4.3). Under the identification
`active l = ∏ word(0,l) = ∏ (word(0,k) ++ word(k,l)) ≅ ∏ word(0,k) × ∏ word(k,l)`
(the comparison `μ`), the tower map `active l ⟶ active k` is the projection onto the first
factor. -/
theorem towerMap_eq_proj {k l : ℕ} (h : k ≤ l) :
    towerMap a entry h =
      (eqToHom (congrArg (clsList a) (word_trans entry (Nat.zero_le k) h)) :
        active a entry l ⟶ clsList a (word entry 0 k ++ word entry k l)) ≫
        (clsMu a (word entry 0 k) (word entry k l)).inv ≫ CartesianMonoidalCategory.fst _ _ := by
  change towerMap a entry h = eqToHom _ ≫ projList a (word entry 0 k) (word entry k l)
  induction l, h using Nat.le_induction with
  | base =>
    rw [towerMap_refl, projList_nil' a _ (word_self entry k)]
    refine Eq.trans ?_ (eqToHom_trans _ _).symm
    exact (eqToHom_refl _ _).symm
  | succ l hkl ih =>
    rw [towerMap_comp a entry hkl (Nat.le_succ l), towerMap_succ, ih, towerStep_eq_projList]
    erw [Category.assoc, ← Category.assoc (projList a _ _),
      projList_congr a (word_trans entry (Nat.zero_le k) hkl) (entry (l + 1)), Category.assoc,
      projList_assoc, projList_congr_right a _ (word_succ_right entry hkl)]
    refine (eqToHom_trans_assoc (C := V) _ _ _).trans ?_
    refine (eqToHom_trans_assoc (C := V) _ _ _).trans ?_
    exact eqToHom_trans_assoc (C := V) _ _ _

end SRFormal
