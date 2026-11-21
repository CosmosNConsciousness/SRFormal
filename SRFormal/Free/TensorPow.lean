/-
# Tensor powers `X^{⊗n}` in a monoidal category

`T X n = X^{⊗n}` (`T X 0 = 𝟙`, `T X (n+1) = T X n ⊗ X`) and the comparison isomorphisms
`μ X m n : X^{⊗m} ⊗ X^{⊗n} ≅ X^{⊗(m+n)}`, with their associativity and unitality.
Only a monoidal structure is assumed (no braiding).
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace SRFormal

namespace FreeSym

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor powers: `T X 0 = 𝟙`, `T X (n+1) = T X n ⊗ X`.
(Reducible, so that `T X (n+1)` and `T X n ⊗ X` are identified by all tactics.) -/
@[reducible] def T (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => T X n ⊗ X

@[simp] lemma T_zero (X : C) : T X 0 = 𝟙_ C := rfl
@[simp] lemma T_succ (X : C) (n : ℕ) : T X (n + 1) = T X n ⊗ X := rfl

variable (X : C)

/-- The comparison isomorphism `μ m n : T X m ⊗ T X n ≅ T X (m + n)`. -/
def μ (m : ℕ) : (n : ℕ) → (T X m ⊗ T X n ≅ T X (m + n))
  | 0 => ρ_ (T X m)
  | n + 1 => (α_ (T X m) (T X n) X).symm ≪≫ whiskerRightIso (μ m n) X

lemma μ_zero (m : ℕ) : μ X m 0 = ρ_ (T X m) := rfl

lemma μ_succ_hom (m n : ℕ) :
    (μ X m (n + 1)).hom = (α_ (T X m) (T X n) X).inv ≫ ((μ X m n).hom ▷ X) := rfl

lemma μ_succ_inv (m n : ℕ) :
    (μ X m (n + 1)).inv = ((μ X m n).inv ▷ X) ≫ (α_ (T X m) (T X n) X).hom := rfl

lemma eqToHom_T_succ {a b : ℕ} (h : a + 1 = b + 1) (h' : a = b) :
    eqToHom (congrArg (T X) h) =
      (eqToHom (congrArg (T X) h') ▷ X : T X (a + 1) ⟶ T X (b + 1)) := by
  subst h'; simp

/-- Associativity of `μ`. -/
lemma μ_assoc (m n : ℕ) : ∀ p : ℕ,
    ((μ X m n).hom ▷ T X p) ≫ (μ X (m + n) p).hom ≫ eqToHom (congrArg (T X) (Nat.add_assoc m n p))
      = (α_ (T X m) (T X n) (T X p)).hom ≫ (T X m ◁ (μ X n p).hom) ≫ (μ X m (n + p)).hom
  | 0 => by
    have : eqToHom (congrArg (T X) (Nat.add_assoc m n 0)) = 𝟙 (T X (m + n)) := eqToHom_refl _ _
    show ((μ X m n).hom ▷ 𝟙_ C) ≫ (ρ_ (T X (m + n))).hom ≫
        eqToHom (congrArg (T X) (Nat.add_assoc m n 0)) =
      (α_ (T X m) (T X n) (𝟙_ C)).hom ≫ (T X m ◁ (ρ_ (T X n)).hom) ≫ (μ X m n).hom
    rw [this, Category.comp_id, ← Category.assoc, ← rightUnitor_tensor_hom]
    exact rightUnitor_naturality _
  | p + 1 => by
    have : eqToHom (congrArg (T X) (Nat.add_assoc m n (p + 1))) =
        eqToHom (congrArg (T X) (Nat.add_assoc m n p)) ▷ X :=
      eqToHom_T_succ X (a := m + n + p) (b := m + (n + p)) (Nat.add_assoc m n (p + 1)) (Nat.add_assoc m n p)
    rw [this]
    show _ = _ ≫ _ ≫ (μ X m (n + p + 1)).hom
    rw [μ_succ_hom X (m + n) p, μ_succ_hom X n p, μ_succ_hom X m (n + p)]
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc]
    simp only [← comp_whiskerRight]
    rw [μ_assoc m n p]
    monoidal

/-- Left unitality of `μ`. -/
lemma μ_left_unit : ∀ n : ℕ,
    (λ_ (T X n)).hom = (μ X 0 n).hom ≫ eqToHom (congrArg (T X) (Nat.zero_add n))
  | 0 => by
    have : eqToHom (congrArg (T X) (Nat.zero_add 0)) = 𝟙 (T X 0) := eqToHom_refl _ _
    rw [this, Category.comp_id, μ_zero]
    exact unitors_equal
  | n + 1 => by
    have : eqToHom (congrArg (T X) (Nat.zero_add (n + 1))) =
        eqToHom (congrArg (T X) (Nat.zero_add n)) ▷ X :=
      eqToHom_T_succ X (a := 0 + n) (b := n) (Nat.zero_add (n + 1)) (Nat.zero_add n)
    rw [this, μ_succ_hom, leftUnitor_tensor_hom, μ_left_unit n, comp_whiskerRight,
      Category.assoc]

end FreeSym

end SRFormal
