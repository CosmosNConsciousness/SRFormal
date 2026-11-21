/-
# The extension of a pair `(X, e)` to a functor `Bord^dir_1 ⥤ C`

Given an object `X` and an endomorphism `e : X ⟶ X` of a symmetric monoidal category `C`,
we construct `Z : Bord^dir_1 ⥤ C` with

* `Z ⟨n⟩ = X^{⊗n}`;
* `Z (σ, k) = (e^{k₀} ⊗ ⋯ ⊗ e^{k_{n-1}}) ≫ P σ`, i.e. first run each path (apply `e` as many
  times as its length), then permute the factors.
-/
import SRFormal.Free.Block
import SRFormal.Free.BraidedAux
import Mathlib.Tactic.FinCases
import SRFormal.Bord.Theorems

universe v u

namespace SRFormal

namespace FreeSym

open CategoryTheory MonoidalCategory PermFin Equiv BordDir

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

set_option linter.unusedSectionVars false

section epow

variable {X : C} (e : X ⟶ X)

/-- `e^k`, the `k`-fold composite of `e`. -/
def epow : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | k + 1 => epow k ≫ e

@[simp] lemma epow_zero : epow e 0 = 𝟙 X := rfl
lemma epow_succ (k : ℕ) : epow e (k + 1) = epow e k ≫ e := rfl
@[simp] lemma epow_one : epow e 1 = e := by simp [epow]

lemma epow_add (a : ℕ) : ∀ b, epow e (a + b) = epow e a ≫ epow e b
  | 0 => by simp
  | b + 1 => by rw [← Nat.add_assoc, epow_succ, epow_add a b, epow_succ, Category.assoc]

lemma epow_eq_pow (k : ℕ) : epow e k = (End.of e ^ k).asHom := by
  induction k with
  | zero => rfl
  | succ k ih => rw [epow_succ, ih, pow_succ', End.mul_asHom]

end epow

variable (X : C)

/-- `n = m` whenever there is a bijection `Fin m ≃ Fin n`. -/
lemma n_eq {m n : ℕ} (σ : Fin m ≃ Fin n) : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩

/-- The permutation action, extended to bijections `Fin m ≃ Fin n` (which force `m = n`). -/
def Pc {m n : ℕ} (σ : Fin m ≃ Fin n) : T X m ⟶ T X n :=
  P X m (σ.trans (finCongr (n_eq σ).symm)) ≫ eqToHom (congrArg (T X) (n_eq σ))

@[simp] lemma Pc_perm {n : ℕ} (σ : Perm (Fin n)) : Pc X σ = P X n σ := by
  simp [Pc]

lemma Pc_trans {a b c : ℕ} (σ : Fin a ≃ Fin b) (τ : Fin b ≃ Fin c) :
    Pc X (σ.trans τ) = Pc X σ ≫ Pc X τ := by
  obtain rfl := n_eq σ
  obtain rfl := n_eq τ
  simp [P_trans]

lemma Pc_refl (n : ℕ) : Pc X (Equiv.refl (Fin n)) = 𝟙 _ := by simp

lemma Pc_finCongr {m n : ℕ} (h : m = n) : Pc X (finCongr h) = eqToHom (congrArg (T X) h) := by
  subst h; simp

variable {X} in
lemma Pc_natural {Y : C} {m n : ℕ} (σ : Fin m ≃ Fin n) (h : Fin n → (X ⟶ Y)) :
    Pc X σ ≫ Hf n h = Hf m (fun k => h (σ k)) ≫ Pc Y σ := by
  obtain rfl := n_eq σ
  simp [P_natural]

variable {X}

/-- Run each path: `E e l = e^{l 0} ⊗ ⋯ ⊗ e^{l (n-1)}`. -/
def E (e : X ⟶ X) {n : ℕ} (l : Fin n → ℕ) : T X n ⟶ T X n := Hf n (fun i => epow e (l i))

@[simp] lemma E_zero (e : X ⟶ X) (n : ℕ) : E e (0 : Fin n → ℕ) = 𝟙 _ := by
  simp [E]

@[reassoc]
lemma E_comp (e : X ⟶ X) {n : ℕ} (l l' : Fin n → ℕ) :
    E e l ≫ E e l' = E e (l + l') := by
  simp [E, Hf_comp, epow_add]

lemma Pc_E (e : X ⟶ X) {m n : ℕ} (σ : Fin m ≃ Fin n) (l : Fin n → ℕ) :
    Pc X σ ≫ E e l = E e (fun k => l (σ k)) ≫ Pc X σ :=
  Pc_natural σ _

variable (X)

/-- The functor `Z_{X,e} : Bord^dir_1 ⥤ C` on objects and morphisms. -/
def Zfun (e : X ⟶ X) : BordDir ⥤ C where
  obj A := T X A.n
  map φ := E e (len φ) ≫ Pc X (perm φ)
  map_id A := by simp
  map_comp φ ψ := by
    simp only [perm_comp, len_comp, Pc_trans, Category.assoc]
    rw [← Category.assoc (Pc X (perm φ)), Pc_E, Category.assoc, E_comp_assoc]
    rfl

@[simp] lemma Zfun_obj (e : X ⟶ X) (A : BordDir) : (Zfun X e).obj A = T X A.n := rfl
lemma Zfun_map (e : X ⟶ X) {A B : BordDir} (φ : A ⟶ B) :
    (Zfun X e).map φ = E e (len φ) ≫ Pc X (perm φ) := rfl

/-- `Z(f) = 𝟙 ⊗ e` on `Z(x) = 𝟙 ⊗ X`. -/
lemma Zfun_map_f (e : X ⟶ X) : (Zfun X e).map f = 𝟙_ C ◁ e := by
  rw [Zfun_map]
  have : perm f = Equiv.refl (Fin 1) := rfl
  rw [this, Pc_refl, Category.comp_id]
  simp [E, Hf_succ, f, id_tensorHom]

/-! ### The monoidal structure on `Zfun` -/

lemma Zfun_map_castIso_hom (e : X ⟶ X) {A B : BordDir} (h : A.n = B.n) :
    (Zfun X e).map (castIso h).hom = eqToHom (congrArg (T X) h) := by
  rw [Zfun_map, perm_castIso_hom, len_castIso_hom, E_zero, Pc_finCongr, Category.id_comp]

lemma eqToHom_T_succ {a b : ℕ} (h : a + 1 = b + 1) (h' : a = b) :
    eqToHom (congrArg (T X) h) =
      (eqToHom (congrArg (T X) h') ▷ X : T X (a + 1) ⟶ T X (b + 1)) := by
  subst h'; simp

lemma μ_E (e : X ⟶ X) {m n : ℕ} (l : Fin m → ℕ) (l' : Fin n → ℕ) :
    (μ X m n).hom ≫ E e (Fin.append l l') = (E e l ⊗ₘ E e l') ≫ (μ X m n).hom := by
  rw [E, Hf_block]
  simp only [Fin.append_left, Fin.append_right]
  rfl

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

/-- The strong monoidal structure on `Zfun X e`. -/
def coreMonoidal (e : X ⟶ X) : (Zfun X e).CoreMonoidal where
  εIso := Iso.refl _
  μIso A B := μ X A.n B.n
  μIso_hom_natural_left {A A'} φ B := by
    obtain ⟨m⟩ := A
    obtain ⟨m'⟩ := A'
    obtain rfl : m = m' := n_eq_of_hom φ
    simp only [Zfun_map, Zfun_obj, perm_whiskerRight, len_whiskerRight, Pc_perm]
    show _ = (μ X m B.n).hom ≫ E e (Fin.append (len φ) 0) ≫
      P X (m + B.n) (blockSum (perm φ) (Equiv.refl (Fin B.n)))
    rw [← Category.assoc, μ_E, E_zero, tensorHom_id, Category.assoc, P_block_right,
      comp_whiskerRight, Category.assoc]
  μIso_hom_natural_right {B B'} A ψ := by
    obtain ⟨n⟩ := B
    obtain ⟨n'⟩ := B'
    obtain rfl : n = n' := n_eq_of_hom ψ
    simp only [Zfun_map, Zfun_obj, perm_whiskerLeft, len_whiskerLeft, Pc_perm]
    show _ = (μ X A.n n).hom ≫ E e (Fin.append 0 (len ψ)) ≫
      P X (A.n + n) (blockSum (Equiv.refl (Fin A.n)) (perm ψ))
    rw [← Category.assoc, μ_E, E_zero, id_tensorHom, Category.assoc, P_block_left,
      whiskerLeft_comp, Category.assoc]
  associativity A B C := by
    rw [associator_hom, Zfun_map_castIso_hom]
    exact μ_assoc X A.n B.n C.n
  left_unitality A := by
    rw [leftUnitor_hom, Zfun_map_castIso_hom]
    show (λ_ (T X A.n)).hom = (𝟙 (𝟙_ C) ▷ T X A.n) ≫ (μ X 0 A.n).hom ≫
      eqToHom (congrArg (T X) (Nat.zero_add A.n))
    rw [id_whiskerRight, Category.id_comp]
    exact μ_left_unit X A.n
  right_unitality A := by
    rw [rightUnitor_hom, Zfun_map_castIso_hom]
    have : eqToHom (congrArg (T X) (Nat.add_zero A.n)) = 𝟙 (T X A.n) := eqToHom_refl _ _
    show (ρ_ (T X A.n)).hom = (T X A.n ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ (T X A.n)).hom ≫
      eqToHom (congrArg (T X) (Nat.add_zero A.n))
    rw [this, whiskerLeft_id, Category.id_comp, Category.comp_id]

instance monoidal (e : X ⟶ X) : (Zfun X e).Monoidal := (coreMonoidal X e).toMonoidal

lemma Zfun_μ (e : X ⟶ X) (A B : BordDir) :
    Functor.LaxMonoidal.μ (Zfun X e) A B = (μ X A.n B.n).hom := rfl

lemma Zfun_δ (e : X ⟶ X) (A B : BordDir) :
    Functor.OplaxMonoidal.δ (Zfun X e) A B = (μ X A.n B.n).inv := rfl

lemma Zfun_ε (e : X ⟶ X) : Functor.LaxMonoidal.ε (Zfun X e) = 𝟙 (𝟙_ C) := rfl

lemma blockSwap_one_one : (blockSwap 1 1 : Perm (Fin 2)) = sw 1 0 := by
  ext k : 1; fin_cases k <;> rfl

/-- `Z` preserves the symmetry of `x ⊗ x`. -/
lemma braidOK_x_x (e : X ⟶ X) : BraidOK (Zfun X e) x x := by
  unfold BraidOK
  rw [Zfun_δ, Zfun_μ]
  show E e 0 ≫ Pc X (blockSwap 1 1) = (μ X 1 1).inv ≫ (β_ (T X 1) (T X 1)).hom ≫ (μ X 1 1).hom
  rw [E_zero, Category.id_comp, Pc_perm, blockSwap_one_one, P_sw]
  have hb : (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).hom =
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) ≫ (β_ X X).hom ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  show S X 1 (Fin.last 0) = (μ X 1 1).inv ≫ (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).hom ≫ (μ X 1 1).hom
  rw [S_last, hb]
  simp only [L, μ_succ_hom, μ_succ_inv, μ_zero, T]
  monoidal

lemma braidOK_all (e : X ⟶ X) (A B : BordDir) : BraidOK (Zfun X e) A B := by
  have hx : ∀ m : ℕ, BraidOK (Zfun X e) ⟨m⟩ x := by
    intro m
    induction m with
    | zero => exact braidOK_unit_left (Zfun X e) x
    | succ k ih => exact braidOK_tensor_left (Zfun X e) ih (braidOK_x_x X e)
  obtain ⟨n⟩ := B
  induction n with
  | zero => exact braidOK_unit_right (Zfun X e) A
  | succ k ih =>
    obtain ⟨m⟩ := A
    exact braidOK_tensor_right (Zfun X e) ih (hx m)

instance braided (e : X ⟶ X) : (Zfun X e).Braided :=
  { (inferInstance : (Zfun X e).Monoidal) with
    braided := fun A B => (braidOK_iff (Zfun X e) A B).mp (braidOK_all X e A B) }

end FreeSym

end SRFormal
