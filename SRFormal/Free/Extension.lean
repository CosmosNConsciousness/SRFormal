/-
# The extension of a pair `(X, e)` to a functor `Bord^dir_1 ⥤ C`

Given an object `X` and an endomorphism `e : X ⟶ X` of a symmetric monoidal category `C`,
we construct `Z : Bord^dir_1 ⥤ C` with

* `Z ⟨n⟩ = X^{⊗n}`;
* `Z (σ, k) = (e^{k₀} ⊗ ⋯ ⊗ e^{k_{n-1}}) ≫ P σ`, i.e. first run each path (apply `e` as many
  times as its length), then permute the factors.
-/
import SRFormal.Free.Tensor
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

end FreeSym

end SRFormal
