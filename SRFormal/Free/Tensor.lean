/-
# Permutations acting on tensor powers in a symmetric monoidal category

For an object `X` of a symmetric monoidal category `C` we define the tensor powers
`T n = X^{⊗n}` (`T 0 = 𝟙`, `T (n+1) = T n ⊗ X`) and, for every permutation `σ` of
`Fin n`, a morphism `P n σ : T n ⟶ T n` which moves the factor in position `i` to position
`σ i`. We prove that `P` turns composition of permutations into composition of morphisms,
and that it is natural with respect to families of morphisms applied factorwise.

This is the coherence statement for symmetric monoidal categories needed for Theorem 4.
-/
import SRFormal.Free.PermFin
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u

namespace SRFormal

namespace FreeSym

open CategoryTheory MonoidalCategory PermFin Equiv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

set_option linter.unusedSectionVars false

/-- Tensor powers: `T X 0 = 𝟙`, `T X (n+1) = T X n ⊗ X`.
(Reducible, so that `T X (n+1)` and `T X n ⊗ X` are identified by all tactics.) -/
@[reducible] def T (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => T X n ⊗ X

@[simp] lemma T_zero (X : C) : T X 0 = 𝟙_ C := rfl
@[simp] lemma T_succ (X : C) (n : ℕ) : T X (n + 1) = T X n ⊗ X := rfl

variable (X : C)

/-- Swap the last two factors of `T X (n+2) = (T X n ⊗ X) ⊗ X`. -/
def L (n : ℕ) : T X (n + 2) ⟶ T X (n + 2) :=
  (α_ (T X n) X X).hom ≫ T X n ◁ (β_ X X).hom ≫ (α_ (T X n) X X).inv

@[reassoc (attr := simp)]
lemma L_L (n : ℕ) : L X n ≫ L X n = 𝟙 _ := by
  simp [L, ← whiskerLeft_comp_assoc]

/-- `L` commutes with anything acting on the first `n` factors. -/
@[reassoc]
lemma L_comm (n : ℕ) (g : T X n ⟶ T X n) :
    (g ▷ X ▷ X) ≫ L X n = L X n ≫ (g ▷ X ▷ X) := by
  simp only [L, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The braid relation for adjacent swaps (Yang–Baxter). -/
@[reassoc]
lemma L_braid (k : ℕ) :
    L X (k + 1) ≫ (L X k ▷ X) ≫ L X (k + 1) = (L X k ▷ X) ≫ L X (k + 1) ≫ (L X k ▷ X) := by
  have e1 : L X (k + 1) ≫ (L X k ▷ X) ≫ L X (k + 1) =
      𝟙 (((T X k ⊗ X) ⊗ X) ⊗ X) ⊗≫ T X k ◁ (X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
        (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom) ⊗≫
        𝟙 (((T X k ⊗ X) ⊗ X) ⊗ X) := by
    simp only [L]; monoidal
  have e2 : (L X k ▷ X) ≫ L X (k + 1) ≫ (L X k ▷ X) =
      𝟙 (((T X k ⊗ X) ⊗ X) ⊗ X) ⊗≫ T X k ◁ ((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫
        (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫
        (α_ X X X).hom) ⊗≫ 𝟙 (((T X k ⊗ X) ⊗ X) ⊗ X) := by
    simp only [L]; monoidal
  rw [e1, e2, BraidedCategory.yang_baxter]

/-- The adjacent swap of the factors in positions `i` and `i+1` of `T X (n+1)`. -/
def S : (n : ℕ) → Fin n → (T X (n + 1) ⟶ T X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases (L X n) (fun i' => S n i' ▷ X) i

@[simp] lemma S_last (n : ℕ) : S X (n + 1) (Fin.last n) = L X n := by
  rw [S, Fin.lastCases_last]

@[simp] lemma S_castSucc (n : ℕ) (i : Fin n) :
    S X (n + 1) (Fin.castSucc i) = S X n i ▷ X := by
  rw [S, Fin.lastCases_castSucc]

/-- `Cyc n j` moves the last factor of `T X (n+1)` to position `j`. -/
def Cyc : (n : ℕ) → Fin (n + 1) → (T X (n + 1) ⟶ T X (n + 1))
  | 0, _ => 𝟙 _
  | n + 1, j => Fin.lastCases (𝟙 _) (fun j' => L X n ≫ (Cyc n j' ▷ X)) j

@[simp] lemma Cyc_last (n : ℕ) : Cyc X n (Fin.last n) = 𝟙 _ := by
  cases n with
  | zero => rfl
  | succ n => rw [Cyc, Fin.lastCases_last]

@[simp] lemma Cyc_castSucc (n : ℕ) (j : Fin (n + 1)) :
    Cyc X (n + 1) (Fin.castSucc j) = L X n ≫ (Cyc X n j ▷ X) := by
  rw [Cyc, Fin.lastCases_castSucc]

/-- Relation (b): `Cyc (castSucc i) ≫ S i = Cyc (succ i)`. -/
lemma Cyc_S_b : ∀ (m : ℕ) (i : Fin (m + 1)),
    Cyc X (m + 1) (Fin.castSucc i) ≫ S X (m + 1) i = Cyc X (m + 1) i.succ
  | m, i => by
    induction i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast i' =>
      cases m with
      | zero => exact i'.elim0
      | succ k =>
        rw [Cyc_castSucc, S_castSucc, Category.assoc, ← comp_whiskerRight, Cyc_S_b k i',
          Fin.succ_castSucc, Cyc_castSucc]

/-- Relation (c): `Cyc (succ i) ≫ S i = Cyc (castSucc i)`. -/
lemma Cyc_S_c : ∀ (m : ℕ) (i : Fin (m + 1)),
    Cyc X (m + 1) i.succ ≫ S X (m + 1) i = Cyc X (m + 1) (Fin.castSucc i)
  | m, i => by
    induction i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast i' =>
      cases m with
      | zero => exact i'.elim0
      | succ k =>
        rw [Fin.succ_castSucc, Cyc_castSucc, S_castSucc, Category.assoc, ← comp_whiskerRight,
          Cyc_S_c k i', Cyc_castSucc X (k + 1) (Fin.castSucc i')]

/-- Relation (a): if `i + 1 < j`, then `Cyc j ≫ S (castSucc i) = (S i ▷ X) ≫ Cyc j`. -/
lemma Cyc_S_a : ∀ (m : ℕ) (i : Fin m) (j : Fin (m + 2)), i.val + 1 < j.val →
    Cyc X (m + 1) j ≫ S X (m + 1) (Fin.castSucc i) = (S X m i ▷ X) ≫ Cyc X (m + 1) j
  | 0, i, _, _ => i.elim0
  | k + 1, i, j, h => by
    induction j using Fin.lastCases with
    | last => simp
    | cast j' =>
      simp only [Fin.val_castSucc] at h
      induction i using Fin.lastCases with
      | last => have := j'.isLt; simp at h; omega
      | cast i'' =>
        simp only [Fin.val_castSucc] at h
        rw [Cyc_castSucc X (k + 1) j', S_castSucc X (k + 1) (Fin.castSucc i''), Category.assoc,
          ← comp_whiskerRight, Cyc_S_a k i'' j' h, comp_whiskerRight, ← Category.assoc,
          ← L_comm, Category.assoc, S_castSucc X k i'']

/-- Relation (d): if `j < i + 1`, then `Cyc j ≫ S (succ i) = (S i ▷ X) ≫ Cyc j`. -/
lemma Cyc_S_d : ∀ (m : ℕ) (i : Fin m) (j : Fin (m + 2)), j.val < i.val + 1 →
    Cyc X (m + 1) j ≫ S X (m + 1) i.succ = (S X m i ▷ X) ≫ Cyc X (m + 1) j
  | 0, i, _, _ => i.elim0
  | k + 1, i, j, h => by
    induction j using Fin.lastCases with
    | last => have := i.isLt; simp at h; omega
    | cast j' =>
      simp only [Fin.val_castSucc] at h
      induction i using Fin.lastCases with
      | last =>
        induction j' using Fin.lastCases with
        | last => simp at h
        | cast j'' =>
          rw [Fin.succ_last, S_last, S_last, Cyc_castSucc, Cyc_castSucc]
          simp only [comp_whiskerRight, Category.assoc]
          rw [L_comm, L_braid_assoc]
      | cast i₀ =>
        simp only [Fin.val_castSucc] at h
        rw [Cyc_castSucc, Fin.succ_castSucc, S_castSucc, Category.assoc, ← comp_whiskerRight,
          Cyc_S_d k i₀ j' h, comp_whiskerRight, S_castSucc, ← Category.assoc, ← L_comm,
          Category.assoc]

/-- The action of a permutation: `P n σ : T X n ⟶ T X n` moves factor `i` to position `σ i`. -/
def P : (n : ℕ) → Perm (Fin n) → (T X n ⟶ T X n)
  | 0, _ => 𝟙 _
  | n + 1, σ => (P n (tau σ) ▷ X) ≫ Cyc X n (σ (Fin.last n))

lemma P_succ (n : ℕ) (σ : Perm (Fin (n + 1))) :
    P X (n + 1) σ = (P X n (tau σ) ▷ X) ≫ Cyc X n (σ (Fin.last n)) := rfl

@[simp] lemma P_ext_trans_cyc (n : ℕ) (ρ : Perm (Fin n)) (j : Fin (n + 1)) :
    P X (n + 1) ((ext ρ).trans (cyc j)) = (P X n ρ ▷ X) ≫ Cyc X n j := by
  rw [P_succ, tau_ext_trans_cyc, ext_trans_cyc_last]

@[simp] lemma P_ext (n : ℕ) (ρ : Perm (Fin n)) : P X (n + 1) (ext ρ) = P X n ρ ▷ X := by
  have := P_ext_trans_cyc X n ρ (Fin.last n)
  rwa [cyc_last, Equiv.trans_refl, Cyc_last, Category.comp_id] at this

@[simp] lemma P_refl : ∀ n : ℕ, P X n (Equiv.refl _) = 𝟙 _
  | 0 => rfl
  | n + 1 => by
    have := P_ext X n (Equiv.refl _)
    rwa [ext_refl, P_refl n, id_whiskerRight] at this

/-- The right-action property: `P (σ ; (i, i+1)) = P σ ≫ S i`. -/
lemma P_trans_sw : ∀ (n : ℕ) (σ : Perm (Fin (n + 1))) (i : Fin n),
    P X (n + 1) (σ.trans (sw n i)) = P X (n + 1) σ ≫ S X n i
  | 0, _, i => i.elim0
  | m + 1, σ, i => by
    rw [decomp σ]
    set ρ := tau σ
    set j := σ (Fin.last (m + 1))
    rw [Equiv.trans_assoc, P_ext_trans_cyc, Category.assoc]
    rcases lt_trichotomy (i.val + 1) j.val with h | h | h
    · -- case (a)
      induction i using Fin.lastCases with
      | last => have := j.isLt; simp at h; omega
      | cast i' =>
        simp only [Fin.val_castSucc] at h
        rw [cyc_sw_a i' j h, ← Equiv.trans_assoc, ← ext_trans, P_ext_trans_cyc,
          P_trans_sw m ρ i', comp_whiskerRight, Category.assoc, Cyc_S_a X m i' j h]
    · -- case (c): `j = succ i`
      have hj : j = i.succ := Fin.ext (by simp [← h])
      rw [hj, cyc_sw_c, P_ext_trans_cyc, Cyc_S_c]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · -- case (d)
        cases i using Fin.cases with
        | zero => simp at h'
        | succ i'' =>
          simp only [Fin.val_succ] at h'
          rw [cyc_sw_d i'' j h', ← Equiv.trans_assoc, ← ext_trans, P_ext_trans_cyc,
            P_trans_sw m ρ i'', comp_whiskerRight, Category.assoc, Cyc_S_d X m i'' j h']
      · -- case (b): `j = castSucc i`
        have hj : j = Fin.castSucc i := Fin.ext (by simp [h'])
        rw [hj, cyc_sw_b, P_ext_trans_cyc, Cyc_S_b]

@[simp] lemma P_sw (n : ℕ) (i : Fin n) : P X (n + 1) (sw n i) = S X n i := by
  have := P_trans_sw X n (Equiv.refl _) i
  rwa [Equiv.refl_trans, P_refl, Category.id_comp] at this

/-- `P` turns composition of permutations into composition of morphisms. -/
lemma P_trans : ∀ (n : ℕ) (σ τ : Perm (Fin n)), P X n (σ.trans τ) = P X n σ ≫ P X n τ
  | 0, _, _ => by simp [P]
  | n + 1, σ, τ => by
    have hτ : τ ∈ Submonoid.closure (Set.range (fun i : Fin n => sw n i)) := by
      rw [mclosure_sw]; trivial
    induction hτ using Submonoid.closure_induction generalizing σ with
    | mem τ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      rw [P_trans_sw, P_sw]
    | one =>
      rw [Perm.one_def, Equiv.trans_refl, P_refl, Category.comp_id]
    | mul a b _ _ ha hb =>
      rw [Perm.mul_def, ← Equiv.trans_assoc, ha, hb, ha b, Category.assoc]

/-! ### Naturality with respect to factorwise families of morphisms -/

variable {X} {Y Z : C}

/-- Apply a family `h i : X ⟶ Y` factorwise: `Hf n h : T X n ⟶ T Y n`. -/
def Hf : (n : ℕ) → (Fin n → (X ⟶ Y)) → (T X n ⟶ T Y n)
  | 0, _ => 𝟙 _
  | n + 1, h => Hf n (fun i => h (Fin.castSucc i)) ⊗ₘ h (Fin.last n)

lemma Hf_succ (n : ℕ) (h : Fin (n + 1) → (X ⟶ Y)) :
    Hf (n + 1) h = Hf n (fun i => h (Fin.castSucc i)) ⊗ₘ h (Fin.last n) := rfl

@[simp] lemma Hf_zero (h : Fin 0 → (X ⟶ Y)) : Hf 0 h = 𝟙 _ := rfl

@[simp] lemma Hf_id : ∀ n : ℕ, Hf n (fun _ => 𝟙 X) = 𝟙 (T X n)
  | 0 => rfl
  | n + 1 => by rw [Hf_succ, Hf_id n, id_tensorHom_id]

@[reassoc]
lemma Hf_comp : ∀ (n : ℕ) (h : Fin n → (X ⟶ Y)) (h' : Fin n → (Y ⟶ Z)),
    Hf n h ≫ Hf n h' = Hf n (fun i => h i ≫ h' i)
  | 0, _, _ => by simp
  | n + 1, h, h' => by
    rw [Hf_succ, Hf_succ, Hf_succ, tensorHom_comp_tensorHom, Hf_comp n]

lemma Hf_congr {n : ℕ} {h h' : Fin n → (X ⟶ Y)} (e : h = h') : Hf n h = Hf n h' := by rw [e]

/-- Naturality of the last-two-factor swap. -/
@[reassoc]
lemma L_natural (n : ℕ) (g : T X n ⟶ T Y n) (p q : X ⟶ Y) :
    L X n ≫ ((g ⊗ₘ p) ⊗ₘ q) = ((g ⊗ₘ q) ⊗ₘ p) ≫ L Y n := by
  simp only [L, Category.assoc]
  rw [← associator_inv_naturality, tensorHom_def' g (p ⊗ₘ q)]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality, whiskerLeft_comp_assoc,
    whisker_exchange_assoc, ← tensorHom_def'_assoc, ← associator_naturality_assoc]

lemma sw_last_castSucc_castSucc (m : ℕ) (k : Fin m) :
    sw (m + 1) (Fin.last m) (Fin.castSucc (Fin.castSucc k)) = Fin.castSucc (Fin.castSucc k) := by
  apply Fin.ext; simp only [sw, val_swap, Fin.val_castSucc, Fin.val_last, Fin.val_succ]
  have := k.isLt; split_ifs <;> omega

lemma sw_last_castSucc_last (m : ℕ) :
    sw (m + 1) (Fin.last m) (Fin.castSucc (Fin.last m)) = Fin.last (m + 1) := by
  apply Fin.ext; simp [sw]

lemma sw_last_last (m : ℕ) :
    sw (m + 1) (Fin.last m) (Fin.last (m + 1)) = Fin.castSucc (Fin.last m) := by
  apply Fin.ext; simp [sw]

variable (X Y) in
/-- Naturality of the adjacent swaps. -/
lemma S_natural : ∀ (n : ℕ) (i : Fin n) (h : Fin (n + 1) → (X ⟶ Y)),
    S X n i ≫ Hf (n + 1) h = Hf (n + 1) (fun k => h (sw n i k)) ≫ S Y n i
  | 0, i, _ => i.elim0
  | m + 1, i, h => by
    induction i using Fin.lastCases with
    | last =>
      rw [S_last, S_last, Hf_succ, Hf_succ, Hf_succ, Hf_succ, L_natural]
      simp only [sw_last_castSucc_castSucc, sw_last_castSucc_last, sw_last_last]
    | cast i' =>
      rw [S_castSucc, S_castSucc, Hf_succ (m + 1) h, Hf_succ (m + 1), sw_ext_castSucc]
      simp only [ext_castSucc, ext_last]
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        S_natural m i' (fun k => h (Fin.castSucc k)), Category.id_comp, Category.comp_id]

variable (X Y) in
/-- Naturality of the permutation action: `P σ ≫ Hf h = Hf (h ∘ σ) ≫ P σ`. -/
lemma P_natural : ∀ (n : ℕ) (σ : Perm (Fin n)) (h : Fin n → (X ⟶ Y)),
    P X n σ ≫ Hf n h = Hf n (fun k => h (σ k)) ≫ P Y n σ
  | 0, _, _ => by simp [P]
  | n + 1, σ, h => by
    have hσ : σ ∈ Submonoid.closure (Set.range (fun i : Fin n => sw n i)) := by
      rw [mclosure_sw]; trivial
    induction hσ using Submonoid.closure_induction generalizing h with
    | mem σ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      rw [P_sw, P_sw, S_natural]
    | one => simp [Perm.one_def]
    | mul a b _ _ ha hb =>
      rw [Perm.mul_def, P_trans, P_trans, Category.assoc, ha, ← Category.assoc, hb,
        Category.assoc]
      rfl

end FreeSym

end SRFormal
