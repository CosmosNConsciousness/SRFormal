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

end FreeSym

end SRFormal
