/-
# Tensor powers and block sums

The comparison isomorphisms `μ m n : X^{⊗m} ⊗ X^{⊗n} ≅ X^{⊗(m+n)}`, and the compatibility of
the factorwise maps `Hf` and the permutation action `P` with block sums.
-/
import SRFormal.Free.Tensor

universe v u

namespace SRFormal

namespace FreeSym

open CategoryTheory MonoidalCategory PermFin Equiv BordDir

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

set_option linter.unusedSectionVars false

/-! ### Permutation identities for block sums -/

lemma blockSum_refl_zero {m : ℕ} (σ : Perm (Fin m)) :
    (blockSum σ (Equiv.refl (Fin 0)) : Perm (Fin (m + 0))) = σ := by
  ext k : 1; exact blockSum_zero_right σ (Equiv.refl (Fin 0)) k

lemma blockSum_refl_succ {m n : ℕ} (σ : Perm (Fin m)) :
    (blockSum σ (Equiv.refl (Fin (n + 1))) : Perm (Fin (m + (n + 1)))) =
      ext (blockSum σ (Equiv.refl (Fin n))) := by
  ext k : 1
  induction k using Fin.addCases with
  | left i =>
    rw [blockSum_castAdd]
    show _ = ext _ (Fin.castSucc (Fin.castAdd n i))
    rw [ext_castSucc, blockSum_castAdd]; rfl
  | right j =>
    induction j using Fin.lastCases with
    | last => rw [blockSum_natAdd, Fin.natAdd_last, ext_last]; rfl
    | cast j' =>
      rw [blockSum_natAdd, Fin.natAdd_castSucc, ext_castSucc, blockSum_natAdd]; rfl

lemma blockSum_refl_refl (m n : ℕ) :
    blockSum (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) = Equiv.refl _ := by
  ext k : 1
  induction k using Fin.addCases <;> simp

lemma blockSum_trans {a b c a' b' c' : ℕ} (σ : Fin a ≃ Fin b) (σ' : Fin b ≃ Fin c)
    (τ : Fin a' ≃ Fin b') (τ' : Fin b' ≃ Fin c') :
    blockSum (σ.trans σ') (τ.trans τ') = (blockSum σ τ).trans (blockSum σ' τ') := by
  ext k : 1
  induction k using Fin.addCases <;> simp

lemma blockSum_refl_ext {m n : ℕ} (ρ : Perm (Fin n)) :
    (blockSum (Equiv.refl (Fin m)) (ext ρ) : Perm (Fin (m + (n + 1)))) =
      ext (blockSum (Equiv.refl (Fin m)) ρ) := by
  ext k : 1
  induction k using Fin.addCases with
  | left i =>
    rw [blockSum_castAdd]
    show _ = ext _ (Fin.castSucc (Fin.castAdd n i))
    rw [ext_castSucc, blockSum_castAdd]; rfl
  | right j =>
    induction j using Fin.lastCases with
    | last => rw [blockSum_natAdd, ext_last, Fin.natAdd_last, ext_last]
    | cast j' =>
      rw [blockSum_natAdd, ext_castSucc, Fin.natAdd_castSucc, Fin.natAdd_castSucc, ext_castSucc,
        blockSum_natAdd]

lemma blockSum_refl_cyc {m n : ℕ} (j : Fin (n + 1)) :
    (blockSum (Equiv.refl (Fin m)) (cyc j) : Perm (Fin (m + (n + 1)))) =
      cyc (n := m + n) (Fin.natAdd m j) := by
  apply perm_ext_val; intro k
  induction k using Fin.addCases with
  | left i =>
    rw [blockSum_castAdd]
    show _ = (cyc (n := m + n) (Fin.natAdd m j) (Fin.castAdd (n + 1) i)).val
    rw [val_cyc]
    simp only [Equiv.refl_apply, Fin.val_castAdd, Fin.val_natAdd]
    have := i.isLt
    split_ifs <;> omega
  | right j' =>
    rw [blockSum_natAdd, val_cyc, Fin.val_natAdd, val_cyc]
    simp only [Fin.val_natAdd]
    have := j'.isLt
    split_ifs <;> omega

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

/-! ### Compatibility of `Hf` with `μ` -/

variable {X} {Y : C}

lemma Hf_block (m : ℕ) : ∀ (n : ℕ) (k : Fin (m + n) → (X ⟶ Y)),
    (μ X m n).hom ≫ Hf (m + n) k =
      (Hf m (fun i => k (Fin.castAdd n i)) ⊗ₘ Hf n (fun j => k (Fin.natAdd m j))) ≫
        (μ Y m n).hom
  | 0, k => by
    rw [μ_zero, μ_zero, Hf_zero, tensorHom_id]
    exact (rightUnitor_naturality _).symm
  | n + 1, k => by
    rw [μ_succ_hom, μ_succ_hom]
    erw [Hf_succ (m + n) k]
    rw [Hf_succ n, Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp, Hf_block m n]
    rw [← Category.comp_id (k (Fin.last (m + n))), ← tensorHom_comp_tensorHom,
      ← Category.assoc, ← associator_inv_naturality, Category.assoc, tensorHom_id]
    rfl

variable (X)

lemma P_block_right {m : ℕ} (σ : Perm (Fin m)) : ∀ n : ℕ,
    (μ X m n).hom ≫ P X (m + n) (blockSum σ (Equiv.refl (Fin n))) =
      (P X m σ ▷ T X n) ≫ (μ X m n).hom
  | 0 => by
    rw [blockSum_refl_zero, μ_zero]
    exact (rightUnitor_naturality _).symm
  | n + 1 => by
    show (μ X m (n + 1)).hom ≫ P X (m + n + 1)
        (blockSum σ (Equiv.refl (Fin (n + 1))) : Perm (Fin (m + (n + 1)))) =
      (P X m σ ▷ T X (n + 1)) ≫ (μ X m (n + 1)).hom
    rw [blockSum_refl_succ, P_ext, μ_succ_hom, Category.assoc, ← comp_whiskerRight,
      P_block_right σ n, comp_whiskerRight, ← Category.assoc, ← associator_inv_naturality_left,
      Category.assoc]

lemma blockSum_refl_trans {m a b c : ℕ} (τ : Fin a ≃ Fin b) (τ' : Fin b ≃ Fin c) :
    blockSum (Equiv.refl (Fin m)) (τ.trans τ') =
      (blockSum (Equiv.refl (Fin m)) τ).trans (blockSum (Equiv.refl (Fin m)) τ') := by
  rw [← blockSum_trans]; rfl

/-- `L` commutes with anything acting on the first factors (general source). -/
@[reassoc]
lemma L_comm' {A : C} (n : ℕ) (g : A ⟶ T X n) :
    (g ▷ X ▷ X) ≫ L X n =
      (α_ A X X).hom ≫ A ◁ (β_ X X).hom ≫ (α_ A X X).inv ≫ (g ▷ X ▷ X) := by
  simp only [L]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The last-two-factor swap is compatible with `μ`. -/
@[reassoc]
lemma μ_L (m k : ℕ) :
    (μ X m (k + 2)).hom ≫ L X (m + k) = (T X m ◁ L X k) ≫ (μ X m (k + 2)).hom := by
  rw [μ_succ_hom, μ_succ_hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [L_comm']
  simp only [L]
  monoidal

/-- Moving the last factor to position `m + j` is compatible with `μ`. -/
lemma μ_Cyc (m : ℕ) : ∀ (n : ℕ) (j : Fin (n + 1)),
    (μ X m (n + 1)).hom ≫ Cyc X (m + n) (Fin.natAdd m j) = (T X m ◁ Cyc X n j) ≫
      (μ X m (n + 1)).hom
  | 0, j => by
    induction j using Fin.lastCases with
    | last =>
      show (μ X m 1).hom ≫ Cyc X (m + 0) (Fin.last (m + 0)) = _
      rw [Cyc_last, Cyc_last]; simp
    | cast j' => exact j'.elim0
  | k + 1, j => by
    induction j using Fin.lastCases with
    | last =>
      show (μ X m (k + 2)).hom ≫ Cyc X (m + k + 1) (Fin.last (m + k + 1)) = _
      rw [Cyc_last, Cyc_last, whiskerLeft_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    | cast j' =>
      show (μ X m (k + 2)).hom ≫
          Cyc X (m + k + 1) (Fin.castSucc (Fin.natAdd m j' : Fin (m + k + 1))) =
        (T X m ◁ Cyc X (k + 1) (Fin.castSucc j')) ≫ (μ X m (k + 2)).hom
      rw [Cyc_castSucc, Cyc_castSucc, μ_L_assoc, whiskerLeft_comp, Category.assoc]
      congr 1
      rw [μ_succ_hom X m (k + 1), Category.assoc, ← comp_whiskerRight, μ_Cyc m k j',
        comp_whiskerRight, ← Category.assoc, ← associator_inv_naturality_middle,
        Category.assoc]

/-- Permutations of the last block are compatible with `μ`. -/
lemma P_block_left (m : ℕ) : ∀ (n : ℕ) (τ : Perm (Fin n)),
    (μ X m n).hom ≫ P X (m + n) (blockSum (Equiv.refl (Fin m)) τ) =
      (T X m ◁ P X n τ) ≫ (μ X m n).hom
  | 0, τ => by
    rw [Subsingleton.elim τ (Equiv.refl _), blockSum_refl_refl, P_refl]
    show _ = (T X m ◁ 𝟙 _) ≫ _
    simp
  | n + 1, τ => by
    show (μ X m (n + 1)).hom ≫ P X (m + n + 1)
        (blockSum (Equiv.refl (Fin m)) τ : Perm (Fin (m + (n + 1)))) =
      (T X m ◁ P X (n + 1) τ) ≫ (μ X m (n + 1)).hom
    rw [decomp τ]
    set ρ := tau τ
    set j := τ (Fin.last n)
    rw [blockSum_refl_trans, blockSum_refl_ext, blockSum_refl_cyc, P_ext_trans_cyc,
      P_ext_trans_cyc, μ_succ_hom]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, P_block_left m n ρ, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc, ← Category.assoc ((α_ _ _ _).inv),
      ← μ_succ_hom, μ_Cyc, whiskerLeft_comp, Category.assoc]

end FreeSym

end SRFormal
