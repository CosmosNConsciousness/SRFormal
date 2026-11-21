/-
# Uniqueness: every strong symmetric monoidal functor out of `Bord^dir_1` is `Z_{F x, F f}`

For a strong braided monoidal functor `F : Bord^dir_1 ⥤ C` we build a monoidal natural
isomorphism `Zfun (F x) (F f) ≅ F`. Its component at `⟨n⟩` is the composite
`(F x)^{⊗n} ⟶ F(x^{⊗n})` of the structure maps of `F`.
-/
import SRFormal.Free.Extension

universe v u

namespace SRFormal

namespace FreeSym

open CategoryTheory MonoidalCategory PermFin Equiv BordDir
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

set_option linter.unusedSectionVars false

/-! ### Identities in `Bord^dir_1` -/

/-- `f^k` is the path of length `k`. -/
lemma f_pow_asHom (k : ℕ) : (End.of f ^ k).asHom = mk' (Equiv.refl (Fin 1)) (fun _ => k) := by
  apply hom_x_ext
  have h := endEquiv_f_pow k
  rw [endEquiv_apply] at h
  exact Multiplicative.ofAdd.injective h

lemma mk'_refl_zero (l : Fin 0 → ℕ) :
    (mk' (Equiv.refl (Fin 0)) l : (⟨0⟩ : BordDir) ⟶ ⟨0⟩) = 𝟙 _ := by
  apply hom_ext
  · rfl
  · funext i; exact i.elim0

lemma mk'_refl_succ (n : ℕ) (l : Fin (n + 1) → ℕ) :
    (mk' (Equiv.refl (Fin (n + 1))) l : (⟨n + 1⟩ : BordDir) ⟶ ⟨n + 1⟩) =
      (mk' (Equiv.refl (Fin n)) (fun i => l (Fin.castSucc i)) : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) ⊗ₘ
        (End.of f ^ (l (Fin.last n))).asHom := by
  rw [f_pow_asHom]
  apply hom_ext
  · rw [perm_tensorHom, perm_mk', perm_mk', perm_mk', blockSum_refl_refl]
  · rw [len_tensorHom, len_mk', len_mk', len_mk']
    funext i
    induction i using Fin.lastCases with
    | last =>
      show _ = Fin.append _ _ (Fin.natAdd n (0 : Fin 1))
      exact (Fin.append_right (fun i => l (Fin.castSucc i)) (fun _ => l (Fin.last n))
        (0 : Fin 1)).symm
    | cast i =>
      show _ = Fin.append _ _ (Fin.castAdd 1 i)
      exact (Fin.append_left (fun i => l (Fin.castSucc i)) (fun _ => l (Fin.last n)) i).symm

lemma mk'_ext (n : ℕ) (ρ : Perm (Fin n)) :
    (mk' (ext ρ) 0 : (⟨n + 1⟩ : BordDir) ⟶ ⟨n + 1⟩) =
      (mk' ρ 0 : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) ▷ x := by
  apply hom_ext
  · rfl
  · show (0 : Fin (n + 1) → ℕ) = Fin.append (0 : Fin n → ℕ) (0 : Fin 1 → ℕ)
    rw [append_zero_zero]

lemma mk'_trans {n : ℕ} (σ τ : Perm (Fin n)) :
    (mk' (σ.trans τ) 0 : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) = mk' σ 0 ≫ mk' τ 0 := by
  apply hom_ext
  · rfl
  · funext i; simp

lemma mk'_refl_zero_len (n : ℕ) :
    (mk' (Equiv.refl (Fin n)) 0 : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) = 𝟙 _ := rfl

/-- Every morphism factors as "run the paths" followed by "permute the points". -/
lemma hom_factor {n : ℕ} (φ : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) :
    φ = mk' (Equiv.refl (Fin n)) (len φ) ≫ mk' (perm φ) 0 := by
  apply hom_ext
  · rfl
  · funext i; simp

lemma val_blockSum_refl {m n n' : ℕ} (τ : Fin n ≃ Fin n') (k : Fin (m + n)) :
    (blockSum (Equiv.refl (Fin m)) τ k).val =
      if h : k.val < m then k.val else m + (τ ⟨k.val - m, by omega⟩).val := by
  induction k using Fin.addCases with
  | left i => simp [i.isLt]
  | right j => simp

/-- The adjacent transposition of the last two points, in monoidal terms. -/
lemma mk'_sw_last (m : ℕ) :
    (mk' (sw (m + 1) (Fin.last m)) 0 : (⟨m + 2⟩ : BordDir) ⟶ ⟨m + 2⟩) =
      (α_ (⟨m⟩ : BordDir) x x).hom ≫ ((⟨m⟩ : BordDir) ◁ (β_ x x).hom) ≫
        (α_ (⟨m⟩ : BordDir) x x).inv := by
  apply hom_ext
  · apply perm_ext_val; intro k
    simp only [perm_comp, perm_mk', associator_hom, associator_inv, perm_castIso_hom,
      perm_castIso_inv, perm_whiskerLeft, braiding_hom, Equiv.trans_apply, finCongr_apply]
    rw [Fin.val_cast, val_blockSum_refl]
    simp only [Fin.val_cast, blockSwap_one_one, sw, val_swap, Fin.val_castSucc, Fin.val_succ,
      Fin.val_last, Fin.val_mk, Fin.val_zero]
    have := k.isLt
    split_ifs <;> omega
  · funext i; simp

/-! ### The comparison isomorphisms -/

variable (F : BordDir ⥤ C) [F.Braided]

/-- `psi F n : (F x)^{⊗n} ≅ F ⟨n⟩`, built from the structure maps of `F`. -/
def psi : (n : ℕ) → (T (F.obj x) n ≅ F.obj ⟨n⟩)
  | 0 => Functor.Monoidal.εIso F
  | n + 1 => whiskerRightIso (psi n) (F.obj x) ≪≫ Functor.Monoidal.μIso F ⟨n⟩ x

lemma psi_zero_hom : (psi F 0).hom = ε F := rfl

lemma psi_succ_hom (n : ℕ) :
    (psi F (n + 1)).hom = ((psi F n).hom ▷ F.obj x) ≫ Functor.LaxMonoidal.μ F ⟨n⟩ x := rfl

lemma map_f_pow' (k : ℕ) : F.map (End.of f ^ k).asHom = epow (F.map f) k := by
  rw [map_f_pow, epow_eq_pow]

/-- Naturality of `psi` for "run the paths". -/
lemma psi_natural_len : ∀ (n : ℕ) (l : Fin n → ℕ),
    E (F.map f) l ≫ (psi F n).hom = (psi F n).hom ≫ F.map (mk' (Equiv.refl (Fin n)) l)
  | 0, l => by
    rw [mk'_refl_zero, F.map_id]
    simp [E]
  | n + 1, l => by
    rw [mk'_refl_succ, Functor.Monoidal.map_tensor, psi_succ_hom, map_f_pow']
    simp only [E, Hf_succ, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [← Category.assoc, tensorHom_comp_whiskerRight]
    have := psi_natural_len n (fun i => l (Fin.castSucc i))
    simp only [E] at this
    rw [this, ← Category.assoc, whiskerRight_comp_tensorHom]

/-- A swap of the last two factors commutes with anything acting on the first factor. -/
@[reassoc]
lemma swap_natural {A B : C} (X : C) (g : A ⟶ B) :
    (g ▷ X ▷ X) ≫ (α_ B X X).hom ≫ B ◁ (β_ X X).hom ≫ (α_ B X X).inv =
      (α_ A X X).hom ≫ A ◁ (β_ X X).hom ≫ (α_ A X X).inv ≫ (g ▷ X ▷ X) := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- Naturality of `psi` for adjacent transpositions. -/
lemma psi_natural_sw : ∀ (n : ℕ) (i : Fin n),
    S (F.obj x) n i ≫ (psi F (n + 1)).hom = (psi F (n + 1)).hom ≫ F.map (mk' (sw n i) 0)
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [S_last, mk'_sw_last, F.map_comp, F.map_comp, Functor.Monoidal.map_associator,
        Functor.Monoidal.map_whiskerLeft, Functor.map_braiding,
        Functor.Monoidal.map_associator_inv, psi_succ_hom, psi_succ_hom]
      simp only [L, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
        Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.μ_δ,
        Functor.Monoidal.whiskerLeft_μ_δ, Category.comp_id]
      rw [← swap_natural_assoc]
      erw [Functor.Monoidal.μ_δ_assoc]
      simp only [Functor.Monoidal.whiskerRight_μ_δ_assoc]
      rfl
    | cast i' =>
      rw [S_castSucc, sw_ext_castSucc, mk'_ext, Functor.Monoidal.map_whiskerRight,
        psi_succ_hom, ← comp_whiskerRight_assoc, psi_natural_sw m i', comp_whiskerRight_assoc]
      simp

/-- Naturality of `psi` for permutations. -/
lemma psi_natural_perm : ∀ (n : ℕ) (σ : Perm (Fin n)),
    P (F.obj x) n σ ≫ (psi F n).hom = (psi F n).hom ≫ F.map (mk' σ 0)
  | 0, σ => by
    rw [Subsingleton.elim σ (Equiv.refl _), P_refl, mk'_refl_zero_len, F.map_id]; simp
  | n + 1, σ => by
    have hσ : σ ∈ Submonoid.closure (Set.range (fun i : Fin n => sw n i)) := by
      rw [mclosure_sw]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem σ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      rw [P_sw, psi_natural_sw]
    | one =>
      rw [Perm.one_def, P_refl, mk'_refl_zero_len, F.map_id]; simp
    | mul a b _ _ ha hb =>
      rw [Perm.mul_def, P_trans, mk'_trans, F.map_comp, Category.assoc, ha, ← Category.assoc, hb,
        Category.assoc]

lemma psi_natural {A B : BordDir} (φ : A ⟶ B) :
    (Zfun (F.obj x) (F.map f)).map φ ≫ (psi F B.n).hom = (psi F A.n).hom ≫ F.map φ := by
  obtain ⟨m⟩ := A
  obtain ⟨n⟩ := B
  obtain rfl : m = n := n_eq_of_hom φ
  rw [Zfun_map, Pc_perm]
  show (E (F.map f) (len φ) ≫ P (F.obj x) m (perm φ)) ≫ (psi F m).hom = (psi F m).hom ≫ F.map φ
  rw [Category.assoc, psi_natural_perm]
  conv_rhs => rw [hom_factor φ, F.map_comp]
  rw [← Category.assoc, psi_natural_len, Category.assoc]

lemma rightUnitor_hom_eq_id (A : BordDir) : (ρ_ A).hom = 𝟙 A := by
  apply hom_ext
  · ext i; rfl
  · rfl

lemma associator_x_eq_id (m n : ℕ) :
    (α_ (⟨m⟩ : BordDir) ⟨n⟩ x).hom = 𝟙 (⟨m + n + 1⟩ : BordDir) := by
  apply hom_ext
  · ext i; rfl
  · rfl

/-- `psi` is compatible with the tensor structure. -/
lemma psi_tensor (m : ℕ) : ∀ n : ℕ,
    (μ (F.obj x) m n).hom ≫ (psi F (m + n)).hom =
      ((psi F m).hom ⊗ₘ (psi F n).hom) ≫ Functor.LaxMonoidal.μ F ⟨m⟩ ⟨n⟩
  | 0 => by
    have hru := Functor.LaxMonoidal.right_unitality F (⟨m⟩ : BordDir)
    rw [rightUnitor_hom_eq_id] at hru
    erw [F.map_id, Category.comp_id] at hru
    show (ρ_ (T (F.obj x) m)).hom ≫ (psi F m).hom =
      ((psi F m).hom ⊗ₘ ε F) ≫ Functor.LaxMonoidal.μ F ⟨m⟩ (𝟙_ BordDir)
    rw [tensorHom_def, Category.assoc, ← hru]
    exact (rightUnitor_naturality _).symm
  | n + 1 => by
    have hassoc := Functor.LaxMonoidal.associativity F (⟨m⟩ : BordDir) ⟨n⟩ x
    rw [associator_x_eq_id] at hassoc
    erw [F.map_id, Category.comp_id] at hassoc
    show (μ (F.obj x) m (n + 1)).hom ≫ (psi F (m + n + 1)).hom =
      ((psi F m).hom ⊗ₘ (psi F (n + 1)).hom) ≫ Functor.LaxMonoidal.μ F ⟨m⟩ ⟨n + 1⟩
    rw [μ_succ_hom, psi_succ_hom, psi_succ_hom, Category.assoc, ← comp_whiskerRight_assoc,
      psi_tensor m n, comp_whiskerRight_assoc]
    have h2 : F.obj ⟨m⟩ ◁ Functor.LaxMonoidal.μ F ⟨n⟩ x ≫ Functor.LaxMonoidal.μ F ⟨m⟩ ⟨n + 1⟩ =
        (α_ _ _ _).inv ≫ Functor.LaxMonoidal.μ F ⟨m⟩ ⟨n⟩ ▷ F.obj x ≫
          Functor.LaxMonoidal.μ F ⟨m + n⟩ x := by
      rw [← cancel_epi (α_ (F.obj ⟨m⟩) (F.obj ⟨n⟩) (F.obj x)).hom, Iso.hom_inv_id_assoc]
      exact hassoc.symm
    have h3 : ((psi F m).hom ⊗ₘ ((psi F n).hom ▷ F.obj x ≫ Functor.LaxMonoidal.μ F ⟨n⟩ x)) =
        ((psi F m).hom ⊗ₘ (psi F n).hom ▷ F.obj x) ≫
          F.obj ⟨m⟩ ◁ Functor.LaxMonoidal.μ F ⟨n⟩ x := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h3, Category.assoc, h2]
    monoidal

end FreeSym

end SRFormal
