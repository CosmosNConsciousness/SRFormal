/-
# The symmetric monoidal structure on `Bord^dir_1`

The monoidal product is disjoint union: on objects `⟨m⟩ ⊗ ⟨n⟩ = ⟨m + n⟩`; on morphisms it is
the block sum of the bijections and the concatenation of the length lists.
The symmetry is the block swap (with all lengths `0`).
-/
import SRFormal.Bord.Basic

namespace SRFormal

open CategoryTheory MonoidalCategory

namespace BordDir

section blockSum

variable {m n m' n' : ℕ}

/-- Block sum of bijections: `σ` acts on the first `m` points and `τ` on the last `n`. -/
def blockSum (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') : Fin (m + n) ≃ Fin (m' + n') :=
  finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)

@[simp] lemma blockSum_castAdd (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') (i : Fin m) :
    blockSum σ τ (Fin.castAdd n i) = Fin.castAdd n' (σ i) := by
  simp [blockSum]

@[simp] lemma blockSum_natAdd (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') (i : Fin n) :
    blockSum σ τ (Fin.natAdd m i) = Fin.natAdd m' (τ i) := by
  simp [blockSum]

@[simp] lemma blockSum_symm_castAdd (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') (i : Fin m') :
    (blockSum σ τ).symm (Fin.castAdd n' i) = Fin.castAdd n (σ.symm i) := by
  simp [blockSum]

@[simp] lemma blockSum_symm_natAdd (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') (i : Fin n') :
    (blockSum σ τ).symm (Fin.natAdd m' i) = Fin.natAdd m (τ.symm i) := by
  simp [blockSum]

/-- The block swap `Fin (m + n) ≃ Fin (n + m)`. -/
def blockSwap (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

@[simp] lemma blockSwap_castAdd (i : Fin m) :
    blockSwap m n (Fin.castAdd n i) = Fin.natAdd n i := by
  simp [blockSwap]

@[simp] lemma blockSwap_natAdd (i : Fin n) :
    blockSwap m n (Fin.natAdd m i) = Fin.castAdd m i := by
  simp [blockSwap]

end blockSum

/-! Normalisation of `Fin.cast` against `castAdd`/`natAdd`. -/
section castLemmas

variable {m n p : ℕ}

@[simp] lemma finCongr_castAdd_castAdd (h : m + n + p = m + (n + p)) (i : Fin m) :
    finCongr h (Fin.castAdd p (Fin.castAdd n i)) = Fin.castAdd (n + p) i := by
  ext; simp

@[simp] lemma finCongr_castAdd_natAdd (h : m + n + p = m + (n + p)) (i : Fin n) :
    finCongr h (Fin.castAdd p (Fin.natAdd m i)) = Fin.natAdd m (Fin.castAdd p i) := by
  ext; simp

@[simp] lemma finCongr_natAdd' (h : m + n + p = m + (n + p)) (i : Fin p) :
    finCongr h (Fin.natAdd (m + n) i) = Fin.natAdd m (Fin.natAdd n i) := by
  ext; simp [Nat.add_assoc]

@[simp] lemma finCongr_castAdd_castAdd' (h : m + (n + p) = m + n + p) (i : Fin m) :
    finCongr h (Fin.castAdd (n + p) i) = Fin.castAdd p (Fin.castAdd n i) := by
  ext; simp

@[simp] lemma finCongr_natAdd_castAdd' (h : m + (n + p) = m + n + p) (i : Fin n) :
    finCongr h (Fin.natAdd m (Fin.castAdd p i)) = Fin.castAdd p (Fin.natAdd m i) := by
  ext; simp

@[simp] lemma finCongr_natAdd_natAdd' (h : m + (n + p) = m + n + p) (i : Fin p) :
    finCongr h (Fin.natAdd m (Fin.natAdd n i)) = Fin.natAdd (m + n) i := by
  ext; simp [Nat.add_assoc]

@[simp] lemma finCongr_natAdd_zero (h : 0 + n = n) (i : Fin n) :
    finCongr h (Fin.natAdd 0 i) = i := by
  ext; simp

@[simp] lemma finCongr_symm_zero (h : n = 0 + n) (i : Fin n) :
    finCongr h i = Fin.natAdd 0 i := by
  ext; simp

end castLemmas

/-- The isomorphism `A ≅ B` given by an equality of the numbers of points
(the identity bijection, all lengths `0`). -/
def castIso {A B : BordDir} (h : A.n = B.n) : A ≅ B where
  hom := mk' (finCongr h) 0
  inv := mk' (finCongr h.symm) 0
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp] lemma perm_castIso_hom {A B : BordDir} (h : A.n = B.n) :
    perm (castIso h).hom = finCongr h := rfl
@[simp] lemma len_castIso_hom {A B : BordDir} (h : A.n = B.n) :
    len (castIso h).hom = 0 := rfl
@[simp] lemma perm_castIso_inv {A B : BordDir} (h : A.n = B.n) :
    perm (castIso h).inv = finCongr h.symm := rfl
@[simp] lemma len_castIso_inv {A B : BordDir} (h : A.n = B.n) :
    len (castIso h).inv = 0 := rfl

/-- The tensor product of morphisms: block sum of bijections, concatenation of lengths. -/
def tensorHom' {A B A' B' : BordDir} (φ : A ⟶ B) (ψ : A' ⟶ B') :
    (⟨A.n + A'.n⟩ : BordDir) ⟶ ⟨B.n + B'.n⟩ :=
  mk' (blockSum (perm φ) (perm ψ)) (Fin.append (len φ) (len ψ))

instance : MonoidalCategoryStruct BordDir where
  tensorObj A B := ⟨A.n + B.n⟩
  tensorHom := tensorHom'
  whiskerLeft A _ _ ψ := tensorHom' (𝟙 A) ψ
  whiskerRight φ B := tensorHom' φ (𝟙 B)
  tensorUnit := ⟨0⟩
  associator A B C := castIso (Nat.add_assoc A.n B.n C.n)
  leftUnitor A := castIso (Nat.zero_add A.n)
  rightUnitor A := castIso (Nat.add_zero A.n)

@[simp] lemma tensorObj_n (A B : BordDir) : (A ⊗ B).n = A.n + B.n := rfl
@[simp] lemma tensorUnit_n : (𝟙_ BordDir).n = 0 := rfl

variable {A B C A' B' C' : BordDir}

@[simp] lemma perm_tensorHom (φ : A ⟶ B) (ψ : A' ⟶ B') :
    perm (φ ⊗ₘ ψ) = blockSum (perm φ) (perm ψ) := rfl
@[simp] lemma len_tensorHom (φ : A ⟶ B) (ψ : A' ⟶ B') :
    len (φ ⊗ₘ ψ) = Fin.append (len φ) (len ψ) := rfl
@[simp] lemma perm_whiskerLeft (A : BordDir) (ψ : A' ⟶ B') :
    perm (A ◁ ψ) = blockSum (Equiv.refl _) (perm ψ) := rfl
@[simp] lemma len_whiskerLeft (A : BordDir) (ψ : A' ⟶ B') :
    len (A ◁ ψ) = Fin.append 0 (len ψ) := rfl
@[simp] lemma perm_whiskerRight (φ : A ⟶ B) (A' : BordDir) :
    perm (φ ▷ A') = blockSum (perm φ) (Equiv.refl _) := rfl
@[simp] lemma len_whiskerRight (φ : A ⟶ B) (A' : BordDir) :
    len (φ ▷ A') = Fin.append (len φ) 0 := rfl
@[simp] lemma associator_hom (A B C : BordDir) :
    (α_ A B C).hom = (castIso (Nat.add_assoc A.n B.n C.n)).hom := rfl
@[simp] lemma associator_inv (A B C : BordDir) :
    (α_ A B C).inv = (castIso (Nat.add_assoc A.n B.n C.n)).inv := rfl
@[simp] lemma leftUnitor_hom (A : BordDir) :
    (λ_ A).hom = (castIso (Nat.zero_add A.n)).hom := rfl
@[simp] lemma leftUnitor_inv (A : BordDir) :
    (λ_ A).inv = (castIso (Nat.zero_add A.n)).inv := rfl
@[simp] lemma rightUnitor_hom (A : BordDir) :
    (ρ_ A).hom = (castIso (Nat.add_zero A.n)).hom := rfl
@[simp] lemma rightUnitor_inv (A : BordDir) :
    (ρ_ A).inv = (castIso (Nat.add_zero A.n)).inv := rfl

/-- Reduce an equality of bijections out of `Fin (a + b)` to the two blocks. -/
lemma equiv_ext_add {a b c : ℕ} {σ τ : Fin (a + b) ≃ Fin c}
    (h₁ : ∀ i : Fin a, σ (Fin.castAdd b i) = τ (Fin.castAdd b i))
    (h₂ : ∀ i : Fin b, σ (Fin.natAdd a i) = τ (Fin.natAdd a i)) : σ = τ := by
  ext i : 1
  induction i using Fin.addCases with
  | left i => exact h₁ i
  | right i => exact h₂ i

/-- Reduce an equality of functions out of `Fin (a + b)` to the two blocks. -/
lemma fun_ext_add {a b : ℕ} {β : Type*} {f g : Fin (a + b) → β}
    (h₁ : ∀ i : Fin a, f (Fin.castAdd b i) = g (Fin.castAdd b i))
    (h₂ : ∀ i : Fin b, f (Fin.natAdd a i) = g (Fin.natAdd a i)) : f = g := by
  funext i
  induction i using Fin.addCases with
  | left i => exact h₁ i
  | right i => exact h₂ i

end BordDir

end SRFormal
