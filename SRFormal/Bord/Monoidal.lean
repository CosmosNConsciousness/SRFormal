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

@[simp] lemma cast_castAdd_castAdd (h : m + n + p = m + (n + p)) (i : Fin m) :
    Fin.cast h (Fin.castAdd p (Fin.castAdd n i)) = Fin.castAdd (n + p) i := by
  ext; simp

@[simp] lemma cast_castAdd_natAdd (h : m + n + p = m + (n + p)) (i : Fin n) :
    Fin.cast h (Fin.castAdd p (Fin.natAdd m i)) = Fin.natAdd m (Fin.castAdd p i) := by
  ext; simp

@[simp] lemma cast_natAdd_add (h : m + n + p = m + (n + p)) (i : Fin p) :
    Fin.cast h (Fin.natAdd (m + n) i) = Fin.natAdd m (Fin.natAdd n i) := by
  ext; simp [Nat.add_assoc]

@[simp] lemma cast_castAdd_add (h : m + (n + p) = m + n + p) (i : Fin m) :
    Fin.cast h (Fin.castAdd (n + p) i) = Fin.castAdd p (Fin.castAdd n i) := by
  ext; simp

@[simp] lemma cast_natAdd_castAdd (h : m + (n + p) = m + n + p) (i : Fin n) :
    Fin.cast h (Fin.natAdd m (Fin.castAdd p i)) = Fin.castAdd p (Fin.natAdd m i) := by
  ext; simp

@[simp] lemma cast_natAdd_natAdd (h : m + (n + p) = m + n + p) (i : Fin p) :
    Fin.cast h (Fin.natAdd m (Fin.natAdd n i)) = Fin.natAdd (m + n) i := by
  ext; simp [Nat.add_assoc]

@[simp] lemma cast_natAdd_zero (h : 0 + n = n) (i : Fin n) :
    Fin.cast h (Fin.natAdd 0 i) = i := by
  ext; simp

lemma cast_eq_natAdd_zero (h : n = 0 + n) (i : Fin n) :
    Fin.cast h i = Fin.natAdd 0 i := by
  ext; simp

@[simp] lemma blockSum_zero_left_cast {n n' : ℕ} (σ : Fin 0 ≃ Fin 0) (τ : Fin n ≃ Fin n')
    (h : n = 0 + n) (i : Fin n) : blockSum σ τ (Fin.cast h i) = Fin.natAdd 0 (τ i) := by
  rw [cast_eq_natAdd_zero, blockSum_natAdd]

@[simp] lemma append_zero_left_cast {α : Type*} (u : Fin 0 → α) (v : Fin n → α)
    (h : n = 0 + n) (i : Fin n) : Fin.append u v (Fin.cast h i) = v i := by
  rw [cast_eq_natAdd_zero, Fin.append_right]

@[simp] lemma append_zero_zero : Fin.append (0 : Fin m → ℕ) (0 : Fin n → ℕ) = 0 := by
  funext i
  induction i using Fin.addCases <;> simp

@[simp] lemma blockSum_zero_right {m m' : ℕ} (σ : Fin m ≃ Fin m') (τ : Fin 0 ≃ Fin 0)
    (i : Fin m) : blockSum σ τ i = σ i :=
  blockSum_castAdd σ τ i

@[simp] lemma append_zero_right {α : Type*} (u : Fin m → α) (v : Fin 0 → α) (i : Fin m) :
    Fin.append u v i = u i :=
  Fin.append_left u v i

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

/-- Function extensionality on `Fin (a + b)`, split into the two blocks (composite form,
so that it can be applied repeatedly to nested sums). -/
lemma fun_ext_add' {a b : ℕ} {β : Sort*} {f g : Fin (a + b) → β}
    (h₁ : f ∘ Fin.castAdd b = g ∘ Fin.castAdd b) (h₂ : f ∘ Fin.natAdd a = g ∘ Fin.natAdd a) :
    f = g := by
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun h₁ i
  | right i => exact congrFun h₂ i

/-- Equality of two morphisms of `Bord^dir_1`, checked point by point on every block. -/
macro "bord_ext" : tactic => `(tactic| (
  intros
  apply hom_ext
  · apply DFunLike.coe_injective
    repeat' apply fun_ext_add'
    all_goals (funext i; first | exact Fin.elim0 i | simp [Function.comp_def])
  · repeat' apply fun_ext_add'
    all_goals (funext i; first | exact Fin.elim0 i | simp [Function.comp_def])))

/-- A *structural* morphism: it keeps every point at the same position and has all lengths `0`.
(Associators, unitors and identities, and anything built from them, are structural.) -/
def IsStruct {A B : BordDir} (φ : A ⟶ B) : Prop :=
  (∀ i, (perm φ i).val = i.val) ∧ len φ = 0

lemma eq_of_isStruct {A B : BordDir} {φ ψ : A ⟶ B} (hφ : IsStruct φ) (hψ : IsStruct ψ) :
    φ = ψ := by
  apply hom_ext
  · ext i; rw [hφ.1, hψ.1]
  · rw [hφ.2, hψ.2]

lemma isStruct_id (A : BordDir) : IsStruct (𝟙 A) := ⟨fun _ => rfl, rfl⟩

lemma isStruct_comp {A B C : BordDir} {φ : A ⟶ B} {ψ : B ⟶ C} (hφ : IsStruct φ)
    (hψ : IsStruct ψ) : IsStruct (φ ≫ ψ) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp [hφ.1, hψ.1]
  · funext i; simp [hφ.2, hψ.2]

lemma isStruct_castIso_hom {A B : BordDir} (h : A.n = B.n) : IsStruct (castIso h).hom :=
  ⟨fun _ => rfl, rfl⟩

lemma isStruct_castIso_inv {A B : BordDir} (h : A.n = B.n) : IsStruct (castIso h).inv :=
  ⟨fun _ => rfl, rfl⟩

lemma isStruct_tensorHom' {A B A' B' : BordDir} {φ : A ⟶ B} {ψ : A' ⟶ B'} (hφ : IsStruct φ)
    (hψ : IsStruct ψ) : IsStruct (tensorHom' φ ψ) := by
  refine ⟨fun i => ?_, ?_⟩
  · induction i using Fin.addCases <;> simp [tensorHom', hφ.1, hψ.1, n_eq_of_hom φ]
  · simp [tensorHom', hφ.2, hψ.2]

/-- Proves `IsStruct` goals for morphisms built from structural pieces. -/
macro "is_struct" : tactic => `(tactic| (
  repeat (first
    | exact isStruct_id _
    | exact isStruct_castIso_hom _
    | exact isStruct_castIso_inv _
    | apply isStruct_comp
    | apply isStruct_tensorHom')))

instance : MonoidalCategory BordDir where
  tensorHom_def φ ψ := by bord_ext
  id_tensorHom_id A B := by bord_ext
  tensorHom_comp_tensorHom φ₁ ψ₁ φ₂ ψ₂ := by bord_ext
  whiskerLeft_id A B := by bord_ext
  id_whiskerRight A B := by bord_ext
  associator_naturality φ ψ χ := by bord_ext
  leftUnitor_naturality φ := by bord_ext
  rightUnitor_naturality φ := by bord_ext
  pentagon A B C D := eq_of_isStruct (by is_struct) (by is_struct)
  triangle A B := eq_of_isStruct (by is_struct) (by is_struct)

/-- The symmetry of `Bord^dir_1`: the block swap, all lengths `0`. -/
def braidingIso (A B : BordDir) : A ⊗ B ≅ B ⊗ A where
  hom := mk' (blockSwap A.n B.n) 0
  inv := mk' (blockSwap B.n A.n) 0
  hom_inv_id := by bord_ext
  inv_hom_id := by bord_ext

@[simp] lemma perm_braidingIso_hom (A B : BordDir) :
    perm (braidingIso A B).hom = blockSwap A.n B.n := rfl
@[simp] lemma len_braidingIso_hom (A B : BordDir) : len (braidingIso A B).hom = 0 := rfl
@[simp] lemma perm_braidingIso_inv (A B : BordDir) :
    perm (braidingIso A B).inv = blockSwap B.n A.n := rfl
@[simp] lemma len_braidingIso_inv (A B : BordDir) : len (braidingIso A B).inv = 0 := rfl

instance : SymmetricCategory BordDir where
  braiding := braidingIso
  braiding_naturality_right A φ := by bord_ext
  braiding_naturality_left φ A := by bord_ext
  hexagon_forward A B C := by bord_ext
  hexagon_reverse A B C := by bord_ext
  symmetry A B := by bord_ext

@[simp] lemma braiding_hom (A B : BordDir) :
    (β_ A B).hom = mk' (blockSwap A.n B.n) 0 := rfl
@[simp] lemma braiding_inv (A B : BordDir) :
    (β_ A B).inv = mk' (blockSwap B.n A.n) 0 := rfl

end BordDir

end SRFormal
