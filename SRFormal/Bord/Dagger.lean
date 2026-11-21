/-
# The dagger on Bord^dir_1 (P3 Cor 5.5(iv), in its precise form)

`Bord^dir_1` does carry a dagger: reverse the bijection and keep every path's length,
`(σ, k)† = (σ⁻¹, k ∘ σ⁻¹)`. In particular `f† = f` and `σ† = σ⁻¹`.

The precise content of "no orientation-reversing dagger" is a *uniqueness* statement:
every dagger structure (identity-on-objects, contravariant, involutive) fixes `f`.
The causal step can only be sent to itself, never to a reversed step, because the only
endomorphisms of `x` are the `f^k` and `f† = f^k` together with `f†† = f` forces `k = 1`.
-/
import SRFormal.Bord.Theorems

namespace SRFormal

open CategoryTheory MonoidalCategory BordDir

/-- A dagger structure on a category: an identity-on-objects, contravariant, involutive
functor, given as an operation on morphisms. -/
structure DaggerStructure (C : Type*) [Category C] where
  /-- the dagger of a morphism -/
  dag : ∀ {A B : C}, (A ⟶ B) → (B ⟶ A)
  /-- it preserves identities -/
  dag_id : ∀ A : C, dag (𝟙 A) = 𝟙 A
  /-- it reverses composition -/
  dag_comp : ∀ {A B D : C} (φ : A ⟶ B) (ψ : B ⟶ D), dag (φ ≫ ψ) = dag ψ ≫ dag φ
  /-- it is involutive -/
  dag_dag : ∀ {A B : C} (φ : A ⟶ B), dag (dag φ) = φ

namespace BordDir

/-- Reverse a bordism: invert the bijection, keep each path's length. -/
def dagHom {A B : BordDir} (φ : A ⟶ B) : B ⟶ A :=
  mk' (perm φ).symm (fun j => len φ ((perm φ).symm j))

@[simp] lemma perm_dagHom {A B : BordDir} (φ : A ⟶ B) : perm (dagHom φ) = (perm φ).symm := rfl
@[simp] lemma len_dagHom {A B : BordDir} (φ : A ⟶ B) :
    len (dagHom φ) = fun j => len φ ((perm φ).symm j) := rfl

/-- **The dagger on `Bord^dir_1`** (part (a)). -/
def dagger : DaggerStructure BordDir where
  dag := dagHom
  dag_id A := by apply hom_ext <;> rfl
  dag_comp φ ψ := by
    apply hom_ext
    · rfl
    · funext k; simp [Nat.add_comm]
  dag_dag φ := by
    apply hom_ext
    · simp
    · funext i; simp

/-- `f† = f`: the causal step is self-adjoint. -/
@[simp] theorem dagger_f : dagger.dag f = f := by apply hom_ext <;> rfl

/-- `σ† = σ⁻¹` for a pure permutation (all lengths `0`): the dagger of a permutation is its
inverse. -/
theorem dagger_perm {A B : BordDir} (σ : Fin A.n ≃ Fin B.n) :
    (dagger.dag (mk' σ 0 : A ⟶ B)) ≫ (mk' σ 0 : A ⟶ B) = 𝟙 B ∧
      (mk' σ 0 : A ⟶ B) ≫ dagger.dag (mk' σ 0 : A ⟶ B) = 𝟙 A := by
  constructor <;> (apply hom_ext <;> simp [dagger, dagHom]) <;> rfl

/-- The dagger is compatible with the monoidal product. -/
theorem dagger_tensor {A B A' B' : BordDir} (φ : A ⟶ B) (ψ : A' ⟶ B') :
    dagger.dag (φ ⊗ₘ ψ) = dagger.dag φ ⊗ₘ dagger.dag ψ := by
  show dagHom (φ ⊗ₘ ψ) = dagHom φ ⊗ₘ dagHom ψ
  apply hom_ext
  · ext k : 1
    induction k using Fin.addCases <;> simp
  · funext k
    induction k using Fin.addCases <;> simp

/-- The symmetry is unitary: `β† = β⁻¹`. -/
theorem dagger_braiding (A B : BordDir) : dagger.dag (β_ A B).hom = (β_ A B).inv := by
  show dagHom (β_ A B).hom = (β_ A B).inv
  apply hom_ext
  · ext k : 1
    induction k using Fin.addCases <;> simp [Equiv.symm_apply_eq]
  · funext k; simp

/-! ### Uniqueness: every dagger fixes the causal step (part (b)) -/

/-- An anti-multiplicative involution of a monoid preserving `1` maps powers to powers. -/
lemma antihom_pow (D : End x → End x) (hmul : ∀ a b, D (a * b) = D b * D a) (hone : D 1 = 1)
    (a : End x) : ∀ n : ℕ, D (a ^ n) = D a ^ n
  | 0 => by simp [hone]
  | n + 1 => by rw [pow_succ, hmul, antihom_pow D hmul hone a n, ← pow_succ']

/-- **Uniqueness on `End(x)`** (part (b)). Every identity-on-objects, involutive, contravariant
functor on the one-object category `End(x)`, i.e. every map `D : End x → End x` with
`D 1 = 1`, `D (a * b) = D b * D a` and `D (D a) = a`, sends `f` to `f`. -/
theorem endDagger_f (D : End x → End x) (hmul : ∀ a b, D (a * b) = D b * D a)
    (hone : D 1 = 1) (hinv : ∀ a, D (D a) = a) : D (End.of f) = End.of f := by
  obtain ⟨k, hk, -⟩ := end_x_eq_f_pow (D (End.of f))
  have h := hinv (End.of f)
  rw [hk, antihom_pow D hmul hone, hk, ← pow_mul] at h
  have h' := congrArg (fun t => Multiplicative.toAdd (endEquiv t)) h
  simp only [endEquiv_f_pow, toAdd_ofAdd] at h'
  have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right h'
  rw [hk, hk1, pow_one]

end BordDir

open BordDir

/-- **Uniqueness on all of `Bord^dir_1`** (part (b), extended): every dagger structure on
`Bord^dir_1` fixes the causal step, `f† = f`. -/
theorem DaggerStructure.dag_f (Dg : DaggerStructure BordDir) : Dg.dag f = f := by
  have := endDagger_f (fun a => End.of (Dg.dag a.asHom))
    (fun a b => by
      show End.of (Dg.dag (b.asHom ≫ a.asHom)) = End.of (Dg.dag a.asHom ≫ Dg.dag b.asHom)
      rw [Dg.dag_comp])
    (by show End.of (Dg.dag (𝟙 x)) = End.of (𝟙 x); rw [Dg.dag_id])
    (fun a => by show End.of (Dg.dag (Dg.dag a.asHom)) = a; rw [Dg.dag_dag])
  exact congrArg End.asHom this

/-- Consequently every dagger fixes every path `f^n` from the point to itself. -/
theorem DaggerStructure.dag_f_pow (Dg : DaggerStructure BordDir) (n : ℕ) :
    Dg.dag (End.of f ^ n).asHom = (End.of f ^ n).asHom := by
  induction n with
  | zero => exact Dg.dag_id x
  | succ n ih =>
    rw [pow_succ', End.mul_asHom, Dg.dag_comp, ih, Dg.dag_f]
    rw [← End.mul_asHom, ← End.mul_asHom, ← pow_succ, ← pow_succ']

end SRFormal
