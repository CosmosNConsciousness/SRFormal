/-
# Basic theorems about `Bord^dir_1` (P3, Prop 5.3, Cor 5.5, Cor 5.6)

* Theorem 1 (Prop 5.3(i)): `End(x) ≅ (ℕ, +, 0)` as monoids, with `f^k ↦ k`.
* Theorem 2 (Prop 5.3(ii), Cor 5.5(i)): `f` has no inverse; `End(x)` is not a group.
* Theorem 3 (Prop 5.3(iii), Cor 5.5(iii)): `Hom(x^{⊗m}, x^{⊗n}) = ∅` for `m ≠ n`;
  `Hom(𝟙, y ⊗ x) = ∅`; `x` has no left or right dual.
* Theorem 5 (Cor 5.6): `Z(f^n) = Z(f)^n`.
-/
import SRFormal.Bord.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Nat.TypeTags
import Mathlib.Algebra.Group.Units.Basic

namespace SRFormal

open CategoryTheory MonoidalCategory

namespace BordDir

/-- The one-point object `x`. -/
abbrev x : BordDir := ⟨1⟩

/-- The elementary causal interval `f : x ⟶ x`: the identity bijection of the single point,
with a path of length `1`. -/
def f : x ⟶ x := mk' (Equiv.refl _) (fun _ => 1)

/-- The tensor power `x^{⊗n}`, defined by `x^{⊗0} = 𝟙` and `x^{⊗(n+1)} = x^{⊗n} ⊗ x`. -/
def xPow : ℕ → BordDir
  | 0 => 𝟙_ BordDir
  | n + 1 => xPow n ⊗ x

/-- In the skeletal presentation, `x^{⊗n}` is literally the object `⟨n⟩`. -/
@[simp] lemma xPow_eq (n : ℕ) : xPow n = ⟨n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xPow, ih]; rfl

/-- Every object of `Bord^dir_1` is a tensor power of `x`. -/
lemma eq_xPow (A : BordDir) : A = xPow A.n := by simp

/-! ## Theorem 1: `End(x) ≅ (ℕ, +, 0)` -/

/-- A morphism `x ⟶ x` is determined by its length (there is only one bijection of one
point). -/
lemma hom_x_ext {φ ψ : x ⟶ x} (h : len φ 0 = len ψ 0) : φ = ψ := by
  apply hom_ext
  · exact Subsingleton.elim _ _
  · funext i; rw [Subsingleton.elim i 0]; exact h

/-- **Theorem 1** (P3 Prop 5.3(i)). The endomorphism monoid of `x` is isomorphic to the
additive monoid `(ℕ, +, 0)`, written multiplicatively as `Multiplicative ℕ`.
The isomorphism sends a path to its length. -/
def endEquiv : End x ≃* Multiplicative ℕ where
  toFun φ := Multiplicative.ofAdd (len φ.asHom 0)
  invFun k := End.of (mk' (Equiv.refl _) (fun _ => k.toAdd))
  left_inv φ := by
    ext1
    exact hom_x_ext (by simp)
  right_inv k := by simp
  map_mul' φ ψ := by
    simp only [End.mul_asHom, len_comp]
    rw [Subsingleton.elim (perm ψ.asHom 0) 0, add_comm]
    rfl

@[simp] lemma endEquiv_apply (φ : End x) :
    endEquiv φ = Multiplicative.ofAdd (len φ.asHom 0) := rfl

/-- Theorem 1, the correspondence `f^k ↦ k`. -/
@[simp] lemma endEquiv_f_pow (k : ℕ) :
    endEquiv (End.of f ^ k) = Multiplicative.ofAdd k := by
  rw [map_pow]
  simp [f]
  rw [← ofAdd_nsmul, smul_eq_mul, mul_one]

/-- Theorem 1, restated: every endomorphism of `x` is `f^k` for exactly one `k`. -/
theorem end_x_eq_f_pow (φ : End x) : ∃! k : ℕ, φ = End.of f ^ k := by
  refine ⟨len φ.asHom 0, ?_, ?_⟩
  · apply endEquiv.injective
    rw [endEquiv_f_pow, endEquiv_apply]
  · intro k hk
    have := congrArg endEquiv hk
    rw [endEquiv_f_pow, endEquiv_apply] at this
    exact (Multiplicative.ofAdd.injective this).symm

/-! ## Theorem 2: `f` has no inverse; `End(x)` is not a group -/

/-- The units of `End(x)` are trivial: only the identity is invertible. -/
theorem isUnit_end_x_iff (φ : End x) : IsUnit φ ↔ φ = 1 := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := h.exists_right_inv
    have := congrArg (fun t => Multiplicative.toAdd (endEquiv t)) hψ
    simp only [map_mul, map_one, toAdd_mul, toAdd_one, endEquiv_apply, toAdd_ofAdd] at this
    apply endEquiv.injective
    simp only [endEquiv_apply, map_one]
    rw [show len φ.asHom 0 = 0 by omega]
    rfl
  · rintro rfl; exact isUnit_one

/-- **Theorem 2** (P3 Prop 5.3(ii)). `f` has no inverse in `Bord^dir_1`. -/
theorem f_not_isIso : ¬ IsIso f := by
  intro h
  have hu : IsUnit (End.of f) := by
    refine ⟨⟨End.of f, End.of (inv f), ?_, ?_⟩, rfl⟩ <;> ext1 <;> simp
  rw [isUnit_end_x_iff] at hu
  have := congrArg endEquiv hu
  simp [f] at this

/-- **Theorem 2** (P3 Prop 5.3(ii), Cor 5.5(i)). `End(x)` is not a group: there is no group
structure on `End x` whose underlying monoid is the composition monoid. -/
theorem end_x_not_group : ¬ ∃ G : Group (End x), G.toMonoid = End.monoid := by
  rintro ⟨G, hG⟩
  have key : ∀ φ : End x, @IsUnit (End x) G.toMonoid φ := fun φ => @Group.isUnit _ G φ
  rw [hG] at key
  have h1 := (isUnit_end_x_iff _).mp (key (End.of f))
  have h2 := congrArg endEquiv h1
  simp [f] at h2

/-! ## Theorem 3: no morphisms change the number of points; no duals -/

/-- Morphisms between objects with different numbers of points do not exist. -/
theorem isEmpty_hom_of_ne {A B : BordDir} (h : A.n ≠ B.n) : IsEmpty (A ⟶ B) :=
  ⟨fun φ => h (n_eq_of_hom φ)⟩

/-- **Theorem 3** (P3 Prop 5.3(iii)). `Hom(x^{⊗m}, x^{⊗n})` is empty when `m ≠ n`. -/
theorem isEmpty_hom_xPow {m n : ℕ} (h : m ≠ n) : IsEmpty (xPow m ⟶ xPow n) := by
  simp only [xPow_eq]; exact isEmpty_hom_of_ne h

/-- **Theorem 3** (P3 Cor 5.5(iii)). `Hom(𝟙, y ⊗ x)` is empty for every object `y`. -/
theorem isEmpty_hom_unit_tensor_x (y : BordDir) : IsEmpty (𝟙_ BordDir ⟶ y ⊗ x) :=
  isEmpty_hom_of_ne (by simp [x])

/-- Likewise `Hom(𝟙, x ⊗ y)` is empty for every object `y`. -/
theorem isEmpty_hom_unit_x_tensor (y : BordDir) : IsEmpty (𝟙_ BordDir ⟶ x ⊗ y) :=
  isEmpty_hom_of_ne (by simp [x]; omega)

/-- There is no exact pairing `(y, x)` (coevaluation `𝟙 ⟶ y ⊗ x`) for any `y`. -/
theorem isEmpty_exactPairing_left (y : BordDir) : IsEmpty (ExactPairing y x) :=
  ⟨fun P => (isEmpty_hom_unit_tensor_x y).false P.coevaluation'⟩

/-- There is no exact pairing `(x, y)` (coevaluation `𝟙 ⟶ x ⊗ y`) for any `y`. -/
theorem isEmpty_exactPairing_right (y : BordDir) : IsEmpty (ExactPairing x y) :=
  ⟨fun P => (isEmpty_hom_unit_x_tensor y).false P.coevaluation'⟩

/-- **Theorem 3** (P3 Cor 5.5(iii)). `x` has no left dual. -/
theorem isEmpty_hasLeftDual_x : IsEmpty (HasLeftDual x) :=
  ⟨fun D => (isEmpty_exactPairing_left D.leftDual).false D.exact⟩

/-- **Theorem 3** (P3 Cor 5.5(iii)). `x` has no right dual. -/
theorem isEmpty_hasRightDual_x : IsEmpty (HasRightDual x) :=
  ⟨fun D => (isEmpty_exactPairing_right D.rightDual).false D.exact⟩

/-! ## Theorem 5: `Z(f^n) = Z(f)^n` -/

/-- **Theorem 5** (P3 Cor 5.6). For every functor `Z` out of `Bord^dir_1` (in particular every
strong symmetric monoidal functor), `Z(f^n) = Z(f)^n`. -/
theorem map_f_pow {C : Type*} [Category* C] (Z : BordDir ⥤ C) (n : ℕ) :
    Z.map (End.of f ^ n).asHom = (End.of (Z.map f) ^ n).asHom := by
  have := map_pow (Z.mapEnd (X := x)) (End.of f) n
  exact congrArg End.asHom this

end BordDir

end SRFormal
