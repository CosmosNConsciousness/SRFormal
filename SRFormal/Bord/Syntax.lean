/-
# The syntax category 𝒟 and its monoidal equivalence with End(x) (P3 Prop 5.3(i), P1 §2.1)

* `Syntax` is 𝒟: the discrete monoidal category on `(ℕ, +, 0)`. Its objects are the natural
  numbers `n` (standing for `x^{⊗n}`), its only morphisms are identities, and `⊗` is addition.
* `EndDisc` is `End_{Bord}(x)` viewed as a discrete monoidal category: objects are the
  endomorphisms `f^n`, only identity morphisms, and `⊗` is the monoid product of `End x`,
  i.e. composition.
* `syntaxEquiv : Syntax ≌ EndDisc` sends `n ↦ f^n`, and it is a *monoidal* equivalence.
-/
import SRFormal.Bord.Theorems
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Functor

namespace SRFormal

open CategoryTheory MonoidalCategory BordDir

/-- The syntax category 𝒟: the discrete monoidal category on `(ℕ, +, 0)`.
Its monoidal structure is Mathlib's `Discrete.addMonoidal`: `⟨m⟩ ⊗ ⟨n⟩ = ⟨m + n⟩`, `𝟙 = ⟨0⟩`. -/
abbrev Syntax : Type := Discrete ℕ

/-- `End_{Bord}(x)` as a discrete monoidal category (Mathlib's `Discrete.monoidal` for the
monoid `End x`): `⟨a⟩ ⊗ ⟨b⟩ = ⟨a * b⟩`, `𝟙 = ⟨1⟩`. -/
abbrev EndDisc : Type := Discrete (End x)

@[simp] lemma Syntax.tensorObj_as (m n : Syntax) : (m ⊗ n).as = m.as + n.as := rfl
@[simp] lemma Syntax.tensorUnit_as : (𝟙_ Syntax).as = 0 := rfl

/-- In `EndDisc` the monoidal product is composition: `a ⊗ b` is "first `b`, then `a`"
(the order is irrelevant here, since `End x` is commutative). -/
lemma EndDisc.tensorObj_asHom (a b : EndDisc) : (a ⊗ b).as.asHom = b.as.asHom ≫ a.as.asHom :=
  rfl
@[simp] lemma EndDisc.tensorUnit_as : (𝟙_ EndDisc).as = 1 := rfl

/-- `n ↦ f^n`, the bijection `ℕ ≃ End x` of Theorem 1. -/
def powEquiv : ℕ ≃ End x := Multiplicative.ofAdd.trans endEquiv.symm.toEquiv

@[simp] lemma powEquiv_apply (n : ℕ) : powEquiv n = End.of f ^ n := by
  show endEquiv.symm (Multiplicative.ofAdd n) = _
  rw [MulEquiv.symm_apply_eq, endEquiv_f_pow]

@[simp] lemma powEquiv_symm_apply (φ : End x) :
    powEquiv.symm φ = Multiplicative.toAdd (endEquiv φ) := rfl

/-- The equivalence of categories `𝒟 ≌ End(x)`, `n ↦ f^n`. -/
def syntaxEquiv : Syntax ≌ EndDisc := Discrete.equivalence powEquiv

@[simp] lemma syntaxEquiv_functor_obj (n : ℕ) :
    syntaxEquiv.functor.obj ⟨n⟩ = ⟨End.of f ^ n⟩ := by
  show Discrete.mk (powEquiv n) = _
  rw [powEquiv_apply]

/-- The functor `𝒟 ⥤ End(x)` is (strong) monoidal: `f^0 = 1` and `f^{m+n} = f^m * f^n`. -/
instance syntaxEquiv_functor_monoidal : syntaxEquiv.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (by
        show (Discrete.mk 1 : EndDisc) = Discrete.mk (powEquiv 0)
        rw [powEquiv_apply, pow_zero])
      μIso := fun m n => eqToIso (by
        show (Discrete.mk (powEquiv m.as * powEquiv n.as) : EndDisc) =
          Discrete.mk (powEquiv (m.as + n.as))
        rw [powEquiv_apply, powEquiv_apply, powEquiv_apply, pow_add])
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

/-- The inverse functor `End(x) ⥤ 𝒟` (`φ ↦ length of φ`) is (strong) monoidal. -/
instance syntaxEquiv_inverse_monoidal : syntaxEquiv.inverse.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (by
        show (Discrete.mk 0 : Syntax) = Discrete.mk (powEquiv.symm 1)
        rw [powEquiv_symm_apply, map_one, toAdd_one])
      μIso := fun a b => eqToIso (by
        show (Discrete.mk (powEquiv.symm a.as + powEquiv.symm b.as) : Syntax) =
          Discrete.mk (powEquiv.symm (a.as * b.as))
        rw [powEquiv_symm_apply, powEquiv_symm_apply, powEquiv_symm_apply, map_mul, toAdd_mul])
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

/-- **𝒟 ≃ End(x) as monoidal categories** (P3 Prop 5.3(i), second half). The equivalence
`syntaxEquiv` is a monoidal equivalence: its unit and counit are compatible with the monoidal
structures of both functors. -/
theorem syntaxEquiv_isMonoidal : syntaxEquiv.IsMonoidal where
  leftAdjoint_ε := Subsingleton.elim _ _
  leftAdjoint_μ _ _ := Subsingleton.elim _ _

end SRFormal
