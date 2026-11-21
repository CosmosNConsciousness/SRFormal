/-
Copyright (c) 2026. All rights reserved.

# The directed bordism category `Bord^dir_1` (P3, Definition 5.1)

We use a *skeletal* presentation: there is exactly one object `⟨n⟩` for each `n : ℕ`,
standing for the disjoint union `x^{⊗n}` of `n` points.

A morphism `⟨m⟩ ⟶ ⟨n⟩` is a bijection `perm : Fin m ≃ Fin n` (point `i` is joined to point
`perm i`) together with a length `len i : ℕ` for each source point `i` (the number of edges of
the directed path starting at `i`).  A bijection `Fin m ≃ Fin n` exists only when `m = n`, so
`Hom(x^{⊗m}, x^{⊗n})` is empty for `m ≠ n` automatically.

Composition composes the bijections and adds lengths along each matched path.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fintype

namespace SRFormal

open CategoryTheory

/-- Objects of `Bord^dir_1`: the object `⟨n⟩` is the disjoint union of `n` points. -/
@[ext]
structure BordDir : Type where
  /-- the number of points -/
  n : ℕ

namespace BordDir

/-- Morphisms `A ⟶ B` of `Bord^dir_1`: a bijection of the points together with a length for
each source point (the directed path from `i` to `perm i` has `len i` edges). -/
@[ext]
structure Hom (A B : BordDir) : Type where
  /-- the bijection of points: point `i` of the source is joined to point `perm i` -/
  perm : Fin A.n ≃ Fin B.n
  /-- the number of edges of the path starting at source point `i` -/
  len : Fin A.n → ℕ

instance : Category BordDir where
  Hom := Hom
  id A := ⟨Equiv.refl _, 0⟩
  comp φ ψ := ⟨φ.perm.trans ψ.perm, fun i => φ.len i + ψ.len (φ.perm i)⟩
  id_comp φ := by cases φ; apply Hom.ext <;> simp
  comp_id φ := by cases φ; apply Hom.ext <;> simp
  assoc φ ψ χ := by
    apply Hom.ext
    · rfl
    · funext i; simp [Nat.add_assoc]

variable {A B C : BordDir}

/-- Build a morphism from a bijection and a length function. -/
def mk' (perm : Fin A.n ≃ Fin B.n) (len : Fin A.n → ℕ) : A ⟶ B := ⟨perm, len⟩

/-- The bijection underlying a morphism. -/
def perm (φ : A ⟶ B) : Fin A.n ≃ Fin B.n := Hom.perm φ

/-- The lengths underlying a morphism. -/
def len (φ : A ⟶ B) : Fin A.n → ℕ := Hom.len φ

@[simp] lemma perm_mk' (p : Fin A.n ≃ Fin B.n) (l : Fin A.n → ℕ) : perm (mk' p l) = p := rfl
@[simp] lemma len_mk' (p : Fin A.n ≃ Fin B.n) (l : Fin A.n → ℕ) : len (mk' p l) = l := rfl

@[ext]
lemma hom_ext {φ ψ : A ⟶ B} (h₁ : perm φ = perm ψ) (h₂ : len φ = len ψ) : φ = ψ :=
  Hom.ext h₁ h₂

@[simp] lemma perm_id : perm (𝟙 A) = Equiv.refl _ := rfl
@[simp] lemma len_id : len (𝟙 A) = 0 := rfl
@[simp] lemma perm_comp (φ : A ⟶ B) (ψ : B ⟶ C) : perm (φ ≫ ψ) = (perm φ).trans (perm ψ) :=
  rfl
@[simp] lemma len_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    len (φ ≫ ψ) = fun i => len φ i + len ψ (perm φ i) := rfl

@[simp] lemma mk'_perm_len (φ : A ⟶ B) : mk' (perm φ) (len φ) = φ := rfl

/-- The number of points is preserved by every morphism. -/
lemma n_eq_of_hom (φ : A ⟶ B) : A.n = B.n := by
  exact Fin.equiv_iff_eq.mp ⟨perm φ⟩

end BordDir

end SRFormal
