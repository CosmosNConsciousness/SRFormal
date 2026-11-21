/-
# Theorem 4 (P3, Prop 5.4), first part: existence and uniqueness of the extension

For every symmetric monoidal category `C` and every pair `(X, e : X ⟶ X)`:

* (existence) there is a strong symmetric monoidal functor `Z : Bord^dir_1 ⥤ C` together with an
  isomorphism `Z(x) ≅ X` carrying `Z(f)` to `e`;
* (uniqueness) any strong symmetric monoidal functor `F` with an isomorphism `F(x) ≅ X`
  carrying `F(f)` to `e` is isomorphic to `Z` as a (braided) monoidal functor.
-/
import SRFormal.Free.Uniqueness

universe v u

namespace SRFormal

namespace FreeSym

open CategoryTheory MonoidalCategory PermFin Equiv BordDir
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

set_option linter.unusedSectionVars false

/-! ### Transport of `Zfun` along an isomorphism of pairs -/

lemma epow_comm {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} (g : X ⟶ Y) (hg : g ≫ e' = e ≫ g) :
    ∀ k : ℕ, epow e k ≫ g = g ≫ epow e' k
  | 0 => by simp
  | k + 1 => by
    rw [epow_succ, epow_succ, Category.assoc, ← hg, ← Category.assoc, epow_comm g hg k,
      Category.assoc]

lemma Zfun_transport_natural {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} (g : X ⟶ Y)
    (hg : g ≫ e' = e ≫ g) {A B : BordDir} (φ : A ⟶ B) :
    (Zfun X e).map φ ≫ Hf B.n (fun _ => g) = Hf A.n (fun _ => g) ≫ (Zfun Y e').map φ := by
  rw [Zfun_map, Zfun_map]
  show (E e (len φ) ≫ Pc X (perm φ)) ≫ Hf B.n (fun _ => g) =
    Hf A.n (fun _ => g) ≫ (E e' (len φ) ≫ Pc Y (perm φ))
  rw [Category.assoc, Pc_natural, ← Category.assoc, ← Category.assoc, E, E, Hf_comp, Hf_comp]
  congr 2
  funext i
  exact epow_comm g hg _

lemma Zfun_transport_tensor {X Y : C} (g : X ⟶ Y) (m n : ℕ) :
    (μ X m n).hom ≫ Hf (m + n) (fun _ => g) =
      (Hf m (fun _ => g) ⊗ₘ Hf n (fun _ => g)) ≫ (μ Y m n).hom :=
  Hf_block m n _

/-- `g^{⊗n}` as an isomorphism. -/
def HfIso {X Y : C} (g : X ≅ Y) (n : ℕ) : T X n ≅ T Y n where
  hom := Hf n (fun _ => g.hom)
  inv := Hf n (fun _ => g.inv)
  hom_inv_id := by rw [Hf_comp]; simp
  inv_hom_id := by rw [Hf_comp]; simp

/-- An isomorphism of pairs `(X, e) ≅ (Y, e')` induces a monoidal isomorphism
`Zfun X e ≅ Zfun Y e'`. -/
def ZfunIso {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} (g : X ≅ Y) (hg : g.hom ≫ e' = e ≫ g.hom) :
    LaxBraidedFunctor.of (Zfun X e) ≅ LaxBraidedFunctor.of (Zfun Y e') :=
  LaxBraidedFunctor.isoOfComponents
    (fun A => HfIso g A.n)
    (fun φ => Zfun_transport_natural g.hom hg φ)
    (by show 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C); simp)
    (fun A B => Zfun_transport_tensor g.hom A.n B.n)

/-! ### The comparison isomorphism `F ≅ Zfun (F x) (F f)` -/

/-- Every strong braided monoidal functor `F` out of `Bord^dir_1` is isomorphic, as a braided
monoidal functor, to `Zfun (F x) (F f)`. -/
def uniqueIso (F : BordDir ⥤ C) [F.Braided] :
    LaxBraidedFunctor.of (Zfun (F.obj x) (F.map f)) ≅ LaxBraidedFunctor.of F :=
  LaxBraidedFunctor.isoOfComponents (fun A => psi F A.n) (fun φ => psi_natural F φ)
    (by show 𝟙 (𝟙_ C) ≫ ε F = ε F; simp)
    (fun A B => psi_tensor F A.n B.n)

end FreeSym

open CategoryTheory MonoidalCategory BordDir FreeSym

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- **Theorem 4, existence** (P3 Prop 5.4). Every pair `(X, e : X ⟶ X)` in a symmetric monoidal
category extends to a strong symmetric monoidal functor `Z : Bord^dir_1 ⥤ C`: there is an
isomorphism `i : Z x ≅ X` with `Z f ≫ i = i ≫ e`. -/
theorem extension_exists (X : C) (e : X ⟶ X) :
    ∃ (Z : BordDir ⥤ C) (_ : Z.Braided) (i : Z.obj x ≅ X), Z.map f ≫ i.hom = i.hom ≫ e :=
  ⟨Zfun X e, inferInstance, λ_ X, by rw [Zfun_map_f]; exact leftUnitor_naturality e⟩

/-- **Theorem 4, uniqueness** (P3 Prop 5.4). If `F` is a strong symmetric monoidal functor and
`j : F x ≅ X` carries `F f` to `e`, then `F` is isomorphic to `Zfun X e` as a braided monoidal
functor (a monoidal natural isomorphism). In particular any two extensions of `(X, e)` are
monoidally isomorphic. -/
theorem extension_unique (F : BordDir ⥤ C) [F.Braided] {X : C} (e : X ⟶ X)
    (j : F.obj x ≅ X) (hj : F.map f ≫ j.hom = j.hom ≫ e) :
    Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of (Zfun X e)) :=
  ⟨(uniqueIso F).symm ≪≫ ZfunIso j hj.symm⟩

/-- Uniqueness, two-functor form: two strong symmetric monoidal functors that agree on `(x, f)`
up to an isomorphism are monoidally isomorphic. -/
theorem extensions_iso (F G : BordDir ⥤ C) [F.Braided] [G.Braided]
    (j : F.obj x ≅ G.obj x) (hj : F.map f ≫ j.hom = j.hom ≫ G.map f) :
    Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of G) :=
  ⟨(uniqueIso F).symm ≪≫ ZfunIso j hj.symm ≪≫ uniqueIso G⟩

end SRFormal
