/-
# Theorem 4 (P3, Prop 5.4): freeness as an equivalence of categories

For every symmetric monoidal category `C`, evaluation at `(x, f)` is an equivalence between

* `StrongSymFun C`: strong symmetric monoidal functors `Bord^dir_1 ⥤ C`, with monoidal natural
  transformations as morphisms; and
* `EndoPair C`: pairs `(X, e : X ⟶ X)`, with morphisms `g : X ⟶ Y` satisfying `g ≫ e' = e ≫ g`.
-/
import SRFormal.Free.Theorem4

universe v u

namespace SRFormal

open CategoryTheory MonoidalCategory BordDir FreeSym
open Functor.LaxMonoidal Functor.OplaxMonoidal

section EndoPair

variable (C : Type u) [Category.{v} C]

/-- A pair `(X, e)`: an object with an endomorphism. -/
structure EndoPair where
  /-- the object -/
  X : C
  /-- the endomorphism -/
  e : X ⟶ X

variable {C}

/-- Morphisms of pairs: `g : X ⟶ Y` with `g ≫ e' = e ≫ g`. -/
@[ext]
structure EndoPair.Hom (P Q : EndoPair C) where
  /-- the underlying morphism -/
  g : P.X ⟶ Q.X
  /-- it intertwines the endomorphisms -/
  comm : g ≫ Q.e = P.e ≫ g

instance : Category (EndoPair C) where
  Hom := EndoPair.Hom
  id P := ⟨𝟙 P.X, by simp⟩
  comp a b := ⟨a.g ≫ b.g, by rw [Category.assoc, b.comm, ← Category.assoc, a.comm,
    Category.assoc]⟩

@[simp] lemma EndoPair.id_g (P : EndoPair C) : (𝟙 P : P ⟶ P).g = 𝟙 P.X := rfl
@[simp] lemma EndoPair.comp_g {P Q R : EndoPair C} (a : P ⟶ Q) (b : Q ⟶ R) :
    (a ≫ b).g = a.g ≫ b.g := rfl

@[ext] lemma EndoPair.hom_ext {P Q : EndoPair C} {a b : P ⟶ Q} (h : a.g = b.g) : a = b :=
  EndoPair.Hom.ext h

end EndoPair

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Strong symmetric monoidal functors `Bord^dir_1 ⥤ C`. (Between symmetric monoidal categories,
a strong braided monoidal functor is the same as a strong symmetric monoidal functor.) -/
structure StrongSymFun where
  /-- the underlying functor -/
  toFunctor : BordDir ⥤ C
  /-- its strong braided monoidal structure -/
  [braided : toFunctor.Braided]

attribute [instance] StrongSymFun.braided

/-- Morphisms of `StrongSymFun C` are the monoidal natural transformations (the morphisms of
Mathlib's category `LaxBraidedFunctor`). -/
instance : Category (StrongSymFun C) :=
  inferInstanceAs
    (Category (InducedCategory (LaxBraidedFunctor BordDir C)
      (fun F : StrongSymFun C => LaxBraidedFunctor.of F.toFunctor)))

variable {C}

/-- The natural transformation underlying a morphism of `StrongSymFun C`. -/
abbrev StrongSymFun.nt {F G : StrongSymFun C} (α : F ⟶ G) : F.toFunctor ⟶ G.toFunctor :=
  (InducedCategory.Hom.hom α).hom.hom

instance StrongSymFun.nt_isMonoidal {F G : StrongSymFun C} (α : F ⟶ G) :
    NatTrans.IsMonoidal (StrongSymFun.nt α) :=
  (InducedCategory.Hom.hom α).hom.isMonoidal

lemma StrongSymFun.hom_ext {F G : StrongSymFun C} {α β : F ⟶ G}
    (h : StrongSymFun.nt α = StrongSymFun.nt β) : α = β :=
  InducedCategory.hom_ext (LaxBraidedFunctor.hom_ext h)

variable (C)

/-- Evaluation at `(x, f)`: `F ↦ (F x, F f)`, `α ↦ α_x`. -/
def ev : StrongSymFun C ⥤ EndoPair C where
  obj F := ⟨F.toFunctor.obj x, F.toFunctor.map f⟩
  map α := ⟨(StrongSymFun.nt α).app x, ((StrongSymFun.nt α).naturality f).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C}

@[simp] lemma ev_obj_X (F : StrongSymFun C) : ((ev C).obj F).X = F.toFunctor.obj x := rfl
@[simp] lemma ev_obj_e (F : StrongSymFun C) : ((ev C).obj F).e = F.toFunctor.map f := rfl
@[simp] lemma ev_map_g {F G : StrongSymFun C} (α : F ⟶ G) :
    ((ev C).map α).g = (StrongSymFun.nt α).app x := rfl

/-! ### The component of the comparison isomorphism at `x` -/

/-- `(λ_ x).hom` is the identity in `Bord^dir_1`. -/
lemma leftUnitor_x_eq_id : (λ_ x).hom = 𝟙 x := by
  apply hom_ext
  · ext i; rfl
  · rfl

/-- At `x`, the comparison map `(F x)^{⊗1} = 𝟙 ⊗ F x ⟶ F x` is the left unitor. -/
lemma psi_one (F : BordDir ⥤ C) [F.Braided] : (psi F 1).hom = (λ_ (F.obj x)).hom := by
  have h := Functor.LaxMonoidal.left_unitality F x
  rw [leftUnitor_x_eq_id] at h
  erw [F.map_id, Category.comp_id] at h
  exact h.symm

/-- Conjugating `𝟙 ⊗ g` by the comparison maps at `x` gives back `g`. -/
lemma psi_conj (F G : BordDir ⥤ C) [F.Braided] [G.Braided] (g : F.obj x ⟶ G.obj x) :
    (psi F 1).inv ≫ Hf 1 (fun _ => g) ≫ (psi G 1).hom = g := by
  rw [← cancel_epi (psi F 1).hom, Iso.hom_inv_id_assoc, psi_one, psi_one, Hf_succ, Hf_zero,
    id_tensorHom]
  exact leftUnitor_naturality g

/-! ### Transport along a morphism of pairs -/

/-- A morphism of pairs `g : (X, e) ⟶ (Y, e')` induces a monoidal natural transformation
`Zfun X e ⟶ Zfun Y e'` with components `g^{⊗n}`. -/
def ZfunNatTrans {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} (g : X ⟶ Y) (hg : g ≫ e' = e ≫ g) :
    Zfun X e ⟶ Zfun Y e' where
  app A := Hf A.n (fun _ => g)
  naturality _ _ φ := Zfun_transport_natural g hg φ

lemma ZfunNatTrans_isMonoidal {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} (g : X ⟶ Y)
    (hg : g ≫ e' = e ≫ g) : NatTrans.IsMonoidal (ZfunNatTrans g hg) where
  unit := by show 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C); simp
  tensor A B := Zfun_transport_tensor g A.n B.n

/-- The same, as a morphism of braided monoidal functors. -/
def ZfunHom {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} (g : X ⟶ Y) (hg : g ≫ e' = e ≫ g) :
    LaxBraidedFunctor.of (Zfun X e) ⟶ LaxBraidedFunctor.of (Zfun Y e') :=
  InducedCategory.homMk (LaxMonoidalFunctor.Hom.mk (ZfunNatTrans g hg)
    (ZfunNatTrans_isMonoidal g hg))

/-! ### Evaluation is an equivalence -/

instance ev_faithful : (ev C).Faithful where
  map_injective {F G} α β h := by
    have hx : (StrongSymFun.nt α).app x = (StrongSymFun.nt β).app x := congrArg EndoPair.Hom.g h
    apply StrongSymFun.hom_ext
    ext A
    obtain ⟨n⟩ := A
    induction n with
    | zero =>
      have ha := NatTrans.IsMonoidal.unit (τ := StrongSymFun.nt α)
      have hb := NatTrans.IsMonoidal.unit (τ := StrongSymFun.nt β)
      rw [← hb, cancel_epi] at ha
      exact ha
    | succ n ih =>
      have ha := NatTrans.IsMonoidal.tensor (τ := StrongSymFun.nt α) (⟨n⟩ : BordDir) x
      have hb := NatTrans.IsMonoidal.tensor (τ := StrongSymFun.nt β) (⟨n⟩ : BordDir) x
      rw [ih, hx, ← hb, cancel_epi] at ha
      exact ha

instance ev_full : (ev C).Full where
  map_surjective {F G} g := by
    refine ⟨InducedCategory.homMk ((uniqueIso F.toFunctor).inv ≫ ZfunHom g.g g.comm ≫
      (uniqueIso G.toFunctor).hom), ?_⟩
    apply EndoPair.hom_ext
    show (psi F.toFunctor 1).inv ≫ Hf 1 (fun _ => g.g) ≫ (psi G.toFunctor 1).hom = g.g
    exact psi_conj F.toFunctor G.toFunctor g.g

instance ev_essSurj : (ev C).EssSurj where
  mem_essImage P := by
    refine ⟨⟨Zfun P.X P.e⟩, ⟨?_⟩⟩
    exact
      { hom := ⟨(λ_ P.X).hom, by
          show (λ_ P.X).hom ≫ P.e = (Zfun P.X P.e).map f ≫ (λ_ P.X).hom
          rw [Zfun_map_f]; exact (leftUnitor_naturality P.e).symm⟩
        inv := ⟨(λ_ P.X).inv, by
          show (λ_ P.X).inv ≫ (Zfun P.X P.e).map f = P.e ≫ (λ_ P.X).inv
          rw [Zfun_map_f]; exact (leftUnitor_inv_naturality P.e).symm⟩
        hom_inv_id := by ext; simp
        inv_hom_id := by ext; simp }

/-- **Theorem 4, uniqueness, compatible with `j`.** If `F` is a strong symmetric monoidal functor
and `j : F x ≅ X` carries `F f` to `e`, there is a monoidal natural isomorphism
`φ : F ≅ Zfun X e` whose component at `x`, followed by the identification
`λ : Zfun X e (x) = 𝟙 ⊗ X ≅ X`, is exactly `j`. -/
theorem extension_unique_at_x (F : BordDir ⥤ C) [F.Braided] {X : C} (e : X ⟶ X)
    (j : F.obj x ≅ X) (hj : F.map f ≫ j.hom = j.hom ≫ e) :
    ∃ φ : LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of (Zfun X e),
      φ.hom.hom.hom.app x ≫ (λ_ X).hom = j.hom := by
  refine ⟨(uniqueIso F).symm ≪≫ ZfunIso j hj.symm, ?_⟩
  show ((psi F 1).inv ≫ Hf 1 (fun _ => j.hom)) ≫ (λ_ X).hom = j.hom
  rw [Category.assoc]
  rw [← cancel_epi (psi F 1).hom, Iso.hom_inv_id_assoc, psi_one, Hf_succ, Hf_zero, id_tensorHom]
  exact leftUnitor_naturality j.hom

/-- **Theorem 4** (P3 Prop 5.4, the freeness of `Bord^dir_1`). For every symmetric monoidal
category `C`, evaluation at `(x, f)` is an equivalence of categories between strong symmetric
monoidal functors `Bord^dir_1 ⥤ C` (with monoidal natural transformations) and pairs
`(X, e : X ⟶ X)` in `C` (with morphisms `g` satisfying `g ≫ e' = e ≫ g`). -/
theorem ev_isEquivalence : (ev C).IsEquivalence where

/-- The equivalence of Theorem 4, as a bundled equivalence of categories. -/
noncomputable def freenessEquivalence : StrongSymFun C ≌ EndoPair C :=
  @Functor.asEquivalence _ _ _ _ (ev C) ev_isEquivalence

end SRFormal
