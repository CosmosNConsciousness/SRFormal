/-
# C3. The lax evaluation (P4 Thm 8.1, second part)

`F(ω) = Over (cls ω)`. The external product

  `Over (cls ω₁) × Over (cls ω₂) ⥤ Over (cls (ω₁ ω₂))`,  `(X₁, X₂) ↦ X₁ × X₂` transported along `μ`,

satisfies the associativity and unit laws up to natural isomorphism. (Mathlib's monoidal
structure on `Cat` is strict, i.e. its laws are equalities of functors, which fail here,
since `(X₁ × X₂) × X₃ ≠ X₁ × (X₂ × X₃)` as objects. So we give explicit data plus coherence
isomorphisms.)

In `V = Type` the external product is not essentially surjective: the diagonal
`Bool ⟶ Bool × Bool` lies over the product but is not a product of an object over each factor.
-/
import SRFormal.Generative.Classifier
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.EssentialImage

universe v u

namespace SRFormal

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

section general

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {C : Type*} (a : C → V)

/-- The value of the lax evaluation at a word: the slice over its classifier. -/
abbrev Lev (ω : Discrete (FreeMonoid C)) : Type _ := Over ((cls a).obj ω)

/-- **The external product** `Over (cls ω₁) × Over (cls ω₂) ⥤ Over (cls (ω₁ ω₂))`. -/
def extProd (ω₁ ω₂ : Discrete (FreeMonoid C)) : Lev a ω₁ × Lev a ω₂ ⥤ Lev a (ω₁ ⊗ ω₂) where
  obj P := Over.mk ((P.1.hom ⊗ₘ P.2.hom) ≫ μ (cls a) ω₁ ω₂)
  map {X Y} g := Over.homMk (g.1.left ⊗ₘ g.2.left) (by
    show (g.1.left ⊗ₘ g.2.left) ≫ ((Y.1.hom ⊗ₘ Y.2.hom) ≫ μ (cls a) ω₁ ω₂) =
      (X.1.hom ⊗ₘ X.2.hom) ≫ μ (cls a) ω₁ ω₂
    rw [← Category.assoc, tensorHom_comp_tensorHom, Over.w, Over.w])
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

@[simp] lemma extProd_obj_left (ω₁ ω₂ : Discrete (FreeMonoid C)) (P : Lev a ω₁ × Lev a ω₂) :
    ((extProd a ω₁ ω₂).obj P).left = P.1.left ⊗ P.2.left := rfl
@[simp] lemma extProd_obj_hom (ω₁ ω₂ : Discrete (FreeMonoid C)) (P : Lev a ω₁ × Lev a ω₂) :
    ((extProd a ω₁ ω₂).obj P).hom = (P.1.hom ⊗ₘ P.2.hom) ≫ μ (cls a) ω₁ ω₂ := rfl
@[simp] lemma extProd_map_left (ω₁ ω₂ : Discrete (FreeMonoid C)) {P Q : Lev a ω₁ × Lev a ω₂}
    (g : P ⟶ Q) : ((extProd a ω₁ ω₂).map g).left = g.1.left ⊗ₘ g.2.left := rfl

/-- Transport along a morphism of words (an equality in the discrete category). -/
abbrev levMap {ω ω' : Discrete (FreeMonoid C)} (φ : ω ⟶ ω') : Lev a ω ⥤ Lev a ω' :=
  Over.map ((cls a).map φ)

/-- The unit object of the lax evaluation: `ε : 𝟙 ⟶ cls (empty word)`. -/
def levUnit : Lev a (𝟙_ _) := Over.mk (ε (cls a))

lemma comp_tensorHom' {X Y Z W W' : V} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ W') :
    ((f ≫ g) ⊗ₘ h) = (f ⊗ₘ h) ≫ (g ▷ W') := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

lemma tensorHom_comp' {X Y Z W W' : V} (h : W ⟶ W') (f : X ⟶ Y) (g : Y ⟶ Z) :
    (h ⊗ₘ (f ≫ g)) = (h ⊗ₘ f) ≫ (W' ◁ g) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- **Associativity up to natural isomorphism.** Both ways of forming a triple external product
agree after transporting along the associator of words. -/
def extProdAssoc (ω₁ ω₂ ω₃ : Discrete (FreeMonoid C)) :
    (extProd a ω₁ ω₂).prod (𝟭 _) ⋙ extProd a (ω₁ ⊗ ω₂) ω₃ ⋙ levMap a (α_ ω₁ ω₂ ω₃).hom ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (extProd a ω₂ ω₃) ⋙ extProd a ω₁ (ω₂ ⊗ ω₃) :=
  NatIso.ofComponents
    (fun P => Over.isoMk (α_ P.1.1.left P.1.2.left P.2.left) (by
      show (α_ P.1.1.left P.1.2.left P.2.left).hom ≫
          ((P.1.1.hom ⊗ₘ ((P.1.2.hom ⊗ₘ P.2.hom) ≫ μ (cls a) ω₂ ω₃)) ≫
            μ (cls a) ω₁ (ω₂ ⊗ ω₃)) =
        ((((P.1.1.hom ⊗ₘ P.1.2.hom) ≫ μ (cls a) ω₁ ω₂) ⊗ₘ P.2.hom) ≫
          μ (cls a) (ω₁ ⊗ ω₂) ω₃) ≫ (cls a).map (α_ ω₁ ω₂ ω₃).hom
      rw [tensorHom_comp', comp_tensorHom']
      simp only [Category.assoc]
      rw [Functor.LaxMonoidal.associativity, associator_naturality_assoc]))
    (fun g => by
      ext
      simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, Over.comp_left,
        Over.map_map_left, extProd_map_left, prod.associator_map]
      exact associator_naturality _ _ _)

/-- **Left unit law up to natural isomorphism.** -/
def extProdLeftUnit (ω : Discrete (FreeMonoid C)) :
    ((Functor.const _).obj (levUnit a)).prod' (𝟭 _) ⋙ extProd a (𝟙_ _) ω ⋙
      levMap a (λ_ ω).hom ≅ 𝟭 (Lev a ω) :=
  NatIso.ofComponents
    (fun X => Over.isoMk (λ_ X.left) (by
      show (λ_ X.left).hom ≫ X.hom =
        ((ε (cls a) ⊗ₘ X.hom) ≫ μ (cls a) (𝟙_ _) ω) ≫ (cls a).map (λ_ ω).hom
      rw [tensorHom_def', Category.assoc, Category.assoc, ← Functor.LaxMonoidal.left_unitality]
      exact (leftUnitor_naturality _).symm))
    (fun {X Y} g => by
      ext
      show (𝟙 (𝟙_ V) ⊗ₘ g.left) ≫ (λ_ Y.left).hom = (λ_ X.left).hom ≫ g.left
      rw [id_tensorHom]
      exact leftUnitor_naturality _)

/-- **Right unit law up to natural isomorphism.** -/
def extProdRightUnit (ω : Discrete (FreeMonoid C)) :
    (𝟭 _).prod' ((Functor.const _).obj (levUnit a)) ⋙ extProd a ω (𝟙_ _) ⋙
      levMap a (ρ_ ω).hom ≅ 𝟭 (Lev a ω) :=
  NatIso.ofComponents
    (fun X => Over.isoMk (ρ_ X.left) (by
      show (ρ_ X.left).hom ≫ X.hom =
        ((X.hom ⊗ₘ ε (cls a)) ≫ μ (cls a) ω (𝟙_ _)) ≫ (cls a).map (ρ_ ω).hom
      rw [tensorHom_def, Category.assoc, Category.assoc, ← Functor.LaxMonoidal.right_unitality]
      exact (rightUnitor_naturality _).symm))
    (fun {X Y} g => by
      ext
      show (g.left ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ Y.left).hom = (ρ_ X.left).hom ≫ g.left
      rw [tensorHom_id]
      exact rightUnitor_naturality _)

end general

/-! ### The external product is not essentially surjective (`V = Type`) -/

section counterexample

/-- One letter, whose classifier is `Bool`. -/
def boolLetter : Unit → Type := fun _ => Bool

/-- The one-letter word. -/
def w1 : Discrete (FreeMonoid Unit) := ⟨FreeMonoid.of ()⟩

/-- The diagonal `Bool ⟶ cls w1 ⊗ cls w1`, `b ↦ ((b, *), (b, *))`. -/
def diagHom : Bool ⟶ (cls boolLetter).obj w1 ⊗ (cls boolLetter).obj w1 :=
  TypeCat.ofHom (fun b => ((b, PUnit.unit), (b, PUnit.unit)))

/-- The diagonal as an object over the classifier of the two-letter word. -/
def diagObj : Lev boolLetter (w1 ⊗ w1) := Over.mk (diagHom ≫ μ (cls boolLetter) w1 w1)

/-- **The external product is not essentially surjective** (P4 Thm 8.1, second part). The
diagonal over `cls w1 × cls w1` is not isomorphic to an external product `X₁ × X₂`. -/
theorem extProd_not_essSurj : ¬ (extProd boolLetter w1 w1).EssSurj := by
  intro hs
  obtain ⟨P, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (extProd boolLetter w1 w1) diagObj
  have hμ : Mono (μ (cls boolLetter) w1 w1) := by
    have := cls_μ_isIso boolLetter w1 w1; infer_instance
  -- the squares of `e.hom` and `e.inv`, with `μ` cancelled
  let eh : P.1.left ⊗ P.2.left ⟶ Bool := e.hom.left
  let ei : Bool ⟶ P.1.left ⊗ P.2.left := e.inv.left
  have hhom : eh ≫ diagHom = P.1.hom ⊗ₘ P.2.hom := by
    have h := Over.w e.hom
    apply (cancel_mono (μ (cls boolLetter) w1 w1)).mp
    rw [Category.assoc]
    exact h
  have hinv : ei ≫ (P.1.hom ⊗ₘ P.2.hom) = diagHom := by
    have h := Over.w e.inv
    apply (cancel_mono (μ (cls boolLetter) w1 w1)).mp
    rw [Category.assoc]
    exact h
  -- a point over `(true, true)` and a point over `(false, false)`
  set p := ei true
  set q := ei false
  have hp : (P.1.hom p.1).1 = true := congrArg (fun f => (f true).1.1) hinv
  have hq : (P.2.hom q.2).1 = false := congrArg (fun f => (f false).2.1) hinv
  -- the mixed point `(p₁, q₂)` would lie over `(true, false)`, which the diagonal misses
  have h1 : eh (p.1, q.2) = (P.1.hom p.1).1 := congrArg (fun f => (f (p.1, q.2)).1.1) hhom
  have h2 : eh (p.1, q.2) = (P.2.hom q.2).1 := congrArg (fun f => (f (p.1, q.2)).2.1) hhom
  rw [hp] at h1
  rw [hq] at h2
  exact absurd (h1.symm.trans h2) (by decide)

end counterexample

end SRFormal
