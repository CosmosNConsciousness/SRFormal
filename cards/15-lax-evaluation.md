# Card 15 — The lax evaluation, and why it is not strong

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P4 Thm 8.1, second part ("lax monoidal for concatenation … not essentially
surjective"). Stage 2 brief, C3.

**Lean file:** `SRFormal/Tower/LaxEvaluation.lean`

## Paper statement (plain language)

Evaluation sends a word ω to the category of objects over its classifier. Two independent
evaluations combine into one for the concatenated word: take the product of an object over
cls ω₁ and an object over cls ω₂. This is associative and unital up to isomorphism, so
evaluation is lax monoidal for concatenation. It is not strong: not every object over the
concatenated classifier is such a product.

## Lean statements

```lean
variable [CartesianMonoidalCategory V] (a : C → V)

abbrev Lev (ω : Discrete (FreeMonoid C)) := Over ((cls a).obj ω)            -- F(ω)
def extProd (ω₁ ω₂) : Lev a ω₁ × Lev a ω₂ ⥤ Lev a (ω₁ ⊗ ω₂)
    -- (X₁, X₂) ↦ (X₁ × X₂ ⟶ cls ω₁ × cls ω₂ ⟶[μ] cls (ω₁ ω₂))
abbrev levMap (φ : ω ⟶ ω') : Lev a ω ⥤ Lev a ω'                          -- transport
def levUnit : Lev a (𝟙_ _)                                                -- 𝟙 over cls []

def extProdAssoc (ω₁ ω₂ ω₃) :
    (extProd ω₁ ω₂).prod (𝟭 _) ⋙ extProd (ω₁ ⊗ ω₂) ω₃ ⋙ levMap (α_ ω₁ ω₂ ω₃).hom ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (extProd ω₂ ω₃) ⋙ extProd ω₁ (ω₂ ⊗ ω₃)
def extProdLeftUnit (ω) :
    (const levUnit).prod' (𝟭 _) ⋙ extProd (𝟙_ _) ω ⋙ levMap (λ_ ω).hom ≅ 𝟭 (Lev a ω)
def extProdRightUnit (ω) :
    (𝟭 _).prod' (const levUnit) ⋙ extProd ω (𝟙_ _) ⋙ levMap (ρ_ ω).hom ≅ 𝟭 (Lev a ω)

-- coherence: the total category (pairs (ω, X), X over cls ω) is monoidal under extProd
structure Tot where  ω : Discrete (FreeMonoid C);  X : Lev a ω
instance Tot.monoidal : MonoidalCategory (Tot a)     -- Monoidal.induced along Tot ⥤ V × V
lemma Tot.tensorObj_X (P Q) : (P ⊗ Q).X = (extProd a P.ω Q.ω).obj (P.X, Q.X)
lemma Tot.associator_hom_top (P Q R) :
    (α_ P Q R).hom.top = ((extProdAssoc a P.ω Q.ω R.ω).app ((P.X, Q.X), R.X)).hom.left
lemma Tot.associator_hom_base (P Q R) : (α_ P Q R).hom.base = (cls a).map (α_ P.ω Q.ω R.ω).hom
theorem Tot.pentagon (P Q R S : Tot a) :
    (α_ P Q R).hom ▷ S ≫ (α_ P (Q ⊗ R) S).hom ≫ P ◁ (α_ Q R S).hom =
      (α_ (P ⊗ Q) R S).hom ≫ (α_ P Q (R ⊗ S)).hom
theorem Tot.triangle (P Q : Tot a) :
    (α_ P (𝟙_ _) Q).hom ≫ P ◁ (λ_ Q).hom = (ρ_ P).hom ▷ Q

-- in V = Type, one letter with classifier Bool, the one-letter word w1:
theorem extProd_not_essSurj : ¬ (extProd boolLetter w1 w1).EssSurj
```

* `extProd` is the laxator. Its associativity and unit laws hold up to the natural
  isomorphisms `extProdAssoc`, `extProdLeftUnit` and `extProdRightUnit`. Their components are
  the associator and unitors of V, and their compatibility with the base maps is exactly the
  monoidality of `cls` (card 12).
* **Coherence ("coherent" in P4 Thm 8.1).** The slices for all words are assembled into one
  *total category* `Tot a`: an object is a word ω with an object X over cls ω, and a morphism
  is a commutative square. The external product makes `Tot a` a monoidal category. Its
  associator and unitors are exactly `extProdAssoc`, `extProdLeftUnit`, `extProdRightUnit` on
  total objects, and cls of the word associators and unitors on classifiers
  (`associator_hom_top`, `associator_hom_base`, …). So `Tot.pentagon` and `Tot.triangle` are
  the pentagon and triangle laws for the external product, with the transports along words
  carried by the classifier component. They are **derived** from the coherence of V × V, along
  the faithful functor (ω, X) ↦ (X.left, cls ω) (Mathlib's `Monoidal.induced`). On the
  classifier component the external product is the tensor of V transported along μ.
* **The counterexample.** Take the diagonal Bool → Bool × Bool as an object over
  cls w1 × cls w1. If it were isomorphic to X₁ × X₂, pick points of X₁ × X₂ over (true, true)
  and over (false, false). Mixing their coordinates gives a point of X₁ × X₂ over
  (true, false), but the diagonal has no point there. So the external product is not
  essentially surjective, and the evaluation is lax but not strong.

## Differences from the paper

1. **Explicit data instead of a lax monoidal functor into Cat.** Mathlib's monoidal structure on
   `Cat` is strict: the laws of a lax monoidal functor into it are equalities of functors. Here
   the triple products (X₁ × X₂) × X₃ and X₁ × (X₂ × X₃) are different objects of V. So the
   associativity law can hold only up to isomorphism, and a lax monoidal functor into Cat in
   Mathlib's sense does not exist. As the brief allows, I give explicit data plus coherence
   isomorphisms.
2. **Coherence is stated in the total category.** The pentagon and triangle are proved in
   `Tot a`, where all words live in one category. Stating them separately inside the individual
   slices Over(cls ω) would require explicit transport functors between slices for every
   rebracketing of words. In `Tot a` these transports are the classifier components cls(α),
   cls(λ), cls(ρ). A morphism of `Tot a` may use any map of classifiers, not only maps of the
   form cls(φ), so `Tot a` is the full subcategory of commutative squares in V whose bottom
   edges join classifiers.
3. **The counterexample is the simplest case.** V = Type, one letter, a(c) = Bool, and the word
   w1 concatenated with itself. It shows non-essential-surjectivity for this word pair, which is
   what "not essentially surjective" requires. It is not a claim about every pair of words.
4. **No accumulated data.** The relational obstruction, i.e. when the laxator fails to be
   invertible on the data the tower has accumulated, is out of scope. So are Π, Γ and the base
   topos.

**Sign-off:** ☐ approved ☐ changes requested
