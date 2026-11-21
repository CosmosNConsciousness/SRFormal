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

-- in V = Type, one letter with classifier Bool, the one-letter word w1:
theorem extProd_not_essSurj : ¬ (extProd boolLetter w1 w1).EssSurj
```

* `extProd` is the laxator. Its associativity and unit laws hold up to the natural
  isomorphisms `extProdAssoc`, `extProdLeftUnit` and `extProdRightUnit`. Their components are
  the associator and unitors of V, and their compatibility with the base maps is exactly the
  monoidality of `cls` (card 12).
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
2. **Coherence of the coherence isomorphisms is not proved.** The isomorphisms for
   associativity and the two units are constructed and natural. Their mutual coherence
   (pentagon and triangle for these isomorphisms) is not stated.
3. **The counterexample is the simplest case.** V = Type, one letter, a(c) = Bool, and the word
   w1 concatenated with itself. It shows non-essential-surjectivity for this word pair, which is
   what "not essentially surjective" requires. It is not a claim about every pair of words.
4. **No accumulated data.** The relational obstruction, i.e. when the laxator fails to be
   invertible on the data the tower has accumulated, is out of scope. So are Π, Γ and the base
   topos.

**Sign-off:** ☐ approved ☐ changes requested
