# Card 4 — Freeness: evaluation at (x, f) is an equivalence

**Status:** proved. No `sorry`. Every theorem below depends only on the axioms
`propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Proposition 5.4 (`prop:bord-free`); Corollary 5.6, first sentence.

**Lean files:** `SRFormal/Free/*.lean`. The statements are in `SRFormal/Free/Theorem4.lean`
(part 1) and `SRFormal/Free/Equivalence.lean` (part 2).

**History:** part 1 (existence and uniqueness) was approved on the earlier version of this card.
Part 2 (the equivalence) and item 1b (compatibility with j) are new and need your sign-off.

## Paper statement (plain language)

Bord^dir_1 is the free symmetric monoidal category on one object x with one endomorphism f.
As made precise in the Stage 1 brief: for every symmetric monoidal category 𝒞, evaluation at
(x, f) is an equivalence between

* strong symmetric monoidal functors Bord^dir_1 → 𝒞, with monoidal natural transformations as
  morphisms; and
* pairs (X, e : X → X) in 𝒞, with morphisms g : X → Y satisfying g ≫ e′ = e ≫ g.

## Lean statements

```lean
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

-- the two categories
structure EndoPair (C) where  X : C;  e : X ⟶ X
structure EndoPair.Hom (P Q) where  g : P.X ⟶ Q.X;  comm : g ≫ Q.e = P.e ≫ g

structure StrongSymFun (C) where  toFunctor : BordDir ⥤ C;  [braided : toFunctor.Braided]
-- morphisms of StrongSymFun C = morphisms of Mathlib's LaxBraidedFunctor category,
-- i.e. monoidal natural transformations

-- evaluation at (x, f): F ↦ (F x, F f), α ↦ α_x
def ev : StrongSymFun C ⥤ EndoPair C

-- Part 2: the equivalence
theorem ev_isEquivalence : (ev C).IsEquivalence
noncomputable def freenessEquivalence : StrongSymFun C ≌ EndoPair C

-- Part 1: existence and uniqueness (approved)
theorem extension_exists (X : C) (e : X ⟶ X) :
    ∃ (Z : BordDir ⥤ C) (_ : Z.Braided) (i : Z.obj x ≅ X), Z.map f ≫ i.hom = i.hom ≫ e
theorem extension_unique (F : BordDir ⥤ C) [F.Braided] {X : C} (e : X ⟶ X)
    (j : F.obj x ≅ X) (hj : F.map f ≫ j.hom = j.hom ≫ e) :
    Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of (Zfun X e))
theorem extensions_iso (F G : BordDir ⥤ C) [F.Braided] [G.Braided]
    (j : F.obj x ≅ G.obj x) (hj : F.map f ≫ j.hom = j.hom ≫ G.map f) :
    Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of G)

-- 1b (new): uniqueness, compatible with the given j at x
theorem extension_unique_at_x (F : BordDir ⥤ C) [F.Braided] {X : C} (e : X ⟶ X)
    (j : F.obj x ≅ X) (hj : F.map f ≫ j.hom = j.hom ≫ e) :
    ∃ φ : LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of (Zfun X e),
      φ.hom.hom.hom.app x ≫ (λ_ X).hom = j.hom
```

How to read them:

* `(ev C).IsEquivalence` is Mathlib's definition of an equivalence of categories. It says `ev`
  is **full** (every intertwining map g comes from a monoidal natural transformation),
  **faithful** (a monoidal natural transformation is determined by its component at x), and
  **essentially surjective** (every pair is isomorphic to (Z(x), Z(f)) for some Z).
  `freenessEquivalence` packages it as a two-way equivalence `≌`. Its inverse sends (X, e) to
  `Zfun X e`, up to isomorphism.
* `StrongSymFun C` consists of functors with a `Braided` structure. In Mathlib that means
  **strong** monoidal: the comparison maps F(A) ⊗ F(B) → F(A ⊗ B) and 𝟙 → F(𝟙) are
  isomorphisms. It also means the functor preserves the braiding. Between symmetric monoidal
  categories this is exactly a strong symmetric monoidal functor.
* Morphisms of `StrongSymFun C` are taken from Mathlib's category `LaxBraidedFunctor`, whose
  morphisms are the monoidal natural transformations: natural transformations α with
  ε ≫ α_𝟙 = ε′ and μ ≫ α_{A⊗B} = (α_A ⊗ α_B) ≫ μ′.
* In `extension_unique_at_x`, the component of φ at x is a map F(x) → Z(x) = 𝟙 ⊗ X. Composing
  with the left unitor λ : 𝟙 ⊗ X ≅ X gives exactly j. So φ restricts to the given
  identification at x.

## Differences from the paper

1. **Z(x) is 𝟙 ⊗ X, not literally X.** This follows from x^{⊗(n+1)} = x^{⊗n} ⊗ x with
   x^{⊗0} = 𝟙, as approved in card 0. Existence and the compatibility with j are therefore
   stated through the left unitor λ : 𝟙 ⊗ X ≅ X.
2. **"Strong symmetric monoidal" is Mathlib's `Functor.Braided`.** For symmetric categories
   this is the standard notion; there is no separate "symmetric functor" condition.
3. **Proof route differs from the paper.** The paper's two-line proof says a general morphism
   "is a permutation composed with a tuple of powers of f, which is exactly the description of
   the free symmetric monoidal category". The Lean proof cannot assume that description. It
   constructs the extension and proves the needed symmetric-monoidal coherence: permutations
   act consistently on X^{⊗n}. Full and faithful then follow from the uniqueness comparison.
4. **𝒞 is any symmetric monoidal category in any universe.** Bord^dir_1 itself lives in the
   lowest universe.

**Sign-off:** ☐ approved ☐ changes requested (part 1 approved earlier)
