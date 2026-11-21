# Card 4 (part 1 of 2) — Freeness: existence and uniqueness of the extension

**Status:** proved. No `sorry`. Axioms (all three theorems): `propext, Classical.choice, Quot.sound`.
Part 2, the full equivalence of categories, is **not started** and is waiting on your go-ahead.

**Paper reference:** P3, Proposition 5.4 (`prop:bord-free`); Corollary 5.6, first sentence.

**Lean files:** `SRFormal/Free/*.lean`. The statements are in `SRFormal/Free/Theorem4.lean`.

## Paper statement (plain language)

Bord^dir_1 is the free symmetric monoidal category on one object x with one endomorphism f.
The brief makes this precise as an equivalence between strong symmetric monoidal functors
Bord^dir_1 → 𝒞 and pairs (X, e : X → X), and asks first for: every pair (X, e) extends to a
strong symmetric monoidal functor, unique up to monoidal isomorphism.

## Lean statements

```lean
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem extension_exists (X : C) (e : X ⟶ X) :
    ∃ (Z : BordDir ⥤ C) (_ : Z.Braided) (i : Z.obj x ≅ X), Z.map f ≫ i.hom = i.hom ≫ e

theorem extension_unique (F : BordDir ⥤ C) [F.Braided] {X : C} (e : X ⟶ X)
    (j : F.obj x ≅ X) (hj : F.map f ≫ j.hom = j.hom ≫ e) :
    Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of (Zfun X e))

theorem extensions_iso (F G : BordDir ⥤ C) [F.Braided] [G.Braided]
    (j : F.obj x ≅ G.obj x) (hj : F.map f ≫ j.hom = j.hom ≫ G.map f) :
    Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of G)
```

How to read them:

* `Z.Braided` means Z is a **strong** monoidal functor (its comparison maps Z(A) ⊗ Z(B) → Z(A ⊗ B)
  and 𝟙 → Z(𝟙) are isomorphisms) that respects the braiding. Between symmetric monoidal
  categories this is exactly a strong symmetric monoidal functor.
* `LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of G` is an isomorphism in Mathlib's category of
  braided monoidal functors, whose morphisms are monoidal natural transformations. So it is
  a **monoidal natural isomorphism** F ≅ G.
* `Zfun X e` is the explicit extension: Z(x^{⊗n}) = X^{⊗n}, and a morphism (σ, k) goes to
  "apply e^{kᵢ} to factor i, then permute the factors by σ".

## What the proof contains (for orientation, not for sign-off)

Mathlib has no coherence theorem for symmetric monoidal categories, so the project proves the
needed piece itself. Permutations of n points act on X^{⊗n} in any symmetric monoidal category,
compatibly with composition. This is the textbook argument: adjacent swaps satisfy the
Coxeter relations (via the Yang–Baxter equation), and every permutation factors uniquely
through a "move the last point" cycle. The action is also natural in families of maps and
compatible with block sums and the braiding. Uniqueness compares any F with `Zfun (F x) (F f)`
using F's own comparison maps.

## Differences from the paper

1. **Only half of Theorem 4 so far.** This card covers existence and uniqueness up to
   monoidal isomorphism. The full equivalence of categories (strong symmetric monoidal functors
   with monoidal natural transformations ≃ pairs (X, e) with intertwining maps g) is not yet
   proved. The pieces already built make it a moderate further step; see the report.
2. **"Up to monoidal isomorphism" is proved in its strong form.** Any F with
   F(x) ≅ X carrying F(f) to e is isomorphic to `Zfun X e`, and hence any two extensions are
   isomorphic (`extensions_iso`). The isomorphism produced is not claimed to equal the given j
   at x. That compatibility belongs to the full-equivalence step.
3. **Z(x) is 𝟙 ⊗ X, not literally X.** With x^{⊗(n+1)} = x^{⊗n} ⊗ x and x^{⊗0} = 𝟙, the extension
   gives Z(x) = 𝟙 ⊗ X. That is why existence is stated with an isomorphism i : Z(x) ≅ X (the
   left unitor) rather than an equality.
4. **𝒞 is any symmetric monoidal category in any universe.** Bord^dir_1 itself lives in the
   lowest universe. Nothing in the statement depends on 𝒞 being strict.
5. **Proof route differs from the paper.** The paper's two-line proof says a general morphism
   "is a permutation composed with a tuple of powers of f, which is exactly the description of
   the free symmetric monoidal category". The Lean proof cannot assume that description. It
   constructs the functor and proves the coherence it needs, which is most of the code.

**Sign-off:** ☐ approved ☐ changes requested
