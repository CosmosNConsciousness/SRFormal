# Card 9 — Λ : 𝒟 ⥤ V, strong monoidal, fixed by Λ(x)

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound` (`Lambda` itself
uses only `propext`).

**Paper reference:** P1 §2.1 ("Λ sends x^{⊗n} to 𝔻ⁿ, strong monoidal"). Stage 1b brief, B1.

**Lean file:** `SRFormal/Generative/Lambda.lean` (the tensor powers are in
`SRFormal/Free/TensorPow.lean`).

## Paper statement (plain language)

The generative functor Λ goes from the syntax category 𝒟 into V. It sends x^{⊗n} to the n-fold
product of the formal disk, and it is strong monoidal. It is unique: any strong monoidal functor
𝒟 → V that sends x to the disk is isomorphic to Λ. So Λ is fixed by Λ(x), and nothing else
selects it.

## Lean statements

```lean
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (D : V)

def Lambda : Syntax ⥤ V                         -- ⟨n⟩ ↦ D^{⊗n}  (T D n)
lemma Lambda_obj (n : ℕ) : (Lambda D).obj ⟨n⟩ = T D n
instance Lambda.monoidal : (Lambda D).Monoidal  -- strong monoidal
def Lambda_one : (Lambda D).obj ⟨1⟩ ≅ D

theorem lambda_exists (D : V) :
    ∃ (L : Syntax ⥤ V) (_ : L.Monoidal), Nonempty (L.obj ⟨1⟩ ≅ D)

theorem lambda_unique (F G : Syntax ⥤ V) [F.Monoidal] [G.Monoidal]
    (jF : F.obj ⟨1⟩ ≅ D) (jG : G.obj ⟨1⟩ ≅ D) :
    Nonempty (LaxMonoidalFunctor.of F ≅ LaxMonoidalFunctor.of G)
```

* `F.Monoidal` is Mathlib's **strong** monoidal functor: its comparison maps are isomorphisms.
* `LaxMonoidalFunctor.of F ≅ LaxMonoidalFunctor.of G` is an isomorphism in Mathlib's category
  of monoidal functors, i.e. a **monoidal natural isomorphism**.

## Why "Λ is fixed by Λ(x)"

`lambda_unique` needs nothing beyond the two isomorphisms F(1) ≅ D ≅ G(1). There is no further
datum, because 𝒟 has no non-identity morphisms. The isomorphism F ≅ Λ (`lambdaIso`) is built
only from F's own comparison maps and the given F(1) ≅ D. So once Λ(x) = D is chosen, every
other value of Λ, and its monoidal structure, is determined up to monoidal isomorphism.

## Differences from the paper

1. **Abstract setting.** V is any monoidal category and D any object of V. The étale toposes
   over the base and the formal disk are not formalized, as the brief specifies.
2. **⊗, not ×.** Λ(n) is the n-fold *monoidal* power D^{⊗n}. When V is cartesian (as a topos
   is), this is the n-fold product 𝔻ⁿ. Nothing in B1 needs cartesianness.
3. **Λ(1) ≅ D, not = D.** Powers are bracketed as D^{⊗0} = 𝟙 and D^{⊗(n+1)} = D^{⊗n} ⊗ D. So
   Λ(1) = 𝟙 ⊗ D, identified with D by the left unitor (`Lambda_one`).
4. **Objects of 𝒟 are numbers.** The object ⟨n⟩ of 𝒟 stands for x^{⊗n} (card 6).
5. **Uniqueness is up to monoidal isomorphism, not an equivalence of categories.** I did not
   prove the analogue of Theorem 4 (strong monoidal functors 𝒟 → V ≃ objects of V), only that
   the functors with Λ(1) ≅ D are all monoidally isomorphic. The isomorphism is not claimed to
   restrict to the given jF, jG at 1.

**Sign-off:** ☐ approved ☐ changes requested
