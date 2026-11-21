# Card 6 — The syntax category 𝒟 ≃ End(x), as monoidal categories

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Proposition 5.3(i), second half; P1 §2.1 (definition of 𝒟).

**Lean file:** `SRFormal/Bord/Syntax.lean`

## Paper statement (plain language)

The syntax category 𝒟 has objects x^{⊗n} (n ∈ ℕ), only identity morphisms, and product
x^{⊗m} ⊗ x^{⊗n} = x^{⊗(m+n)}. Regard End(x) as a discrete monoidal category: one object for each
f^n, only identities, and composition as the product. Then 𝒟 ≃ End(x) as monoidal categories,
with x^{⊗n} ↦ f^n.

## Lean statements

```lean
abbrev Syntax  : Type := Discrete ℕ        -- 𝒟, with Mathlib's Discrete.addMonoidal: ⊗ = +, 𝟙 = 0
abbrev EndDisc : Type := Discrete (End x)  -- End(x) discrete, Discrete.monoidal: ⊗ = product of End x

lemma EndDisc.tensorObj_asHom (a b : EndDisc) : (a ⊗ b).as.asHom = b.as.asHom ≫ a.as.asHom

def syntaxEquiv : Syntax ≌ EndDisc                          -- n ↦ f^n
lemma syntaxEquiv_functor_obj (n : ℕ) : syntaxEquiv.functor.obj ⟨n⟩ = ⟨End.of f ^ n⟩
instance syntaxEquiv_functor_monoidal : syntaxEquiv.functor.Monoidal
instance syntaxEquiv_inverse_monoidal : syntaxEquiv.inverse.Monoidal
theorem syntaxEquiv_isMonoidal : syntaxEquiv.IsMonoidal
```

The last three together are Mathlib's notion of a **monoidal equivalence**: both functors are
strong monoidal, and the unit and counit of the equivalence respect the monoidal structures.

## What is new compared with Theorem 1

Theorem 1 (`endEquiv`) already gives the bijection ℕ ≅ End(x), n ↦ fⁿ, and its compatibility
with the monoid structures. This card adds:

* the two **discrete monoidal categories** 𝒟 and End(x)_disc, as categories;
* the **equivalence of categories** between them, built from `endEquiv`;
* the **monoidal structure** on that equivalence: both functors are strong monoidal, because
  f^0 = 1 and f^{m+n} = f^m · f^n, and the equivalence is monoidal.

Because both categories are discrete (every Hom-set has at most one element), every coherence
condition holds automatically once the objects match. The mathematical content is exactly the
monoid isomorphism of Theorem 1. The card records that this is all a monoidal equivalence
between discrete categories amounts to.

## Differences from the paper

1. **P1 is not in the repository.** I used the definition of 𝒟 given in the Stage 1b brief and
   in P3's proof of Prop 5.3(i): discrete, objects ↔ ℕ, ⊗ = +. P3 calls 𝒟 "the nerve of the free
   monoidal category on one generator with only identity morphisms". The Lean definition is
   that category itself, not its nerve.
2. **Objects of 𝒟 are numbers.** The object ⟨n⟩ of 𝒟 stands for x^{⊗n}. It is not literally
   the object x^{⊗n} of Bord^dir_1.
3. **"Product = composition" holds up to the order convention.** In End(x), Mathlib's product
   a · b means "first b, then a". End(x) is commutative, so this does not matter. It is
   recorded in `EndDisc.tensorObj_asHom`.
4. **Not formalized here:** the functor Λ. That is part B of Stage 1b.

**Sign-off:** ☐ approved ☐ changes requested
