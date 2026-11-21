# Card 11 — Runs, their indices, and their lengths

**Status:** proved. No `sorry`. Axioms: `propext, Quot.sound` (index and length results);
`propext, Classical.choice, Quot.sound` (`runLength_comp_bord`).

**Paper reference:** P1 §2.1 ("a run ω₁ followed by a run ω₂ has the concatenated index");
P3 Prop 5.3 (⊗ of 𝒟 is composition). Stage 1b brief, B3.

**Lean file:** `SRFormal/Generative/Runs.lean`

## Paper statement (plain language)

A run goes from step k to a later step l. Its index is the word of classifiers that enter
along the way. A run followed by another run has the concatenated index. Its length is the
number of steps, an object of 𝒟. Composing runs adds lengths, which is ⊗ in 𝒟, which is
composition of paths in Bord^dir_1.

## Lean statements

```lean
variable {C : Type*} (entry : ℕ → List C)        -- classifiers entering at step k ([] if none)

-- runs: ℕ as a preorder category, a run is h : k ⟶ l (i.e. k ≤ l)
def word (k l : ℕ) : List C                      -- entry (k+1) ++ ⋯ ++ entry l
lemma word_trans (hkl : k ≤ l) (hlm : l ≤ m) : word entry k m = word entry k l ++ word entry l m

def runIndex (h : k ⟶ l) : FreeMonoid C          -- the index of the run
theorem runIndex_comp (h₁ : k ⟶ l) (h₂ : l ⟶ m) :
    runIndex entry (h₁ ≫ h₂) = runIndex entry h₁ * runIndex entry h₂     -- * = concatenation
def indexFunctor : ℕ ⥤ SingleObj (FreeMonoid C)ᵐᵒᵖ

def runLength (h : k ⟶ l) : Syntax               -- the object ⟨l − k⟩ of 𝒟
theorem runLength_comp (h₁ : k ⟶ l) (h₂ : l ⟶ m) :
    runLength (h₁ ≫ h₂) = runLength h₁ ⊗ runLength h₂
theorem runLength_comp_bord (h₁ : k ⟶ l) (h₂ : l ⟶ m) :
    (syntaxEquiv.functor.obj (runLength (h₁ ≫ h₂))).as.asHom =
      (syntaxEquiv.functor.obj (runLength h₁)).as.asHom ≫
        (syntaxEquiv.functor.obj (runLength h₂)).as.asHom     -- f^{m−k} = f^{l−k} ≫ f^{m−l}
```

`runIndex_comp` is the strict statement "composition goes to concatenation": an equality of
words, not merely an isomorphism. `indexFunctor` packages it as a functor.

## Differences from the paper

1. **The target monoid is reversed: `(FreeMonoid C)ᵐᵒᵖ`, not `FreeMonoid C`.** Mathlib composes
   morphisms of a one-object category as f ≫ g = g · f. With `SingleObj (FreeMonoid C)` itself,
   functoriality would read "index(ω₁ then ω₂) = index ω₂ ++ index ω₁", the wrong order. With
   the reversed monoid, the functor laws say exactly index(ω₁ then ω₂) = index ω₁ ++ index ω₂.
   The plain statement `runIndex_comp`, in the free monoid itself, is the reading-order fact.
2. **Step-0 entries never appear in an index (please confirm).** As the brief specifies, the
   run k ≤ l collects entry (k+1), …, entry l. So entry 0 never appears in any index, and in
   particular is not in the active classifier of card 12. If classifiers can enter at step 0,
   one option is to collect entry k, …, entry (l−1) instead. That would be a one-line change.
3. **Lengths are equalities of objects of 𝒟.** `runLength_comp` says ⟨m−k⟩ = ⟨(l−k)+(m−l)⟩ in
   𝒟. Since 𝒟 is discrete this is the whole content. `runLength_comp_bord` transports it through
   𝒟 ≃ End(x) (card 6) to f^{m−k} = f^{l−k} ≫ f^{m−l} in Bord^dir_1.
4. **C is any type.** The classifier alphabet is not further structured.

**Sign-off:** ☐ approved ☐ changes requested
