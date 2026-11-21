# Card 12 — The classifier of a word; active classifier; compatible steps; validity

**Status:** proved / defined. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`
(`Valid` uses none).

**Paper reference:** P1 eq. (laxator) and Def 2.4 (μ is an equivalence); P4 Thm 8.1, first part
(on classifier words, without Π and Γ); P1 Rem 2.1.1 and P1 §2.4.3 (the validity interface:
every obstruction forces a promotion). Stage 1b brief, B4 and the validity interface.

**Lean file:** `SRFormal/Generative/Classifier.lean`

## Paper statement (plain language)

The classifier of a word of classifiers is the product of its letters. The comparison from
"classifier of ω₁ times classifier of ω₂" to "classifier of ω₁ω₂" is an isomorphism (the
laxator μ is an equivalence). At each step, the classifier of the new level is the product of
the old one and the classifiers that enter. A step map must land in the classifier active at
its step. An obstruction at a step forces an entry at the next one.

## Lean statements

```lean
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] {C : Type*} (a : C → V)

def clsList : List C → V                         -- [] ↦ 𝟙,  c :: w ↦ a c ⊗ clsList w
def cls : Discrete (FreeMonoid C) ⥤ V           -- ⟨ω⟩ ↦ product of a over the letters of ω
instance cls.monoidal : (cls a).Monoidal         -- strong monoidal
theorem cls_μ_isIso (ω₁ ω₂ : Discrete (FreeMonoid C)) : IsIso (μ (cls a) ω₁ ω₂)

variable (entry : ℕ → List C)
def active (k : ℕ) : V := (cls a).obj ⟨runIndex entry (homOfLE (Nat.zero_le k))⟩
lemma active_eq (k : ℕ) : active a entry k = clsList a (word entry 0 k)
def activeSuccIso (k : ℕ) : active a entry k ⊗ clsList a (entry (k + 1)) ≅ active a entry (k + 1)

def CompatibleSteps (D : V) : Type v := ∀ k, D ⟶ active a entry k
def CompatibleSteps.toStepSpec (s : CompatibleSteps a entry D) : StepSpec D   -- k ↦ ⟨active k, s k⟩
def StepSpec.toCompatibleSteps (step : StepSpec D) (e : ∀ k, (step k).1 ≅ active a entry k) :
    CompatibleSteps a entry D                                                 -- k ↦ (step k).2 ≫ e k
lemma CompatibleSteps.toStepSpec_toCompatibleSteps (s : CompatibleSteps a entry D) :
    s.toStepSpec.toCompatibleSteps (fun _ => Iso.refl _) = s
def Valid (obstructed : ℕ → Prop) : Prop := ∀ k, obstructed k → entry (k + 1) ≠ []
```

* `CartesianMonoidalCategory V` is Mathlib's "⊗ is the categorical product and 𝟙 is terminal".
  So `clsList a ω` is the product ∏_{c ∈ ω} a c, bracketed to the right.
* `cls_μ_isIso` is the laxator statement: μ_{ω₁,ω₂} : cls ω₁ ⊗ cls ω₂ ⟶ cls (ω₁ω₂) is an
  isomorphism. This is the "μ is an equivalence" of P1 Def 2.4, on classifier words.
* `activeSuccIso` is the step-by-step form of P4 Thm 8.1 (first part). The classifier at step
  k+1 is the product of the classifier at step k and the classifiers entering at step k+1.
* `CompatibleSteps D` is the input: at each step k it chooses one map from D into the
  classifier `active k` in force at that step. It converts to a `StepSpec` (each step lands in
  `active k`). Conversely, a `StepSpec` whose objects come with isomorphisms
  (step k).1 ≅ active k gives compatible steps, by composing each step map with the
  isomorphism. The round trip with identity isomorphisms recovers the original.
* `Valid` is a definition only: an obstruction at step k forces a nonempty entry at step k+1.
  Entries may also be silent (an entry without an obstruction is allowed).

## Differences from the paper

1. **Abstract setting.** V is any cartesian monoidal category and the letters a(c) are arbitrary
   objects. No topos, no Π, no Γ, and no computation of obstructions (`obstructed` is an
   arbitrary predicate), as the brief specifies.
2. **"Equivalence" becomes "isomorphism".** In a 1-category the laxator being an equivalence
   means being an isomorphism. That is what `cls_μ_isIso` proves.
3. **Compatibility is data, not a property.** As decided on PR #3, the earlier equality
   predicate `(step k).1 = active k` is replaced by `CompatibleSteps`: a choice of a map
   D ⟶ active k at each step. A `StepSpec` landing in objects merely isomorphic to the active
   classifiers is accepted through `StepSpec.toCompatibleSteps`, given the isomorphisms.
4. **Cartesianness is not used in the proofs.** The construction and `cls_μ_isIso` work in any
   monoidal category. The cartesian assumption only fixes the reading of ⊗ as the product.
5. **State 0 is the base.** `active 0` is the classifier of the empty word, i.e. 𝟙. `entry 0` is
   never read (see card 11, difference 2).

**Sign-off:** ☒ approved — 2026-11-21
