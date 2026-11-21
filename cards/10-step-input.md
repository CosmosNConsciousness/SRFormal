# Card 10 — The input: a step map for every step

**Status:** proved / defined. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`
(`StepSpec.ofRule` uses none).

**Paper reference:** P1 §2.1 (each step is a map from the formal disk into the classifier active
at that step). Stage 1b brief, B2.

**Lean file:** `SRFormal/Generative/Step.lean`

## Paper statement (plain language)

The input to the generative process is, for every step k, a map from the formal disk into the
classifier active at that step. Yoneda reading: a map D → A is a point of "the maps out of D",
the functor corepresented by D.

## Lean statements

```lean
variable {V : Type u} [Category.{v} V] (D : V)

abbrev StepSpec : Type _ := ℕ → Σ A : V, (D ⟶ A)          -- for each k: an object A and D ⟶ A
def StepSpec.ofRule (cls : ℕ → V) (map : ∀ k, D ⟶ cls k) : StepSpec D   -- defined by a rule

-- Yoneda reading
lemma hom_eq_coyoneda_obj (A : V) : (D ⟶ A) = (coyoneda.obj (op D)).obj A      -- by rfl
def stepSpecEquivElements : StepSpec D ≃ (ℕ → (coyoneda.obj (op D)).Elements)
def stepMapEquivNatTrans (A : V) : (D ⟶ A) ≃ (coyoneda.obj (op A) ⟶ coyoneda.obj (op D))
lemma stepMapEquivNatTrans_app (A : V) (s : D ⟶ A) (B : V) (g : A ⟶ B) :
    (stepMapEquivNatTrans D A s).app B g = s ≫ g
```

How to read the Yoneda statements:

* `coyoneda.obj (op D)` is Mathlib's corepresentable functor of D: it sends A to the set of
  maps D ⟶ A. `hom_eq_coyoneda_obj` says a step map into A *is* an element of its value at A.
  This holds by definition.
* `(coyoneda.obj (op D)).Elements` is the category of elements of that functor, whose objects
  are pairs (A, s : D ⟶ A). `stepSpecEquivElements` says a step specification is exactly a
  sequence of points of "the maps out of D".
* `stepMapEquivNatTrans` is the Yoneda lemma applied here. A step map s : D ⟶ A is the same as
  a natural transformation from maps out of A to maps out of D, namely "precompose with s"
  (`stepMapEquivNatTrans_app`).

## Differences from the paper

1. **Abstract setting.** D is any object of any category V. It is not the formal disk, and V is
   not a topos.
2. **"Into the classifier active at that step" is not part of `StepSpec`.** A step
   specification may land in any object. The requirement that step k lands in the active
   classifier is expressed separately by `CompatibleSteps` (card 12): a choice of a map
   D ⟶ active k at each step. It converts to a `StepSpec`, and a `StepSpec` with isomorphisms
   (step k).1 ≅ active k converts back. This keeps `StepSpec` independent of how classifiers
   are computed.
3. **"Possibly defined by a rule"** is modelled by `StepSpec.ofRule` (a function of k). Any Lean
   function ℕ → … is allowed. Nothing requires the rule to be computable or finite.

**Sign-off:** ☐ approved ☐ changes requested
