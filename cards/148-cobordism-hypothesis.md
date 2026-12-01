# Card 148 — P3 Prop 5.3(iii): the Cobordism Hypothesis does not determine Z_CTQFT

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.
**Cited, not used:** the Cobordism Hypothesis (Lurie, "On the classification of topological field
theories", 2009). It enters only through the form of its conclusion, `CHClassifies`; its truth is
not used.

**Paper reference:** P3 Prop prop:no-caps-cups (iii): "The evaluation and coevaluation morphisms~\eqref{eq:eval}
and~\eqref{eq:coeval} do not exist as free topological data in $\mathrm{Bord}_1^{\mathrm{dir}}$: the
object $x$ is not dualizable there. Consequently the Cobordism Hypothesis does not determine the CTQFT
functor $Z_{\mathrm{CTQFT}}\colon\mathrm{Bord}_1^{\mathrm{dir}}\to\mathcal{C}$, which is accordingly not
a fully extended theory." Stage 26 review, item 1.

**Lean file:** `SRFormal/Bord/CobordismHypothesis.lean`

## Statement (plain language)

The Cobordism Hypothesis determines a symmetric monoidal functor out of a bordism category by its
value at the point. That value is a fully dualizable object, and for n = 1 "fully dualizable" means
"dualizable". The form of the CH's conclusion for a source (B, x) is therefore:
- x is dualizable in B;
- every strong symmetric monoidal functor out of B sends x to a dualizable object.

For B = Bord^dir_1 both halves fail:
- x has no dual (card 3);
- by freeness (card 4), the pair (Bool, id) extends to a strong symmetric monoidal functor
  Bord^dir_1 → (Type, ×) with value Bool at x. Bool is not dualizable there, because in (Type, ×)
  the zigzag identity forces a dualizable type to have at most one element.

So the CH does not determine Z_CTQFT, and Z_CTQFT is not a fully extended theory.

## Lean statements

```lean
def Dualizable (X : C) : Prop := (∃ Y, Nonempty (ExactPairing X Y)) ∨ (∃ Y, Nonempty (ExactPairing Y X))
def CHClassifies (B) (x : B) : Prop :=
  Dualizable x ∧ ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (Z : B ⥤ C) [Z.Braided], Dualizable (Z.obj x)
theorem subsingleton_of_exactPairing (P : ExactPairing X Y) : Subsingleton X     -- in (Type, ×)
theorem not_dualizable_of_nontrivial [Nontrivial X] : ¬ Dualizable X
theorem BordDir.x_not_dualizable : ¬ Dualizable x
theorem BordDir.exists_Z_not_dualizable : ∃ (Z : BordDir ⥤ Type) (_ : Z.Braided), ¬ Dualizable (Z.obj x)
theorem BordDir.ch_does_not_determine : ¬ CHClassifies BordDir x                -- **P3 Prop 5.3(iii)**
theorem BordDir.ch_does_not_determine' : ¬ ∀ C … Z, Dualizable (Z.obj x)
```

## Non-vacuity

- **The second half is independent of the first.** `exists_Z_not_dualizable` exhibits an actual
  CTQFT (strong symmetric monoidal, from freeness) whose value at x is not dualizable. So "Z_CTQFT is
  not fully extended" is a statement about the theories out of Bord^dir_1, not only about x.
- **Dualizable objects exist in the target.** PUnit is dualizable in (Type, ×), so
  `not_dualizable_of_nontrivial` uses its Nontrivial hypothesis.

## Differences from the paper

1. **The CH itself is cited.** Only the form of its conclusion is stated (for n = 1, with targets
   among symmetric monoidal categories in `Type 1`). The (∞,n)-categorical statement needs the HCT of
   `SurveyStage26.md` §3.
2. **"Fully dualizable" for n = 1 is "dualizable"** (Lurie 2009, §2.3; cited).

**Sign-off:** ☒ approved — 2026-11-26
