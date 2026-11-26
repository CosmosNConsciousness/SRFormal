/-
Stage 26 (card 148): P3 Prop 5.3(iii), its second sentence.

P3 Prop prop:no-caps-cups (iii): "The evaluation and coevaluation morphisms … do not exist as free
topological data in $\mathrm{Bord}_1^{\mathrm{dir}}$: the object $x$ is not dualizable there.
Consequently the Cobordism Hypothesis does not determine the CTQFT functor
$Z_{\mathrm{CTQFT}}\colon\mathrm{Bord}_1^{\mathrm{dir}}\to\mathcal{C}$, which is accordingly not a fully
extended theory."

**Cited, not formalized:** the Cobordism Hypothesis (Lurie, "On the classification of topological
field theories", 2009; for n = 1 Baez–Dolan's form): for the framed bordism category, a symmetric
monoidal functor is determined by its value at the point, which is a fully dualizable object of the
target, and every fully dualizable object arises. For n = 1 "fully dualizable" is "dualizable"
(Lurie 2009, §2.3). Here it enters only through the form of its conclusion, `CHClassifies B x`: the
generator `x` is dualizable and every symmetric monoidal functor out of `B` takes `x` to a
dualizable object. The CH says the framed bordism category satisfies this. P3's claim is that
`Bord^dir_1` does not, so the CH does not apply to it. That is proved here with no use of the CH:
* `x` is not dualizable (card 3);
* a strong symmetric monoidal functor `Bord^dir_1 ⥤ Type` (from freeness, card 4) sends `x` to
  `Bool`, which is not dualizable in `(Type, ×)` (`not_dualizable_of_nontrivial`).
So both halves of the CH's conclusion fail for `Bord^dir_1`.
-/
import SRFormal.Bord.Theorems
import SRFormal.Free.Theorem4
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace SRFormal

open CategoryTheory MonoidalCategory

universe u

/-- an object is dualizable when it has an exact pairing on either side -/
def Dualizable {C : Type*} [Category C] [MonoidalCategory C] (X : C) : Prop :=
  (∃ Y : C, Nonempty (ExactPairing X Y)) ∨ (∃ Y : C, Nonempty (ExactPairing Y X))

/-- **the form of the Cobordism Hypothesis' conclusion** for a source `(B, x)` (cited): the
generator is dualizable, and every strong symmetric monoidal functor out of `B` (into a symmetric
monoidal category of types) takes it to a dualizable object -/
def CHClassifies (B : Type*) [Category B] [MonoidalCategory B] [SymmetricCategory B] (x : B) :
    Prop :=
  Dualizable x ∧
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C] (Z : B ⥤ C)
      [Z.Braided], Dualizable (Z.obj x)

/-- in `(Type, ×)` a dualizable object has at most one element -/
theorem subsingleton_of_exactPairing {X Y : Type} (P : ExactPairing X Y) : Subsingleton X := by
  have key : ∀ a : X, a = ((η_ X Y) PUnit.unit).1 := fun a => by
    have := congrArg (fun (g : 𝟙_ Type ⊗ X ⟶ X ⊗ 𝟙_ Type) => g (show 𝟙_ Type ⊗ X from (PUnit.unit, a)))
      (ExactPairing.evaluation_coevaluation X Y)
    exact (congrArg Prod.fst this).symm
  exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem subsingleton_of_exactPairing' {X Y : Type} (P : ExactPairing Y X) : Subsingleton X := by
  have key : ∀ a : X, a = ((η_ Y X) PUnit.unit).2 := fun a => by
    have := congrArg (fun (g : X ⊗ 𝟙_ Type ⟶ 𝟙_ Type ⊗ X) => g (show X ⊗ 𝟙_ Type from (a, PUnit.unit)))
      (ExactPairing.coevaluation_evaluation Y X)
    exact (congrArg Prod.snd this).symm
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- a type with two distinct elements is not dualizable in `(Type, ×)` -/
theorem not_dualizable_of_nontrivial {X : Type} [Nontrivial X] : ¬ Dualizable X := by
  rintro (⟨Y, ⟨P⟩⟩ | ⟨Y, ⟨P⟩⟩)
  · exact not_subsingleton X (subsingleton_of_exactPairing P)
  · exact not_subsingleton X (subsingleton_of_exactPairing' P)

namespace BordDir

/-- `x` is not dualizable in `Bord^dir_1` (card 3) -/
theorem x_not_dualizable : ¬ Dualizable x := by
  rintro (⟨Y, ⟨P⟩⟩ | ⟨Y, ⟨P⟩⟩)
  · exact (isEmpty_exactPairing_right Y).false P
  · exact (isEmpty_exactPairing_left Y).false P

/-- a CTQFT whose value at `x` is not dualizable: the extension of `(Bool, id)` (freeness, card 4) -/
theorem exists_Z_not_dualizable :
    ∃ (Z : BordDir ⥤ Type) (_ : Z.Braided), ¬ Dualizable (Z.obj x) := by
  obtain ⟨Z, hZ, i, -⟩ := extension_exists (C := Type) Bool (𝟙 _)
  refine ⟨Z, hZ, ?_⟩
  have : Nontrivial (Z.obj x) :=
    ⟨⟨i.inv true, i.inv false, fun h => by
      have := congrArg i.hom h
      simp at this⟩⟩
  exact not_dualizable_of_nontrivial

/-- **P3 Prop 5.3(iii), second sentence**: the Cobordism Hypothesis does not determine
`Z_CTQFT : Bord^dir_1 → 𝒞`. Both halves of its conclusion fail for `Bord^dir_1`: `x` is not
dualizable, and some CTQFT takes `x` to a non-dualizable object, so it is not of the form the CH
classifies (not a fully extended theory) -/
theorem ch_does_not_determine : ¬ CHClassifies BordDir x := fun h => x_not_dualizable h.1

theorem ch_does_not_determine' :
    ¬ ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      (Z : BordDir ⥤ C) [Z.Braided], Dualizable (Z.obj x) := by
  intro h
  obtain ⟨Z, hZ, hnd⟩ := exists_Z_not_dualizable
  exact hnd (@h Type _ _ _ Z hZ)

end BordDir

end SRFormal
