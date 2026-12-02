/-
Step 6 (card 170): P2 Def "Strong Deformation Retract" on Mathlib's homological complexes.

P2 Def "Strong Deformation Retract", eqs. (SDR1)–(SDR3): chain maps `i : B → A`, `p : A → B` and a
degree −1 map `K` with `p i = id`, `id − i p = ∂K + K∂`, and `K i = 0`, `p K = 0`, `K K = 0`.

Card 32 states it on total modules with a separate grading. Here it is stated on `HomologicalComplex V c`
for any preadditive category `V` and complex shape `c` (cochain complexes of modules among them), with the
homotopy a Mathlib `Homotopy (𝟙 A) (p ≫ i)` (its components `hom j k` are the degree −1 map K).
* `SDRC`: the definition;
* `SDRC.toHomotopyEquiv`: an SDR is a homotopy equivalence (Mathlib's `HomotopyEquiv`), so it induces
  isomorphisms in homology;
* `SDRC.refl`: the identity SDR (non-vacuity);
-/
import Mathlib.Algebra.Homology.Homotopy

namespace SRFormal

open CategoryTheory CategoryTheory.Limits

universe v u

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ι}

/-- **P2 Def "Strong Deformation Retract"** of `A` onto `B`, on homological complexes -/
structure SDRC (A B : HomologicalComplex V c) where
  /-- the inclusion `i : B → A`, a chain map -/
  i : B ⟶ A
  /-- the projection `p : A → B`, a chain map -/
  p : A ⟶ B
  /-- (SDR1) `p i = id` -/
  i_p : i ≫ p = 𝟙 B
  /-- (SDR2) `id − i p = ∂K + K∂` -/
  K : Homotopy (𝟙 A) (p ≫ i)
  /-- (SDR3) `K i = 0` -/
  K_i : ∀ j k, i.f j ≫ K.hom j k = 0
  /-- (SDR3) `p K = 0` -/
  p_K : ∀ j k, K.hom j k ≫ p.f k = 0
  /-- (SDR3) `K K = 0` -/
  K_K : ∀ j k l, K.hom j k ≫ K.hom k l = 0

namespace SDRC

variable {A B : HomologicalComplex V c}

/-- an SDR is a homotopy equivalence -/
def toHomotopyEquiv (S : SDRC A B) : HomotopyEquiv A B where
  hom := S.p
  inv := S.i
  homotopyHomInvId := S.K.symm
  homotopyInvHomId := Homotopy.ofEq S.i_p

/-- the identity SDR -/
def refl (A : HomologicalComplex V c) : SDRC A A where
  i := 𝟙 A
  p := 𝟙 A
  i_p := Category.comp_id _
  K := Homotopy.ofEq (Category.comp_id _).symm
  K_i := fun j k => by simp [Homotopy.ofEq]
  p_K := fun j k => by simp [Homotopy.ofEq]
  K_K := fun j k l => by simp [Homotopy.ofEq]

theorem refl_K_hom (A : HomologicalComplex V c) (j k : ι) : (refl A).K.hom j k = 0 := by
  simp [refl, Homotopy.ofEq]

end SDRC

end SRFormal
