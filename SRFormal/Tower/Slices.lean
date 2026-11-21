/-
# C2. The tower of slices (P1 §2.2, §2.4.3)

`k ↦ Over (active k)`. Along a tower map `p : active l ⟶ active k` (`k ≤ l`) there are two
functors:

* composition with `p`, `Over (active l) ⥤ Over (active k)` (Mathlib `Over.map p`);
* pullback along `p`, `Over (active k) ⥤ Over (active l)` (Mathlib `Over.pullback p`),

with the adjunction `Over.map p ⊣ Over.pullback p` and composition/identity isomorphisms.
Each new level is an iterated slice: `Over (active (k+1)) ≌ Over (A′)` for the object
`A′ = (active (k+1) ⟶ active k)` of `Over (active k)`.
-/
import SRFormal.Tower.TowerMaps
import Mathlib.CategoryTheory.Comma.Over.Pullback

universe v u

namespace SRFormal

open CategoryTheory MonoidalCategory Limits

noncomputable section

/-- Pullback along equal morphisms gives isomorphic functors. -/
def overPullbackCongr {V : Type u} [Category.{v} V] [HasPullbacks V] {X Y : V} {f g : X ⟶ Y}
    (h : f = g) : Over.pullback f ≅ Over.pullback g := by
  subst h; exact Iso.refl _

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [HasPullbacks V]
variable {C : Type*} (a : C → V) (entry : ℕ → List C)

/-- The slice at step `k`: `Over (active k)`. -/
abbrev slice (k : ℕ) : Type _ := Over (active a entry k)

/-- Composition with the tower map: `Over (active l) ⥤ Over (active k)`. -/
def sliceProj {k l : ℕ} (h : k ≤ l) : slice a entry l ⥤ slice a entry k :=
  Over.map (towerMap a entry h)

/-- Pullback along the tower map: `Over (active k) ⥤ Over (active l)`. -/
def slicePullback {k l : ℕ} (h : k ≤ l) : slice a entry k ⥤ slice a entry l :=
  Over.pullback (towerMap a entry h)

/-- **The adjunction**: composition with the tower map is left adjoint to pullback along it. -/
def sliceAdj {k l : ℕ} (h : k ≤ l) : sliceProj a entry h ⊣ slicePullback a entry h :=
  Over.mapPullbackAdj _

/-- Identity: composition with the identity tower map. -/
def sliceProjRefl (k : ℕ) : sliceProj a entry (le_refl k) ≅ 𝟭 _ :=
  eqToIso (by rw [sliceProj, towerMap_refl]) ≪≫ Over.mapId _

/-- Identity: pullback along the identity tower map. -/
def slicePullbackRefl (k : ℕ) : slicePullback a entry (le_refl k) ≅ 𝟭 _ :=
  overPullbackCongr (towerMap_refl a entry k) ≪≫ Over.pullbackId

/-- **Composition isomorphism for `sliceProj`**: for `k ≤ l ≤ m`. -/
def sliceProjComp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    sliceProj a entry (hkl.trans hlm) ≅ sliceProj a entry hlm ⋙ sliceProj a entry hkl :=
  eqToIso (by rw [sliceProj, towerMap_comp]) ≪≫ Over.mapComp _ _

/-- **Composition isomorphism for `slicePullback`**: for `k ≤ l ≤ m`. -/
def slicePullbackComp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    slicePullback a entry (hkl.trans hlm) ≅
      slicePullback a entry hkl ⋙ slicePullback a entry hlm :=
  overPullbackCongr (towerMap_comp a entry hkl hlm) ≪≫ Over.pullbackComp _ _

/-- The object `A′ = (active (k+1) ⟶ active k)` of the slice at step `k`. -/
def nextLevel (k : ℕ) : slice a entry k := Over.mk (towerStep a entry k)

/-- **Iterated slice** (P1 §2.4.3, `𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′`): the slice at step `k+1` is
equivalent to the slice of the slice at step `k` over `A′`. -/
def sliceSuccEquiv (k : ℕ) : slice a entry (k + 1) ≌ Over (nextLevel a entry k) :=
  (Over.iteratedSliceEquiv (nextLevel a entry k)).symm

end

end SRFormal
