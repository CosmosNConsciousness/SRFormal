# Card 13 — Tower maps

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §2.4.3 ("the projection onto the classifier reached is the tower map").
Stage 2 brief, C1.

**Lean file:** `SRFormal/Tower/TowerMaps.lean`

## Paper statement (plain language)

For steps k ≤ l there is a tower map from the classifier reached at step l to the classifier at
step k. It is the projection that forgets the classifiers that entered after step k. These maps
compose, so the classifiers form a tower indexed by the steps, read backwards.

## Lean statements

```lean
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {C : Type*} (a : C → V) (entry : ℕ → List C)

def towerStep (k : ℕ) : active a entry (k + 1) ⟶ active a entry k
    -- = (activeSuccIso k).inv ≫ fst : active (k+1) ≅ active k ⊗ (entering) ⟶ active k
def tower : ℕᵒᵖ ⥤ V                          -- Functor.ofOpSequence towerStep
lemma tower_obj (k : ℕ) : (tower a entry).obj (op k) = active a entry k
def towerMap {k l : ℕ} (h : k ≤ l) : active a entry l ⟶ active a entry k
lemma towerMap_succ (k : ℕ) : towerMap a entry (Nat.le_succ k) = towerStep a entry k
lemma towerMap_refl (k : ℕ) : towerMap a entry (le_refl k) = 𝟙 _
lemma towerMap_comp (hkl : k ≤ l) (hlm : l ≤ m) :
    towerMap a entry (hkl.trans hlm) = towerMap a entry hlm ≫ towerMap a entry hkl
```

* `ℕᵒᵖ` is (ℕ, ≤) with the arrows reversed. A functor `ℕᵒᵖ ⥤ V` sends k ≤ l to a map
  `active l ⟶ active k`.
* The functor is **strict**. `towerMap_refl` and `towerMap_comp` are equalities, so no
  coherence isomorphisms are needed. It is built with Mathlib's `Functor.ofOpSequence`, which
  turns a sequence of one-step maps into a functor.

## Differences from the paper

1. **The projection is built step by step.** As the brief specifies, the tower map is the
   composite of the one-step projections active(j+1) ≅ active j × (entering at j+1) → active j.
   I did not separately prove that it equals the "all at once" projection from
   active l = ∏(word 0 l) onto its prefix ∏(word 0 k). That identification would need a
   further lemma about μ and product projections.
2. **Abstract setting.** V is any cartesian monoidal category and the classifiers are
   products of arbitrary objects a(c). There is no topos or base.
3. **Steps start at 0.** `active 0` is 𝟙 (the base, card 12). The tower ends there, and
   `towerMap (0 ≤ l)` is the unique map to 𝟙.

**Sign-off:** ☐ approved ☐ changes requested
