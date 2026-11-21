# Card 14 — The tower of slices

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §2.2 (the tower 𝓔_dSt ← 𝓔_{ω₁} ← ⋯ of slices) and §2.4.3
(𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′). Stage 2 brief, C2.

**Lean file:** `SRFormal/Tower/Slices.lean`

## Paper statement (plain language)

Each step has a category of objects over its classifier, the slice. Along each tower map there
are two functors between slices. One goes down the tower: compose with the projection. One goes
up the tower: pull back along the projection. The first is left adjoint to the second, and both
compose along the tower up to isomorphism. Each new slice is the slice of the previous one over
the new classifier.

## Lean statements

```lean
variable [CartesianMonoidalCategory V] [HasPullbacks V] (a : C → V) (entry : ℕ → List C)

abbrev slice (k : ℕ) := Over (active a entry k)
def sliceProj     (h : k ≤ l) : slice a entry l ⥤ slice a entry k   -- Over.map (towerMap h)
def slicePullback (h : k ≤ l) : slice a entry k ⥤ slice a entry l   -- Over.pullback (towerMap h)
def sliceAdj      (h : k ≤ l) : sliceProj a entry h ⊣ slicePullback a entry h

def sliceProjRefl     (k : ℕ) : sliceProj a entry (le_refl k) ≅ 𝟭 _
def slicePullbackRefl (k : ℕ) : slicePullback a entry (le_refl k) ≅ 𝟭 _
def sliceProjComp     (hkl : k ≤ l) (hlm : l ≤ m) :
    sliceProj a entry (hkl.trans hlm) ≅ sliceProj a entry hlm ⋙ sliceProj a entry hkl
def slicePullbackComp (hkl : k ≤ l) (hlm : l ≤ m) :
    slicePullback a entry (hkl.trans hlm) ≅ slicePullback a entry hkl ⋙ slicePullback a entry hlm

-- coherence of the composition isomorphisms for sliceProj
theorem sliceProjComp_assoc (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) :
    (sliceProjComp a entry hkl (hlm.trans hmn)).hom ≫
        Functor.whiskerRight (sliceProjComp a entry hlm hmn).hom (sliceProj a entry hkl) ≫
          (Functor.associator _ _ _).hom =
      (sliceProjComp a entry (hkl.trans hlm) hmn).hom ≫
        Functor.whiskerLeft (sliceProj a entry hmn) (sliceProjComp a entry hkl hlm).hom
theorem sliceProjComp_id_left (h : k ≤ l) :
    (sliceProjComp a entry h (le_refl l)).hom ≫
      Functor.whiskerRight (sliceProjRefl a entry l).hom (sliceProj a entry h) ≫
        (Functor.leftUnitor _).hom = 𝟙 _
theorem sliceProjComp_id_right (h : k ≤ l) :
    (sliceProjComp a entry (le_refl k) h).hom ≫
      Functor.whiskerLeft (sliceProj a entry h) (sliceProjRefl a entry k).hom ≫
        (Functor.rightUnitor _).hom = 𝟙 _

def nextLevel (k : ℕ) : slice a entry k := Over.mk (towerStep a entry k)        -- A′
def sliceSuccEquiv (k : ℕ) : slice a entry (k + 1) ≌ Over (nextLevel a entry k)
```

* `Over X` is the slice of V over X: objects are maps Y ⟶ X.
* `sliceAdj` is Mathlib's `Over.mapPullbackAdj`: composition is left adjoint to pullback.
* `sliceProjComp_assoc` and the two unit laws are the pseudofunctor coherence of the
  composition isomorphisms for `sliceProj`: the two ways of decomposing k ≤ l ≤ m ≤ n agree, and
  inserting an identity step changes nothing. They hold because Mathlib's `Over.mapComp` and
  `Over.mapId` have identity components.
* `sliceSuccEquiv` is 𝓔_{ω_{k+1}} ≃ 𝓔_{ω_k}/A′. Here A′ is the classifier at step k+1, viewed
  as an object over the classifier at step k via the tower map. It is Mathlib's
  `Over.iteratedSliceEquiv`.

## Differences from the paper

1. **Slices of V, not of a topos.** 𝓔_{ω} is modelled as the slice Over(active k) of the
   cartesian category V. This matches the paper's 𝓔_{ω_n} = 𝓔/(classifier) under the brief's
   abstract setting. The starting topos 𝓔_dSt is the slice at step 0, Over(𝟙) ≅ V.
2. **Pullbacks are assumed and chosen.** V is required to have pullbacks
   (`[HasPullbacks V]`), and the pullback functor uses Mathlib's chosen pullbacks. Hence the
   file is `noncomputable`.
3. **Coherence: proved for composition, not for pullback.** For `sliceProj` (composition with
   the tower maps), associativity and both unit laws of the composition isomorphisms are proved.
   For `slicePullback` they are **not proved**. Mathlib provides `Over.pullbackComp` and
   `Over.pullbackId` but no coherence lemmas for them. Deriving them would mean transporting the
   `sliceProj` coherence through the adjunctions (conjugation), which was outside the brief's
   "only if it follows from Mathlib's lemmas".
4. **The tower is not packaged as one functor into Cat.** Since composition holds only up to
   isomorphism, a strict functor ℕᵒᵖ ⥤ Cat would need equalities of pullback functors, which
   are false. The data are given level by level instead.

**Sign-off:** ☐ approved ☐ changes requested
