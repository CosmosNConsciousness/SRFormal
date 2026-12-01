{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The tower of P1 §2, stated internally (Step 2, L-T; cards 158, 159).

  P1 §2.1: "a tower chooses at each step one such map 𝔻 → A, into a classifying object A of the
  base topos 𝓔_dSt ≃ 𝓥, the classifier in force at that step. … A run of consecutive passes has as
  its index ω the word of the classifiers that enter during it, and a run ω₁ followed by a run ω₂
  has the concatenated index ω₁ ⊗ ω₂. We write A_ω for the product of the classifiers of ω … the
  classifier in force at pass n is A_ω for the run of the first n passes, and the empty word gives
  the base." Eq. (laxator) "μ_{ω₁,ω₂} : A_{ω₁} × A_{ω₂} → A_{ω₁⊗ω₂} … The comparison is an
  equivalence … the projection onto the classifier reached is the tower map."
  P1 §2.2: "these morphisms form a tower of slice ∞-toposes over the discrete causal index";
  "Successive levels form a type telescope over 𝓔_dSt: 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′".
  P1 Rem 2.1.1 (classifying-objects-status): "Every obstruction forces a promotion … A classifier
  may also enter silently, its cells equivalences on the data reached."
  P3 Def forward-arrow: "When the generative tower appends a new slice by transitioning from
  𝓔_{ω_n} to 𝓔_{ω_{n+1}}, it creates a causal forward arrow … A = Vac_{ω_n} and B = Vac_{ω_{n+1}}
  denote the respective vacuum states, the terminal objects of the two levels. The topological
  obstruction the tower must discharge at this transition is a directed 2-morphism: the functorial
  Beck–Chevalley base-change 2-cell η, of either mechanism".

  • Card 158: `run`, `run-concat` (indices concatenate), `inForce`, `μrun`, `towerMap`; a tower
    (`Tower`) whose input at pass n is typed in the classifier in force at pass n; base change is
    strictly functorial (`pullback-id`, `pullback-comp`, and `sliceΣ-comp` for composition in the
    slice form); the iterated slice is `telescope` (card 121); `TowerObstructions`: the
    obstruction at a pass is computed, as the failure of the cell of the node's comparison at the
    accumulated datum, and forces the next entry.
  • Card 159: `ForwardArrow` (P3 Def forward-arrow): the two vacua, the slicing transition p^*
    carrying one to the other, and the cell η of the node, of either mechanism.
-}
module SRFormal.Cohesion.TowerInternal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Function using (_∘_ ; idfun)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; +-zero ; +-suc)
open import Cubical.Data.List using (List ; [] ; _∷_ ; _++_)
open import Cubical.Data.Maybe using (Maybe ; nothing ; just)
open import Cubical.Relation.Nullary using (¬_)

open import SRFormal.Cohesion.TowerContexts
open import SRFormal.Cohesion.TowerCells using (invertibleAt)
open import SRFormal.Cohesion.TowerMechanisms using (η ; NodeMap ; source ; target ; nodeMap)

------------------------------------------------------------------------
-- Runs and their indices

-- prepend the classifier entering at a pass, if one enters
push : Maybe Type → List Type → List Type
push nothing w = w
push (just A) w = A ∷ w

push-++ : (e : Maybe Type) (w v : List Type) → push e (w ++ v) ≡ push e w ++ v
push-++ nothing w v = refl
push-++ (just A) w v = refl

module Runs (entry : ℕ → Maybe Type) where

  -- the index of the run of n passes after pass k: the classifiers entering at k+1, …, k+n
  run : ℕ → ℕ → List Type
  run k zero = []
  run k (suc n) = push (entry (suc k)) (run (suc k) n)

  -- **a run followed by a run has the concatenated index**
  run-concat : (k n m : ℕ) → run k (n + m) ≡ run k n ++ run (k + n) m
  run-concat k zero m = cong (λ j → run j m) (sym (+-zero k))
  run-concat k (suc n) m =
    cong (push (entry (suc k))) (run-concat (suc k) n m)
    ∙ push-++ (entry (suc k)) (run (suc k) n) (run (suc (k + n)) m)
    ∙ cong (λ j → run k (suc n) ++ run j m) (sym (+-suc k n))

  -- the classifier in force after n passes: the classifier of the run of the first n passes
  inForce : ℕ → Type
  inForce n = A[ run 0 n ]

  -- the empty word gives the base
  inForce-base : inForce 0 ≡ Unit
  inForce-base = refl

  -- **μ for a run followed by a run is an equivalence onto the concatenated index**
  μrun : (k n m : ℕ) → (A[ run k n ] × A[ run (k + n) m ]) ≃ A[ run k (n + m) ]
  μrun k n m = compEquiv (μ (run k n) (run (k + n) m)) (pathToEquiv (cong A[_] (sym (run-concat k n m))))

  -- the tower map: the projection onto the classifier reached
  towerMap : (n m : ℕ) → inForce (n + m) → inForce n
  towerMap n m a = fst (invEq (μrun 0 n m) a)

-- a tower: the entries, and at each pass a map from the disk into the classifier in force then
-- ("lands in the classifier in force" is the typing of `input`)
record Tower (Disk : Type) : Type₁ where
  field
    entry : ℕ → Maybe Type
  open Runs entry public
  field
    input : (n : ℕ) → Disk → inForce n

------------------------------------------------------------------------
-- The tower of slices: base change is strictly functorial

module _ {D'' D' D : Type} where

  pullback-id : (X : Fam D) → q* (idfun D) X ≡ X
  pullback-id X = refl

  -- coherence for pullback along composites holds on the nose
  pullback-comp : (r : D'' → D') (q : D' → D) (X : Fam D) → q* r (q* q X) ≡ q* (q ∘ r) X
  pullback-comp r q X = refl

  -- composition along a tower map, in the slice form (X, f) ↦ (X, q ∘ f), is strictly functorial
  sliceΣ : {B' B : Type} → (B' → B) → Slice B' → Slice B
  sliceΣ q (X , f) = X , q ∘ f

  sliceΣ-comp : (r : D'' → D') (q : D' → D) (Z : Slice D'') → sliceΣ q (sliceΣ r Z) ≡ sliceΣ (q ∘ r) Z
  sliceΣ-comp r q Z = refl

-- composition along q is left adjoint to pullback (card 121's Σ ⊣ q*), and the iterated slice
-- 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′ is the telescope (card 121)
iterated-slice : (A : Type) (A′ : A → Type) → Fam (Σ A A′) ≃ ((a : A) → Fam (A′ a))
iterated-slice = telescope

------------------------------------------------------------------------
-- Rem 2.1.1: the obstruction is computed by a cell, and forces the next entry

record TowerObstructions (Disk : Type) : Type₁ where
  field
    tower : Tower Disk
  open Tower tower public
  field
    -- at each pass, the comparison the node specifies and the accumulated datum it is read on
    node : ℕ → NodeMap
    datum : (n : ℕ) → Fam (target (node n))

  -- **the obstruction at pass n: the cell of the node's comparison fails at the datum**
  obstructs : ℕ → Type
  obstructs n = ¬ invertibleAt (nodeMap (node n)) (datum n)

  -- a classifier enters at pass n + 1
  promotes : ℕ → Type₁
  promotes n = Σ[ A ∈ Type ] entry (suc n) ≡ just A

  field
    -- every obstruction forces a promotion (silent promotions are not excluded)
    forces : (n : ℕ) → obstructs n → promotes n

------------------------------------------------------------------------
-- P3 Def forward-arrow

record ForwardArrow : Type₁ where
  field
    -- the classifier of level ω_n, and the type A′ the classifier of level ω_{n+1} supplies over it
    A : Type
    A′ : A → Type
    -- the comparison whose cell the transition must discharge (either mechanism), and its datum
    node : NodeMap
    datum : Fam (target node)

  -- the vacua: the terminal objects of the two levels
  Vac₀ : Fam A
  Vac₀ _ = Unit

  Vac₁ : Fam (Σ A A′)
  Vac₁ _ = Unit

  -- the tower map, and the slicing transition along it
  p : Σ A A′ → A
  p = fst

  slice : Fam A → Fam (Σ A A′)
  slice = q* p

  -- **the causal forward arrow carries Vac_{ω_n} to Vac_{ω_{n+1}}**
  arrow : slice Vac₀ ≡ Vac₁
  arrow = refl

  -- the vacua are terminal
  Vac₀-terminal : (X : Fam A) → isContr (Hom/ X Vac₀)
  Vac₀-terminal X = (λ _ _ → tt) , λ _ → refl

  Vac₁-terminal : (X : Fam (Σ A A′)) → isContr (Hom/ X Vac₁)
  Vac₁-terminal X = (λ _ _ → tt) , λ _ → refl

  -- the Beck–Chevalley 2-cell η of the transition
  cellη : Hom/ datum (Πq (nodeMap node) (q* (nodeMap node) datum))
  cellη = η (nodeMap node) datum

------------------------------------------------------------------------
-- Non-vacuity: a tower whose obstruction at pass 0 is computed and non-trivial, forcing S¹ to
-- enter at pass 1; and its forward arrow

module Example where
  open import Cubical.Data.Empty using (⊥) renaming (rec to ⊥-rec)
  open import Cubical.Data.Int using (ℤ)
  open import Cubical.HITs.S1 using (S¹ ; base ; helix)
  open import SRFormal.Cohesion.TowerMechanisms
    using (basepoint ; Cmp ; helix-not-invertible ; passive-invertible)

  entry : ℕ → Maybe Type
  entry 1 = just S¹
  entry _ = nothing

  Ptd : Maybe Type → Type
  Ptd nothing = Unit
  Ptd (just A) = A

  pt : (k : ℕ) → Ptd (entry k)
  pt 0 = tt
  pt 1 = base
  pt (suc (suc k)) = tt

  pushPt : (e : Maybe Type) → Ptd e → (w : List Type) → A[ w ] → A[ push e w ]
  pushPt nothing _ w a = a
  pushPt (just A) x w a = x , a

  point : (k n : ℕ) → A[ Runs.run entry k n ]
  point k zero = tt
  point k (suc n) = pushPt (entry (suc k)) (pt (suc k)) _ (point (suc k) n)

  tower : Tower Unit
  Tower.entry tower = entry
  Tower.input tower n _ = point 0 n

  node : ℕ → NodeMap
  node 0 = basepoint Unit S¹ base
  node (suc n) = basepoint Unit Unit tt

  datum : (n : ℕ) → Fam (target (node n))
  datum 0 = Cmp (λ _ → ℤ) helix
  datum (suc n) = Cmp (λ _ → ℤ) (λ _ → ℤ)

  example : TowerObstructions Unit
  TowerObstructions.tower example = tower
  TowerObstructions.node example = node
  TowerObstructions.datum example = datum
  TowerObstructions.forces example 0 _ = S¹ , refl
  TowerObstructions.forces example (suc n) o =
    ⊥-rec (o (passive-invertible Unit (λ _ → ℤ) (λ _ → ℤ)))

  -- the obstruction at pass 0 is present
  obstructed : TowerObstructions.obstructs example 0
  obstructed = helix-not-invertible

  arrow : ForwardArrow
  ForwardArrow.A arrow = Unit
  ForwardArrow.A′ arrow _ = S¹
  ForwardArrow.node arrow = basepoint Unit S¹ base
  ForwardArrow.datum arrow = Cmp (λ _ → ℤ) helix
