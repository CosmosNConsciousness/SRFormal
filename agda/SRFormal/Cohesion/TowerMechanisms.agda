{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P1 Def mech-obs-gen, the intrinsic cell, and Prop mu-eta, stated internally
  (Step 2, L-T; cards 155–157).

  P1 Def mech-obs-gen: "For a map q : D′ → D of classifying objects, with c_q : 𝓔_dSt/D′ → 𝓔_dSt/D
  the étale geometric morphism it induces, the cell of q is the unit η_q : id ⇒ (c_q)_* c_q^*.
  On sections at a datum X of 𝓔_dSt/D it is the restriction map Γ_{/D}(X) → Γ_{/D′}(q^*X), and it
  is invertible at X exactly when every section of X over D′ extends uniquely over D."

  Internally (card 121): 𝓔_dSt/D is families over D; c_q^* = q* (precomposition), (c_q)_* = Π_q.
  • `η q X`: the unit of q* ⊣ Π_q at X, defined as the transpose of the identity of q* X under
    `q*⊣Π` (card 121), so it is the unit by construction.
  • `η-on-sections` (card 155): Γ of the unit, followed by Γ_{/D}(Π_q P) ≃ Γ_{/D′}(P), is the
    restriction map `res q X` (card 121).
  • `ηcov`: the intrinsic cell, the unit whiskered by π_ω^* (constant families);
    `ηcov-invertible≃equiv` (card 156): **it is invertible exactly when q is an equivalence**
    (P1 §2.3.1: "It is an equivalence precisely when c_ω is").
  • Mechanism 2: the object of comparisons `Cmp X₁ X₂` over the product, whose sections are the
    maps π_𝔸^* X₂ ⇒ π_𝕊^* X₁ of the product slice and whose sections along s forget the new
    symmetry; `ηrel` is the cell of s on it; the three kinds of q (`NodeMap`).
  • The class [η] ∈ π₀(hofib(Γη_X)) (`obstruction-classes`); the test object X_G (`testObject`).
  • Prop mu-eta (card 157): the Cartesian square's two pullback routes agree (`cartesian`), the
    mate along μ is invertible (`μ-mate-invertible`), and the relational cell is not invertible
    in general: `helix-not-invertible` for data on which U(1) acts by deck transformations (the
    helix over S¹ = ʃU(1)) compared with constant data.
-}
module SRFormal.Cohesion.TowerMechanisms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (subst⁻Subst ; substSubst⁻)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv.Properties using (isEquivPreComp)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.List using (List)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; helix ; encode)
open import Cubical.HITs.SetTruncation using (∥_∥₂)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)

open import SRFormal.Cohesion.TowerContexts
open import SRFormal.Cohesion.TowerCells using (cell ; s ; equiv→cell-invertible)

------------------------------------------------------------------------
-- Def mech-obs-gen: the cell of q is the unit of c_q^* ⊣ (c_q)_*

module _ {D' D : Type} (q : D' → D) where

  -- **the cell of q: the unit η_q : id ⇒ (c_q)_* c_q^***
  η : (X : Fam D) → Hom/ X (Πq q (q* q X))
  η X = equivFun (q*⊣Π q X (q* q X)) (λ _ x → x)

  -- Γ_{/D}(Π_q P) ≃ Γ_{/D′}(P)
  ΓΠ : (P : Fam D') → Γ/ (Πq q P) ≃ Γ/ P
  ΓΠ P = isoToEquiv (iso to from (λ _ → refl) ret)
    where
    to : Γ/ (Πq q P) → Γ/ P
    to f d' = f (q d') (d' , refl)
    from : Γ/ P → Γ/ (Πq q P)
    from g d (d' , r) = g d'
    ret : (f : Γ/ (Πq q P)) → from (to f) ≡ f
    ret f = funExt λ d → funExt λ (d' , r) →
      J (λ d r → f (q d') (d' , refl) ≡ f d (d' , r)) refl r

  -- **on sections at X the cell is the restriction map Γ_{/D}(X) → Γ_{/D′}(q^*X)**
  η-on-sections : (X : Fam D) (σ : Γ/ X)
    → equivFun (ΓΠ (q* q X)) (λ d → η X d (σ d)) ≡ res q X σ
  η-on-sections X σ = funExt λ d' → substRefl {B = X} (σ (q d'))

  -- the cell is invertible at X (as a map of the slice: at every point of D)
  ηInvertible : Fam D → Type
  ηInvertible X = (d : D) → isEquiv (η X d)

  isPropηInvertible : (X : Fam D) → isProp (ηInvertible X)
  isPropηInvertible X = isPropΠ λ _ → isPropIsEquiv _

  -- the class [η] ∈ π₀(hofib(Γη_X)) at the accumulated data σ (sections over D′)
  obstruction-classes : (X : Fam D) → Γ/ (q* q X) → Type
  obstruction-classes X σ = ∥ fiber (cell q X) σ ∥₂

  ------------------------------------------------------------------------
  -- Mechanism 1: the intrinsic cell, whiskered by π_ω^* (constant families)

  -- π_ω^* Y: the constant family; c_q^* π_ω^* Y = π̃^* Y holds definitionally
  π* : Type → Fam D
  π* Y _ = Y

  ηcov : (Y : Type) → Hom/ (π* Y) (Πq q (λ _ → Y))
  ηcov Y = η (π* Y)

-- an equivalence makes every cell invertible
equiv→η-invertible : {D' D : Type} (q : D' → D) → isEquiv q → (X : Fam D) → ηInvertible q X
equiv→η-invertible q eq X d = isoToIsEquiv (iso (η q X d) inv rinv linv)
  where
  c : fiber q d
  c = fst (equiv-proof eq d)
  inv : ((w : fiber q d) → X (q (fst w))) → X d
  inv g = subst X (snd c) (g c)
  rinv : (g : (w : fiber q d) → X (q (fst w))) → η q X d (inv g) ≡ g
  rinv g = funExt λ w → J (λ w _ → subst X (sym (snd w)) (subst X (snd c) (g c)) ≡ g w)
    (subst⁻Subst X (snd c) (g c)) (snd (equiv-proof eq d) w)
  linv : (x : X d) → inv (η q X d x) ≡ x
  linv x = substSubst⁻ X (snd c) x

-- **P1 §2.3.1: the intrinsic cell is an equivalence precisely when q (so c_ω) is**
ηcov-invertible≃equiv : {D' D : Type} (q : D' → D)
  → ((Y : Type) → ηInvertible q (π* q Y)) ≃ isEquiv q
ηcov-invertible≃equiv {D'} {D} q =
  propBiimpl→Equiv (isPropΠ λ Y → isPropηInvertible q (π* q Y)) (isPropIsEquiv q) to
    (λ eq Y → equiv→η-invertible q eq (π* q Y))
  where
  to : ((Y : Type) → ηInvertible q (π* q Y)) → isEquiv q
  to h = record { equiv-proof = λ d → contr d }
    where
    contr : (d : D) → isContr (fiber q d)
    contr d = y , λ w → sym (transportRefl y) ∙ funExt⁻ p w
      where
      -- at Y = fiber q d, the identity of the fibre is in the image of the cell
      e : fiber q d ≃ ((w : fiber q d) → fiber q d)
      e = ηcov q (fiber q d) d , h (fiber q d) d
      y : fiber q d
      y = invEq e (λ w → w)
      p : ηcov q (fiber q d) d y ≡ (λ w → w)
      p = secEq e (λ w → w)

-- and then c_q^* = q* is an equivalence of slices
equiv→pullback-equiv : {D' D : Type} (q : D' → D) → isEquiv q → isEquiv (q* q)
equiv→pullback-equiv q eq = isEquivPreComp (q , eq)

------------------------------------------------------------------------
-- Mechanism 2: the relational cell, displayed by the data X₁, X₂ it compares on the product

module _ {A₁ A₂ : Type} where

  π𝕊* : Fam A₁ → Fam (A₁ × A₂)
  π𝕊* X a = X (fst a)

  π𝔸* : Fam A₂ → Fam (A₁ × A₂)
  π𝔸* X a = X (snd a)

  -- the object of comparisons of the two data over the product
  Cmp : Fam A₁ → Fam A₂ → Fam (A₁ × A₂)
  Cmp X₁ X₂ a = X₂ (snd a) → X₁ (fst a)

  -- its sections over the product are the maps η_rel_X : π_𝔸^* X₂ ⇒ π_𝕊^* X₁ of the product slice
  sections-are-comparisons : (X₁ : Fam A₁) (X₂ : Fam A₂) → Γ/ (Cmp X₁ X₂) ≡ Hom/ (π𝔸* X₂) (π𝕊* X₁)
  sections-are-comparisons X₁ X₂ = refl

  -- for q = s: the cell restricts a comparison to the base point a₂ of the new symmetry
  ηrel : (a₂ : A₂) (X₁ : Fam A₁) (X₂ : Fam A₂)
    → Γ/ (Cmp X₁ X₂) → ((a₁ : A₁) → X₂ a₂ → X₁ a₁)
  ηrel a₂ X₁ X₂ = cell (s a₂) (Cmp X₁ X₂)

  -- the Cartesian square: its two pullback routes agree (Prop mu-eta: it "detects nothing")
  cartesian : (Y : Type) → π𝕊* (λ _ → Y) ≡ π𝔸* (λ _ → Y)
  cartesian Y = refl

-- the three kinds of comparison map q a node specifies
data NodeMap : Type₁ where
  -- the base-point section s : A₁ → A₁ × A₂
  basepoint : (A₁ A₂ : Type) → A₂ → NodeMap
  -- a covering or an inclusion of a structure group the data carry, BH → BG
  covering : (BH BG : Type) → (BH → BG) → NodeMap
  -- the quotient by a discrete group Γ acting on the data: F b → F // Γ
  quotient : (BΓ : Type) → BΓ → (BΓ → Type) → NodeMap

source target : NodeMap → Type
source (basepoint A₁ A₂ _) = A₁
source (covering BH _ _) = BH
source (quotient _ b F) = F b
target (basepoint A₁ A₂ _) = A₁ × A₂
target (covering _ BG _) = BG
target (quotient BΓ _ F) = Σ BΓ F

nodeMap : (k : NodeMap) → source k → target k
nodeMap (basepoint _ _ a₂) a = a , a₂
nodeMap (covering _ _ i) = i
nodeMap (quotient _ b _) x = b , x

-- the test object of the intrinsic cell for A_ω ≃ BG: X_G = K(π₁(G), 2), as a constant family
-- (P1: "X_G := Disc K(π₁(G), 2)"; the discreteness is the cohesive layer's, cards 124, 128)
testObject : {D : Type} → AbGroup ℓ-zero → Fam D
testObject E _ = EM E 2

------------------------------------------------------------------------
-- Prop mu-eta: the mate along μ is invertible

μ-mate-invertible : (ω₁ ω₂ : List Type) (X : Fam A[ ω₁ Cubical.Data.List.++ ω₂ ])
  → ηInvertible (equivFun (μ ω₁ ω₂)) X
μ-mate-invertible ω₁ ω₂ = equiv→η-invertible (equivFun (μ ω₁ ω₂)) (snd (μ ω₁ ω₂))

------------------------------------------------------------------------
-- Non-vacuity: a relational cell that is not invertible

-- a section of the comparisons between the helix (U(1) = ʃ-circle acting by deck transformations)
-- and constant ℤ cannot restrict to the identity at the base point
helix-no-extension : (f : (x : S¹) → helix x → ℤ) → ¬ (f base ≡ idfun ℤ)
helix-no-extension f p = snotz (injPos (sym (funExt⁻ p (pos 1)) ∙ step ∙ funExt⁻ p (pos 0)))
  where
  step : f base (pos 1) ≡ f base (pos 0)
  step = J (λ x r → f x (encode x r) ≡ f base (pos 0)) refl loop

-- **the relational cell at A₁ = 1, A₂ = S¹, X₁ = ℤ, X₂ = helix is not invertible**: the
-- comparison id : ℤ → ℤ along s does not extend over the product
helix-not-invertible : ¬ isEquiv (ηrel {A₁ = Unit} {A₂ = S¹} base (λ _ → ℤ) helix)
helix-not-invertible e = helix-no-extension (λ x → f (tt , x)) (funExt⁻ p tt)
  where
  f : Γ/ (Cmp {A₁ = Unit} {A₂ = S¹} (λ _ → ℤ) helix)
  f = invIsEq e (λ _ → idfun ℤ)
  p : ηrel base (λ _ → ℤ) helix f ≡ (λ _ → idfun ℤ)
  p = secIsEq e (λ _ → idfun ℤ)

-- and a relational cell that is: with no new symmetry (A₂ = 1) every datum extends
passive-invertible : (A₁ : Type) (X₁ : Fam A₁) (X₂ : Fam Unit) → isEquiv (ηrel {A₁ = A₁} tt X₁ X₂)
passive-invertible A₁ X₁ X₂ =
  equiv→cell-invertible (isoToEquiv (iso (s tt) fst (λ _ → refl) (λ _ → refl))) (Cmp X₁ X₂)

-- Mechanism 1, non-vacuity: the intrinsic cell of the universal cover of ʃU(1) ≃ S¹ (whose total
-- space ʃℝ is contractible, card 105), 1 → S¹, is not invertible
cover-not-invertible : ¬ ((Y : Type) → ηInvertible (λ (_ : Unit) → base) (π* (λ (_ : Unit) → base) Y))
cover-not-invertible h = snotz (injPos (cong winding loop≡refl))
  where
  open import Cubical.HITs.S1 using (winding)
  eq : isEquiv (λ (_ : Unit) → base)
  eq = equivFun (ηcov-invertible≃equiv (λ (_ : Unit) → base)) h
  loop≡refl : loop ≡ refl
  loop≡refl = isProp→isSet (isContr→isProp (isOfHLevelRespectEquiv 0 (_ , eq) isContrUnit))
    base base loop refl
