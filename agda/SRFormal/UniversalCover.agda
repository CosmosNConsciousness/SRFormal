{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Universal covers through a shape map, and when they are equivalences (Step 4, L-G; card 165).

  P1 §2.3.1: "Let Ã_ω → A_ω be the map of classifying objects induced by the universal cover of the
  structure group of a level, BG̃ → BG for A_ω ≃ BG … It is an equivalence precisely when c_ω is,
  that is, precisely when π₁(G) = 0."

  Generic part. For a pointed type X (the shape ʃBG) and a map u : B → X (the shape unit of BG),
  the pullback along u of the 2-connected cover of X has fibre ∥ x₀ ≡ u b ∥ at b, a 1-type
  (`Cov`, `c`). The universal cover BG̃ → BG of P1 is this map: its loop map is the pullback of the
  1-connected cover of ʃG along G → ʃG, whose fibres are π₁(ʃG) (card 166).
  • `fst-equiv≃`: a projection Σ B P → B is an equivalence iff every P b is contractible.
  • `c-equiv≃ΩX`: for X connected and u pointed, c is an equivalence iff ∥ΩX∥₃ is contractible.
  • `contr-trunc≃π₁`: for a connected pointed Y, ∥Y∥₃ is contractible iff π₁(Y) is trivial.
  • `cover-equiv≃π₁`: hence, if ΩX is connected, c is an equivalence iff π₁(ΩX) is trivial.
-}
module SRFormal.UniversalCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Truncation as T using (∥_∥_ ; ∣_∣ₕ ; PathIdTruncIso)

open import SRFormal.EMRecognition using (Conn)

------------------------------------------------------------------------
-- Projections

fiber-fst : {B : Type} (P : B → Type) (b : B) → fiber (fst {B = P}) b ≃ P b
fiber-fst P b = isoToEquiv (iso to from (λ p → substRefl {B = P} p) ret)
  where
  to : fiber fst b → P b
  to ((b' , p) , r) = subst P r p
  from : P b → fiber fst b
  from p = (b , p) , refl
  ret : (w : fiber fst b) → from (to w) ≡ w
  ret ((b' , p) , r) = J (λ b r → Path (fiber (fst {B = P}) b) ((b , subst P r p) , refl) ((b' , p) , r))
    (cong (λ x → Path.refl' x) (substRefl {B = P} p)) r
    where
    module Path where
      refl' : P b' → fiber (fst {B = P}) b'
      refl' x = (b' , x) , refl

fst-equiv≃ : {B : Type} (P : B → Type) → isEquiv (fst {B = P}) ≃ ((b : B) → isContr (P b))
fst-equiv≃ P = propBiimpl→Equiv (isPropIsEquiv _) (isPropΠ λ _ → isPropIsContr)
  (λ h b → isOfHLevelRespectEquiv 0 (fiber-fst P b) (equiv-proof h b))
  (λ h → record { equiv-proof = λ b → isOfHLevelRespectEquiv 0 (invEquiv (fiber-fst P b)) (h b) })

------------------------------------------------------------------------
-- The cover

module _ {B : Type} (X : Pointed ℓ-zero) (u : B → typ X) where

  -- the fibre at b: the 1-truncated paths from the base point to u b
  Cov : B → Type
  Cov b = ∥ pt X ≡ u b ∥ 3

  B̃ : Type
  B̃ = Σ B Cov

  c : B̃ → B
  c = fst

  c-equiv≃ : isEquiv c ≃ ((b : B) → isContr (Cov b))
  c-equiv≃ = fst-equiv≃ Cov

-- for X connected and u pointed, every fibre is merely ∥ΩX∥₃
c-equiv≃ΩX : {B : Type} (X : Pointed ℓ-zero) (u : B → typ X) (connX : Conn (typ X))
  (b₀ : B) (u₀ : u b₀ ≡ pt X) → isEquiv (c X u) ≃ isContr (∥ pt X ≡ pt X ∥ 3)
c-equiv≃ΩX X u connX b₀ u₀ = compEquiv (c-equiv≃ X u)
  (propBiimpl→Equiv (isPropΠ λ _ → isPropIsContr) isPropIsContr
    (λ h → subst (λ x → isContr (∥ pt X ≡ x ∥ 3)) u₀ (h b₀))
    (λ h b → PT.rec isPropIsContr
      (λ p → subst (λ x → isContr (∥ pt X ≡ x ∥ 3)) p h) (connX (pt X) (u b))))

-- for a connected pointed Y: ∥Y∥₃ is contractible iff π₁(Y) is trivial
contr-trunc≃π₁ : (Y : Pointed ℓ-zero) → Conn (typ Y)
  → isContr (∥ typ Y ∥ 3) ≃ isContr ∥ pt Y ≡ pt Y ∥₂
contr-trunc≃π₁ Y connY = propBiimpl→Equiv isPropIsContr isPropIsContr to from
  where
  y₀ = pt Y
  Ωt : Iso (Path (∥ typ Y ∥ 3) ∣ y₀ ∣ₕ ∣ y₀ ∣ₕ) (∥ y₀ ≡ y₀ ∥ 2)
  Ωt = PathIdTruncIso 2
  st : Iso (∥ y₀ ≡ y₀ ∥ 2) ∥ y₀ ≡ y₀ ∥₂
  st = invIso T.setTruncTrunc2Iso
  to : isContr (∥ typ Y ∥ 3) → isContr ∥ y₀ ≡ y₀ ∥₂
  to h = isOfHLevelRespectEquiv 0 (isoToEquiv (compIso Ωt st)) (isContr→isContrPath h _ _)
  -- ∥Y∥₃ is connected
  connT : (x z : ∥ typ Y ∥ 3) → ∥ x ≡ z ∥₁
  connT = T.elim2 (λ _ _ → isProp→isOfHLevelSuc 2 squash₁)
    (λ a b → PT.map (cong ∣_∣ₕ) (connY a b))
  from : isContr ∥ y₀ ≡ y₀ ∥₂ → isContr (∥ typ Y ∥ 3)
  from h = ∣ y₀ ∣ₕ , λ z → PT.rec (isSetT _ _) (λ p → p) (connT ∣ y₀ ∣ₕ z)
    where
    ΩT-contr : isContr (Path (∥ typ Y ∥ 3) ∣ y₀ ∣ₕ ∣ y₀ ∣ₕ)
    ΩT-contr = isOfHLevelRespectEquiv 0 (invEquiv (isoToEquiv (compIso Ωt st))) h
    -- every loop space of ∥Y∥₃ is contractible, so it is a set
    isSetT : isSet (∥ typ Y ∥ 3)
    isSetT = isOfHLevelΩ→isOfHLevel 0 λ x → PT.rec isPropIsProp
      (λ p → J (λ x _ → isProp (x ≡ x)) (isContr→isProp ΩT-contr) p) (connT ∣ y₀ ∣ₕ x)

-- **the cover is an equivalence iff π₁(ΩX) is trivial** (for X and ΩX connected, u pointed)
cover-equiv≃π₁ : {B : Type} (X : Pointed ℓ-zero) (u : B → typ X) (connX : Conn (typ X))
  (b₀ : B) (u₀ : u b₀ ≡ pt X) (connΩ : Conn (pt X ≡ pt X))
  → isEquiv (c X u) ≃ isContr ∥ Path (pt X ≡ pt X) refl refl ∥₂
cover-equiv≃π₁ X u connX b₀ u₀ connΩ =
  compEquiv (c-equiv≃ΩX X u connX b₀ u₀) (contr-trunc≃π₁ ((pt X ≡ pt X) , refl) connΩ)
