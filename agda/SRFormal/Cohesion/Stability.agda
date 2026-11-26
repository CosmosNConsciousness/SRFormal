{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 Prop "Stability is a property of the seeding mechanism" at U(1) (Stage 19; card 134).

  P1 (prop:stability-mechanism): "(i) If the obstruction seeding 𝓔_ω is of Mechanism 1 type, its
  class is independent of the pass index and of any accumulated spectral data. … (ii) If the
  obstruction seeding 𝓔_ω is of Mechanism 2 type, its class depends on the spectra accumulated by
  prior passes, and may be regenerated at each pass."

  (i) The intrinsic cell of card 124 (restriction along Bπ : BR → BU(1), test object K = ʃBU(1)) is
      placed in an arbitrary context D of pass data (pass index, accumulated spectra): the cell
      along Bπ × id_D at the constant family K. Its extracted invariant is
          E_D := π₀ fib(cell) ≃ (D → ℤ)            (`E-pass≃`),
      and the class of the shape unit is the constant function 1 (`shape-class-constant`): the same
      at every pass and for every accumulated datum.
  (ii) The relational cell (card 123, along s : A₁ → A₁ × A₂) at a U(1)-type classifier
      A₂ = S¹ ≃ ʃU(1) (card 106): for the family Y over S¹ on which the generator of π₁ acts by a
      swap, the promotion datum is contractible for one accumulated section and empty for another
      (`datum-trivial-at`, `datum-empty-at`): its triviality depends on the accumulated data.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua ; ua-gluePath ; ua-ungluePath-Equiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Bool using (Bool ; true ; false ; not ; true≢false ; isSetBool)
open import Cubical.Data.Unit using (Unit ; tt ; isSetUnit)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; toPropElim)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIdempotent≃)
open import Cubical.HITs.EilenbergMacLane1 using (embase)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.TowerContexts using (Fam ; Γ/)
open import SRFormal.Cohesion.TowerCells using (cell ; s ; promotion-datum)

module SRFormal.Cohesion.Stability
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU ; Bπ)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (y₀)
open import SRFormal.Cohesion.ExtractE J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (K ; Kfam ; σ ; res-σ ; isSetFib ; fibℤ ; fibℤ-σ)

------------------------------------------------------------------------
-- A generic currying lemma: the cell along q × id_D is the cell along q, pointwise in D

module _ {A B T : Type} (q : A → B) (D : Type) (t : T) where

  curry-fib : Iso (fiber (λ (f : B × D → T) (x : A × D) → f (q (fst x) , snd x)) (λ _ → t))
                  (D → fiber (λ (g : B → T) (a : A) → g (q a)) (λ _ → t))
  Iso.fun curry-fib (f , p) d = (λ b → f (b , d)) , funExt λ a → funExt⁻ p (a , d)
  Iso.inv curry-fib h = (λ x → fst (h (snd x)) (fst x)) , funExt λ x → funExt⁻ (snd (h (snd x))) (fst x)
  Iso.rightInv curry-fib h = refl
  Iso.leftInv curry-fib (f , p) = refl

------------------------------------------------------------------------
-- (i) Mechanism 1: the intrinsic class is constant across passes

module _ (D : Type) where

  -- the intrinsic cell in the context of the pass data D
  cell-pass : (BU × D → K) → (BR × D → K)
  cell-pass f x = f (Bπ (fst x) , snd x)

  E-pass : Type
  E-pass = ∥ fiber cell-pass (λ _ → y₀) ∥₂

  -- **E_D ≃ (D → ℤ)**
  E-pass≃ : E-pass ≃ (D → ℤ)
  E-pass≃ = compEquiv (setTruncIdempotent≃ (isOfHLevelRetractFromIso 2 (curry-fib Bπ D y₀)
      (isSetΠ λ _ → isSetFib)))
    (compEquiv (isoToEquiv (curry-fib Bπ D y₀)) (equivΠCod (λ _ → fibℤ)))

  -- the shape unit, in the context D
  shape-pass : fiber cell-pass (λ _ → y₀)
  shape-pass = (λ x → σ (fst x)) , funExt λ x → funExt⁻ res-σ (fst x)

  -- **its class is 1 at every pass and for every accumulated datum**
  shape-class-constant : equivFun E-pass≃ ∣ shape-pass ∣₂ ≡ (λ _ → pos 1)
  shape-class-constant = funExt λ d → fibℤ-σ

------------------------------------------------------------------------
-- (ii) Mechanism 2: the relational datum depends on the accumulated data

private
  Y₀ : Type
  Y₀ = Bool ⊎ Unit

  swap : Y₀ → Y₀
  swap (inl b) = inl (not b)
  swap (inr u) = inr u

  swap-inv : (y : Y₀) → swap (swap y) ≡ y
  swap-inv (inl false) = refl
  swap-inv (inl true) = refl
  swap-inv (inr u) = refl

  swapE : Y₀ ≃ Y₀
  swapE = isoToEquiv (iso swap swap swap-inv swap-inv)

  isSetY₀ : isSet Y₀
  isSetY₀ = ⊎.isSet⊎ isSetBool isSetUnit

  -- the family over S¹ ≃ ʃU(1): the generator of π₁ acts by the swap
  Y : S¹ → Type
  Y base = Y₀
  Y (loop i) = ua swapE i

  isSetY : (x : S¹) → isSet (Y x)
  isSetY = toPropElim (λ _ → isPropIsSet) isSetY₀

-- the family over the product context Unit × S¹, and the base-point section s a = (a , base)
X : Fam (Unit × S¹)
X x = Y (snd x)

σ-good σ-bad : Γ/ (λ (a : Unit) → X (a , base))
σ-good _ = inr tt
σ-bad _ = inl true

private
  sec : (x : S¹) → Y x
  sec base = inr tt
  sec (loop i) = ua-gluePath swapE (refl {x = inr tt}) i

-- **the promotion datum is trivial for the accumulated section σ-good …**
datum-trivial-at : isContr (promotion-datum {A₁ = Unit} base X σ-good)
datum-trivial-at = ((λ x → sec (snd x)) , refl) , λ (τ , p) →
  Σ≡Prop (λ _ → isSetΠ (λ _ → isSetY₀) _ _)
    (funExt λ x → toPropElim {B = λ y → sec y ≡ τ (fst x , y)} (λ y → isSetY y _ _)
       (sym (funExt⁻ p tt)) (snd x))

-- **… and empty for σ-bad: its class depends on the accumulated data**
datum-empty-at : ¬ promotion-datum {A₁ = Unit} base X σ-bad
datum-empty-at (τ , p) = true≢false (sym (cong getBool (swap-y₀ ∙ y₀≡)))
  where
  getBool : Y₀ → Bool
  getBool (inl b) = b
  getBool (inr _) = true
  y₀≡ : τ (tt , base) ≡ inl true
  y₀≡ = funExt⁻ p tt
  -- transport around the loop: swap y₀ ≡ y₀
  swap-y₀' : swap (τ (tt , base)) ≡ τ (tt , base)
  swap-y₀' = equivFun (ua-ungluePath-Equiv swapE) (λ i → τ (tt , loop i))
  swap-y₀ : inl false ≡ τ (tt , base)
  swap-y₀ = cong swap (sym y₀≡) ∙ swap-y₀'
