{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The relational cell of the base-point section on comparison objects; the passive case (card 214).

  P1 Def mech-obs-gen: "A relational cell is displayed by the accumulated data X₁ of 𝓔_{ω₁} and X₂ of
  𝓔_{ω₂} that it compares on the product … For q = s the cell is read on the object of such
  comparisons: its sections over the product are the comparisons compatible with both symmetries,
  and its sections along s are the comparisons with the new symmetry forgotten." P1 Def
  minimal-resolving: "When the accumulated data extend over the product, the promotion datum is
  trivial".
  • `Cmp X₁ X₂`: the object of comparisons, (a₁, b) ↦ (X₂ b → X₁ a₁), over A₁ × A₂;
  • `fiber-s`: the fibre of s : A₁ → A₁ × A₂ over (a₁, b) is a₂ ≡ b (over the base point, ΩA₂);
  • `cell-s-invertible`, `passive`: on a family of n-types, with A₂ (n+1)-connected, the cell of s
    is invertible and the promotion datum is contractible at every accumulated section;
  • `passive-Cmp`: on comparison objects, only the h-level of the A₁-side data matters.
-}
module SRFormal.Cohesion.PromotionPassive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPoint ; module elim)

open import SRFormal.Cohesion.TowerContexts using (Fam ; Γ/ ; q*)
open import SRFormal.Cohesion.TowerCells using (cell ; invertibleAt ; s ; promotion-datum)

module _ {A₁ A₂ : Type} (a₂ : A₂) where

  -- the object of comparisons of accumulated data X₁ over A₁ and X₂ over A₂, over the product
  Cmp : Fam A₁ → Fam A₂ → Fam (A₁ × A₂)
  Cmp X₁ X₂ (a₁ , b) = X₂ b → X₁ a₁

  -- the fibre of s over (a₁, b) is the path space a₂ ≡ b: over the base point, Ω(A₂, a₂)
  fiber-s : (a₁ : A₁) (b : A₂) → Iso (fiber (s a₂) (a₁ , b)) (a₂ ≡ b)
  Iso.fun (fiber-s a₁ b) (a , p) = cong snd p
  Iso.inv (fiber-s a₁ b) q = a₁ , λ j → a₁ , q j
  Iso.rightInv (fiber-s a₁ b) q = refl
  Iso.leftInv (fiber-s a₁ b) (a , p) i = fst (p (~ i)) , λ j → fst (p (~ i ∨ j)) , snd (p j)

  -- **the cell of s is invertible on every family of n-types when A₂ is (n+1)-connected**
  module _ (n : ℕ) (connA₂ : isConnected (suc n) A₂) (Y : Fam (A₁ × A₂))
    (hY : (a₁ : A₁) (b : A₂) → isOfHLevel n (Y (a₁ , b))) where

    private
      ev : (a₁ : A₁) → ((b : A₂) → Y (a₁ , b)) ≃ (Unit → Y (a₁ , a₂))
      ev a₁ = _ , elim.isEquivPrecompose (λ (_ : Unit) → a₂) n (λ b → Y (a₁ , b) , hY a₁ b)
                    (isConnectedPoint n connA₂ a₂)

      inv : Γ/ (q* (s a₂) Y) → Γ/ Y
      inv τ (a₁ , b) = invEq (ev a₁) (λ _ → τ a₁) b

    cell-s-invertible : invertibleAt (s a₂) Y
    cell-s-invertible = isoToIsEquiv (iso (cell (s a₂) Y) inv
      (λ τ → funExt λ a₁ → λ i → secEq (ev a₁) (λ _ → τ a₁) i tt)
      (λ σ → funExt λ { (a₁ , b) i → retEq (ev a₁) (λ b' → σ (a₁ , b')) i b }))

    -- **the promotion datum is contractible at every accumulated section: the passive case**
    passive : (σ : Γ/ (q* (s a₂) Y)) → isContr (promotion-datum a₂ Y σ)
    passive σ = equiv-proof cell-s-invertible σ

  -- on comparison objects, only the truncation of the A₁-side data matters
  passive-Cmp : (n : ℕ) (connA₂ : isConnected (suc n) A₂) (X₁ : Fam A₁) (X₂ : Fam A₂)
    → ((a₁ : A₁) → isOfHLevel n (X₁ a₁))
    → (σ : Γ/ (q* (s a₂) (Cmp X₁ X₂))) → isContr (promotion-datum a₂ (Cmp X₁ X₂) σ)
  passive-Cmp n connA₂ X₁ X₂ h = passive n connA₂ (Cmp X₁ X₂) (λ a₁ b → isOfHLevelΠ n λ _ → h a₁)
