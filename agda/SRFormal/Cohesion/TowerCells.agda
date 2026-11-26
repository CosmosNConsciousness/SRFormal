{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Phase (d), items 4 and 3: promotion, and obstruction cells as failures of base change
  (Stage 16; card 123).

  P1 Def minimal-resolving: "The minimal resolving classifier of the pair (ω₁,ω₂) is the product
  A_{ω₁} × A_{ω₂} … The promotion datum is the relational obstruction …: the homotopy fiber of the
  relational cell at the data the tower has accumulated, an object of 𝓔_dSt." "When the
  accumulated data extend over the product, the promotion datum is trivial". P1 §2.3.1: "η_q : id ⇒
  (c_q)_* c_q^*. On sections at a datum X of 𝓔_dSt/D it is the restriction map Γ_{/D}(X) →
  Γ_{/D′}(q^*X), and it is invertible at X exactly when every section of X over D′ extends
  uniquely over D." Rem classifying-objects-status: "Every obstruction forces a promotion, and the
  specification respects this".

  Internally the cell at X is `res q X` (TowerContexts); "invertible at X" is isEquiv. It is
  invertible at every X exactly when q is an equivalence (`cell-invertible-all→equiv`, Yoneda, and
  the converse). The promotion datum is a fibre of res along the base-point section; it is trivial
  exactly when the accumulated data extend uniquely. A tower specification records the model's
  choices, including "every obstruction forces a promotion" as a field.
-}
module SRFormal.Cohesion.TowerCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)

open import SRFormal.Cohesion.TowerContexts

------------------------------------------------------------------------
-- Item 3: the cell of a map of classifiers, and its invertibility

module _ {D' D : Type} (q : D' → D) where

  -- the cell at a datum X: restriction of sections
  cell : (X : Fam D) → Γ/ X → Γ/ (q* q X)
  cell = res q

  invertibleAt : Fam D → Type
  invertibleAt X = isEquiv (cell X)

  -- "invertible at X exactly when every section over D′ extends uniquely over D"
  extends-uniquely : (X : Fam D) → invertibleAt X ≃ ((s' : Γ/ (q* q X)) → isContr (fiber (cell X) s'))
  extends-uniquely X = propBiimpl→Equiv (isPropIsEquiv _) (isPropΠ λ _ → isPropIsContr)
    equiv-proof (λ h → record { equiv-proof = h })

-- the cell is invertible everywhere when q is an equivalence
equiv→cell-invertible : {D' D : Type} (e : D' ≃ D) (X : Fam D) → invertibleAt (equivFun e) X
equiv→cell-invertible {D'} {D} e = EquivJ (λ D' e → (X : Fam D) → invertibleAt (equivFun e) X)
  (λ X → idIsEquiv _) e

-- **Yoneda: if the cell is invertible at every (constant) datum, q is an equivalence**
cell-invertible-all→equiv : {D' D : Type} (q : D' → D)
  → ((X : Fam D) → invertibleAt q X) → isEquiv q
cell-invertible-all→equiv {D'} {D} q h = isoToIsEquiv (iso q g sec ret)
  where
  -- precomposition with q into D′ is an equivalence; g is the preimage of the identity
  P' : (D → D') ≃ (D' → D')
  P' = cell q (λ _ → D') , h (λ _ → D')
  g : D → D'
  g = invEq P' (λ d' → d')
  ret : (d' : D') → g (q d') ≡ d'
  ret d' i = secEq P' (λ d' → d') i d'
  -- precomposition with q into D is injective, and (q ∘ g) ∘ q = id ∘ q
  P : (D → D) ≃ (D' → D)
  P = cell q (λ _ → D) , h (λ _ → D)
  sec : (d : D) → q (g d) ≡ d
  sec d i = path i d
    where
    open import Cubical.Foundations.Equiv.Properties using (congEquiv)
    path : Path (D → D) (λ d → q (g d)) (λ d → d)
    path = invEq (congEquiv {x = λ d → q (g d)} {y = λ d → d} P) (funExt λ d' → cong q (ret d'))

------------------------------------------------------------------------
-- Item 4: promotion

-- the minimal resolving classifier: the product, by its universal property
product-universal : (C A₁ A₂ : Type) → ((C → A₁) × (C → A₂)) ≃ (C → A₁ × A₂)
product-universal C A₁ A₂ = isoToEquiv (iso (λ (f , g) c → f c , g c) (λ h → fst ∘ h , snd ∘ h)
  (λ _ → refl) (λ _ → refl))

module _ {A₁ A₂ : Type} (a₂ : A₂) where

  -- the base-point section s : A₁ → A₁ × A₂
  s : A₁ → A₁ × A₂
  s a = a , a₂

  -- the promotion datum at accumulated data σ (a section of X along s): the fibre of the cell
  promotion-datum : (X : Fam (A₁ × A₂)) (σ : Γ/ (q* s X)) → Type
  promotion-datum X σ = fiber (cell s X) σ

  -- **the datum is trivial at every σ exactly when the cell is invertible** (the data extend
  -- uniquely over the product)
  datum-trivial : (X : Fam (A₁ × A₂))
    → ((σ : Γ/ (q* s X)) → isContr (promotion-datum X σ)) ≃ invertibleAt s X
  datum-trivial X = invEquiv (extends-uniquely s X)

------------------------------------------------------------------------
-- A tower specification (P1 Rem "Status of the classifying objects")

record TowerSpec (Disk : Type) : Type₁ where
  field
    -- the classifier that enters at each pass (Unit when none enters)
    letter : ℕ → Type
    -- promotion points: a new classifier enters
    promotes : ℕ → Type
    -- the classifier in force after n passes
    inForce : ℕ → Type
    -- the input at each pass: a map out of the infinitesimal step
    input : (n : ℕ) → Disk → inForce n
    -- obstructions, and the model's rule that every obstruction forces a promotion
    obstructs : ℕ → Type
    forces : (n : ℕ) → obstructs n → promotes n
