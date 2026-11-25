{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Phase (d), item 2: the slices 𝓔/A_ω as contexts over A_ω (Stage 16; card 121).

  P1 §2.2: "Under it a classifier is a type context and its slice is the category of types in that
  context. The product of two classifiers is the extension of one context by the other, and its
  slice is the fiber product of the two slices", eq. (slice-product). §2.3: "Successive levels form
  a type telescope over 𝓔_dSt: 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′ is the extension of the context of level
  ω_n by the type A′". Eq. (laxator): "μ_{ω₁,ω₂} : A_{ω₁} × A_{ω₂} → A_{ω₁⊗ω₂} … is an equivalence".

  Internally: an object of the slice over A is a family A → Type (`slice≃fam`, univalence); a map
  q : D′ → D gives pullback q* (precomposition) with Σ_q ⊣ q* ⊣ Π_q, as equivalences of
  fibrewise-map types; Γ_{/A} is the dependent product. The slice-product equation, the telescope,
  and μ for words of classifiers are equivalences of types. No axioms are used.
-}
module SRFormal.Cohesion.TowerContexts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.List using (List ; [] ; _∷_ ; _++_)
open import Cubical.Functions.Fibration using (fibrationEquiv)

------------------------------------------------------------------------
-- The slice over A, as families over A

Slice : Type → Type₁
Slice A = Σ[ X ∈ Type ] (X → A)

Fam : Type → Type₁
Fam A = A → Type

-- **an object of 𝓔/A is a type in context A**
slice≃fam : (A : Type) → Slice A ≃ Fam A
slice≃fam A = fibrationEquiv A ℓ-zero

-- the sections functor Γ_{/A} : 𝓔/A → ∞Grpd is the dependent product
Γ/ : {A : Type} → Fam A → Type
Γ/ {A} X = (a : A) → X a

-- maps in the slice
Hom/ : {A : Type} → Fam A → Fam A → Type
Hom/ {A} P Q = (a : A) → P a → Q a

------------------------------------------------------------------------
-- Base change along q : D′ → D:  Σ_q ⊣ q* ⊣ Π_q

module _ {D' D : Type} (q : D' → D) where

  q* : Fam D → Fam D'
  q* X d' = X (q d')

  Σq : Fam D' → Fam D
  Σq P d = Σ[ w ∈ fiber q d ] P (fst w)

  Πq : Fam D' → Fam D
  Πq P d = (w : fiber q d) → P (fst w)

  Σ⊣q* : (P : Fam D') (Q : Fam D) → Hom/ (Σq P) Q ≃ Hom/ P (q* Q)
  Σ⊣q* P Q = isoToEquiv (iso to from (λ g → funExt λ d' → funExt λ p → substRefl {B = Q} (g d' p)) ret)
    where
    to : Hom/ (Σq P) Q → Hom/ P (q* Q)
    to f d' p = f (q d') ((d' , refl) , p)
    from : Hom/ P (q* Q) → Hom/ (Σq P) Q
    from g d ((d' , r) , p) = subst Q r (g d' p)
    ret : (f : Hom/ (Σq P) Q) → from (to f) ≡ f
    ret f = funExt λ d → funExt λ ((d' , r) , p) →
      J (λ d r → subst Q r (f (q d') ((d' , refl) , p)) ≡ f d ((d' , r) , p))
        (substRefl {B = Q} (f (q d') ((d' , refl) , p))) r

  q*⊣Π : (Q : Fam D) (P : Fam D') → Hom/ (q* Q) P ≃ Hom/ Q (Πq P)
  q*⊣Π Q P = isoToEquiv (iso to from sec ret)
    where
    to : Hom/ (q* Q) P → Hom/ Q (Πq P)
    to f d x (d' , r) = f d' (subst Q (sym r) x)
    from : Hom/ Q (Πq P) → Hom/ (q* Q) P
    from g d' x = g (q d') x (d' , refl)
    ret : (f : Hom/ (q* Q) P) → from (to f) ≡ f
    ret f = funExt λ d' → funExt λ x → cong (f d') (substRefl {B = Q} x)
    sec : (g : Hom/ Q (Πq P)) → to (from g) ≡ g
    sec g = funExt λ d → funExt λ x → funExt λ (d' , r) →
      J (λ d r → (x : Q d) → g (q d') (subst Q (sym r) x) (d' , refl) ≡ g d x (d' , r))
        (λ x → cong (λ y → g (q d') y (d' , refl)) (substRefl {B = Q} x)) r x

  -- sections pull back by restriction (the component of the base-change cell, item 3)
  res : (X : Fam D) → Γ/ X → Γ/ (q* X)
  res X s d' = s (q d')

------------------------------------------------------------------------
-- Eq. (slice-product): 𝓔/(A₁ × A₂) ≃ 𝓔/A₁ ×_𝓔 𝓔/A₂

slice-product : (A₁ A₂ : Type) → Slice (A₁ × A₂) ≃ (Σ[ X ∈ Type ] (X → A₁) × (X → A₂))
slice-product A₁ A₂ = isoToEquiv (iso (λ (X , f) → X , (λ x → fst (f x)) , (λ x → snd (f x)))
  (λ (X , f , g) → X , λ x → f x , g x) (λ _ → refl) (λ _ → refl))

-- the telescope: families over the extended context are families in context
telescope : (A : Type) (A′ : A → Type) → Fam (Σ A A′) ≃ ((a : A) → Fam (A′ a))
telescope A A′ = isoToEquiv (iso (λ P a b → P (a , b)) (λ Q (a , b) → Q a b) (λ _ → refl) (λ _ → refl))

------------------------------------------------------------------------
-- Words of classifiers, A_ω, and μ (eq. laxator)

-- the classifier of a word: the product of its letters
A[_] : List Type → Type
A[ [] ] = Unit
A[ A ∷ ω ] = A × A[ ω ]

-- **μ_{ω₁,ω₂} : A_{ω₁} × A_{ω₂} ≃ A_{ω₁ ⊗ ω₂}**
μ : (ω₁ ω₂ : List Type) → (A[ ω₁ ] × A[ ω₂ ]) ≃ A[ ω₁ ++ ω₂ ]
μ [] ω₂ = isoToEquiv (iso snd (λ a → tt , a) (λ _ → refl) (λ _ → refl))
μ (A ∷ ω₁) ω₂ = compEquiv Σ-assoc-≃ (Σ-cong-equiv-snd (λ _ → μ ω₁ ω₂))

-- the tower map is the projection onto the classifier reached
tower-proj : (ω₁ ω₂ : List Type) → A[ ω₁ ++ ω₂ ] → A[ ω₁ ]
tower-proj ω₁ ω₂ a = fst (invEq (μ ω₁ ω₂) a)
