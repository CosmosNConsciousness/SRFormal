{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The flat modality ♭ (Stage 13; card 104). Shulman, "Brouwer's fixed-point theorem in
  real-cohesive HoTT" (arXiv:1509.07584v3), §4.2, Figure 5: ♭ is formed on crisp types, introduced
  on crisp elements, and eliminated by ♭-induction. Agda's --cohesion provides crisp (@♭)
  variables; ♭ is the data type below, as in agda-unimath's modal-type-theory.flat-modality.
-}
module SRFormal.Cohesion.Flat where

open import Cubical.Foundations.Prelude

data ♭ {@♭ ℓ : Level} (@♭ A : Type ℓ) : Type ℓ where
  con : (@♭ x : A) → ♭ A

-- the counit (−)♭ : ♭A → A  ([Sh] §4.2, (4.3))
ε : {@♭ ℓ : Level} {@♭ A : Type ℓ} → ♭ A → A
ε (con x) = x

-- ♭-induction with a cohesive scrutinee ([Sh] Figure 5)
♭-ind : {@♭ ℓ : Level} {ℓ' : Level} {@♭ A : Type ℓ} (C : ♭ A → Type ℓ')
  → ((@♭ x : A) → C (con x)) → (x : ♭ A) → C x
♭-ind C f (con x) = f x

-- ♭ on crisp maps ([Sh] (4.1))
♭-map : {@♭ ℓ ℓ' : Level} {@♭ A : Type ℓ} {@♭ B : Type ℓ'} (@♭ f : A → B) → ♭ A → ♭ B
♭-map f (con x) = con (f x)

-- naturality of the counit
ε-natural : {@♭ ℓ ℓ' : Level} {@♭ A : Type ℓ} {@♭ B : Type ℓ'} (@♭ f : A → B) (x : ♭ A)
  → ε (♭-map f x) ≡ f (ε x)
ε-natural f (con x) = refl
