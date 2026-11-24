module CrispParam where
-- crisp ♭-induction (Shulman 2018, Thm 5.2) taken as a module parameter: no --flat-split needed
open import Agda.Primitive
open import Agda.Builtin.Cubical.Path
open import FlatTest

module _ (♭-crisp-ind : {@♭ ℓ ℓ' : Level} {@♭ A : Set ℓ} (C : (@♭ x : ♭ A) → Set ℓ')
                        → ((@♭ a : A) → C (con a)) → (@♭ x : ♭ A) → C x)
         (♭-crisp-β : {@♭ ℓ ℓ' : Level} {@♭ A : Set ℓ} (C : (@♭ x : ♭ A) → Set ℓ')
                        (f : (@♭ a : A) → C (con a)) (@♭ a : A) → ♭-crisp-ind C f (con a) ≡ f a) where

  -- the comultiplication ♭A → ♭♭A, now without --flat-split
  δ' : {@♭ ℓ : Level} {@♭ A : Set ℓ} → (@♭ x : ♭ A) → ♭ (♭ A)
  δ' = ♭-crisp-ind (λ _ → ♭ (♭ _)) (λ a → con (con a))

  δ'-β : {@♭ ℓ : Level} {@♭ A : Set ℓ} (@♭ a : A) → δ' (con a) ≡ con (con a)
  δ'-β a = ♭-crisp-β (λ _ → ♭ (♭ _)) (λ a → con (con a)) a
