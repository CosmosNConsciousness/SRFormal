-- (flags are given on the command line by flagtest.sh, so this file has no OPTIONS pragma)
module FlatTest where
-- ♭ as a data type with a crisp field; its counit; its induction (Shulman 2018, §4)
open import Agda.Primitive

data ♭ {@♭ ℓ : Level} (@♭ A : Set ℓ) : Set ℓ where
  con : (@♭ x : A) → ♭ A

-- counit ε : ♭A → A  (matches on a cohesive argument of type ♭ A: needs only --cohesion)
ε : {@♭ ℓ : Level} {@♭ A : Set ℓ} → ♭ A → A
ε (con x) = x

-- ♭-induction into a family over ♭ A
♭-ind : {@♭ ℓ ℓ' : Level} {@♭ A : Set ℓ} (C : ♭ A → Set ℓ')
  → ((@♭ x : A) → C (con x)) → (x : ♭ A) → C x
♭-ind C f (con x) = f x

-- functoriality on crisp maps
♭-map : {@♭ ℓ ℓ' : Level} {@♭ A : Set ℓ} {@♭ B : Set ℓ'} (@♭ f : A → B) → ♭ A → ♭ B
♭-map f (con x) = con (f x)
