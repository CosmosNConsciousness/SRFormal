module FlatSplit where
-- the comultiplication ♭A → ♭♭A: matches on a *crisp* argument, so needs --flat-split
open import FlatTest

δ : {@♭ ℓ : _} {@♭ A : Set ℓ} → (@♭ x : ♭ A) → ♭ (♭ A)
δ (con x) = con (con x)
