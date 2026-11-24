{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
module ReuseCards where
-- a --cohesion module can import the Stage 8–11 modules (checked with --cubical --safe --guardedness)
-- and the library's nullification HIT, from which ʃ would be built
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Nullification using (Null)
open import SRFormal.EMRecognition using (EM-recognition)
open import SRFormal.SphereJ using (H¹S²≡0)
open import FlatTest

-- ♭ applied to a type from the library, and its counit
♭Typeᵢ : {@♭ ℓ : Level} (@♭ A : Type ℓ) → Type ℓ
♭Typeᵢ A = ♭ A

εᵢ : {@♭ ℓ : Level} {@♭ A : Type ℓ} → ♭ A → A
εᵢ = ε
