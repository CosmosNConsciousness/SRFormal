module FlatSplitCompute where
-- does flat-split matching compute on a transported crisp value under --cubical? (inductive ≡ to test conversion)
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import FlatTest
open import FlatSplit

-- a local identity type (every builtin one is declared --safe and cannot be imported here)
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

δ-transp : {@♭ A : Set} (@♭ a : A) → δ (transp (λ _ → ♭ A) i0 (con a)) ≡ con (con (transp (λ _ → A) i0 a))
δ-transp a = refl

open import Agda.Primitive.Cubical using () renaming (primHComp to hcomp)

-- δ on a formal hcomp of ♭ A with the empty system: it reduces through the generated hcomp clause
-- (with a non-empty system the reduct mentions the hcomp's interval variable in a crisp position,
--  which Agda rejects as "unusable cohesion"; that is the documented caveat)
δ-hcomp : {@♭ A : Set} (@♭ a : A)
  → δ (hcomp {φ = i0} (λ _ ()) (con a))
  ≡ con (con (hcomp {φ = i0} (λ _ ()) (transp (λ _ → A) i0 a)))
δ-hcomp a = refl
