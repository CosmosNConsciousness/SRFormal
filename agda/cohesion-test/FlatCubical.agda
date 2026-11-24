module FlatCubical where
-- computation of ♭ under --cubical: ε commutes with transp and hcomp definitionally
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp ; primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import FlatTest

ε-transp : {@♭ A : Set} (@♭ a : A) → ε (transp (λ _ → ♭ A) i0 (con a)) ≡ transp (λ _ → A) i0 a
ε-transp {A} a = λ _ → transp (λ _ → A) i0 a

-- on a formal hcomp of ♭ A, ε reduces to an hcomp in A (the generated hcomp clause)
ε-hcomp : {@♭ A : Set} (@♭ a : A) (φ : I)
  → ε (hcomp {φ = φ} (λ _ _ → con a) (con a)) ≡ hcomp {φ = φ} (λ i _ → transp (λ _ → A) i a) (transp (λ _ → A) i0 a)
ε-hcomp {A} a φ = λ _ → hcomp {φ = φ} (λ i _ → transp (λ _ → A) i a) (transp (λ _ → A) i0 a)
