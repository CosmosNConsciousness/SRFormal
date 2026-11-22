{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Prop "Pre-Spectral Identity Type Defect" (prop:defect), its type-theoretic content at U(1):

    • the second-order identity type Id_{Id_Y(A,A)}(refl, refl) = Ω²(Y, A), for the shape corner
      Y = K(ℤ,2), is a group isomorphic to ℤ (as a type Ω²K(ℤ,2) ≃ ℤ; with path composition,
      π₂(K(ℤ,2)) ≅ ℤ);
    • the canonical term refl_refl has class 0;
    • the class that cancels n is −n.

  That [η]_O = n is the class the causal transition produces (a statement about the tower), and
  that the tower data alone supply no term of class −n (a statement about construction, not
  inhabitation, P3 Rem "The obstruction class"), are not stated here. The formal content of the
  latter is the Lean result End_{Bord^dir_1}(x) ≅ (ℕ, +, 0) with f not invertible (cards 1, 2).
-}
module SRFormal.Defect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int using (ℤ ; isSetℤ ; pos ; -_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base

open import SRFormal.Delooping using (πK ; ΩK)
open import SRFormal.Witness using (module Witness)

-- the shape corner at U(1)
K₂ : Pointed₀
K₂ = coHomK-ptd 2

-- the second-order identity type at the base point
Id² : Type
Id² = Path (Path (typ K₂) (pt K₂) (pt K₂)) refl refl

Id²-is-Ω² : Id² ≡ typ ((Ω^ 2) K₂)
Id²-is-Ω² = refl

-- it is ℤ as a type ...
Id²≃ℤ : Id² ≃ ℤ
Id²≃ℤ = ΩK 1

isSetId² : isSet Id²
isSetId² = isOfHLevelRespectEquiv 2 (invEquiv Id²≃ℤ) isSetℤ

-- ... and, with composition of 2-paths, a group isomorphic to ℤ.  Re-exported from the generic
-- SRFormal.Witness with Φ = πK 1 : ℤ ≅ π₂(K(ℤ,2)):
--   class        : π₂(K(ℤ,2)) ≅ ℤ                       (Ψ = Φ⁻¹, "the class of")
--   class-of     : π₂(K(ℤ,2)) → ℤ
--   refl-has-class-0 : class-of ∣ refl ∣₂ ≡ 0
--   cancelling-class n x : (Φ n · x ≡ 1 → class-of x ≡ −n) × (class-of x ≡ −n → Φ n · x ≡ 1)
--   twoPath n    : Id², the 2-path of class n;   twoPath-class : class-of ∣ twoPath n ∣₂ ≡ n
--   twoPath-inv  : twoPath (−n) ≡ sym (twoPath n)
open Witness ℤGroup K₂ 1 (πK 1) isSetId² public
  using ()
  renaming ( Ψ to class ; Ψf to class-of ; Φf to ofClass
           ; refl-class to refl-has-class-0
           ; cancels-iff to cancelling-class
           ; loopOf to twoPath ; loopOf-has-class to twoPath-class
           ; loopOf-inv to twoPath-inv )
