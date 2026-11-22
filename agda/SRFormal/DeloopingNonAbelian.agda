{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Lem "The shape corner deloops the obstruction group" (lem:delooping-id) at k = 0, for any
  discrete group E, abelian or not (card 89).

  P1 eq. (halting): "The first delooping exists for any group E, and further ones require E
  abelian, so k ≥ 1 forces E abelian. … when E is non-abelian, necessarily with k = 0, the
  detection is unstable." At k = 0 the iterated-delooping isomorphism is π₀(E) = E ≅ π₁(B E).
  B E is the library's EM₁ E (the delooping of a group as a 1-type with π₁ = E).
-}
module SRFormal.DeloopingNonAbelian where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; isSetSetTrunc)
open import Cubical.HITs.EilenbergMacLane1
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso)

module _ {ℓ : Level} (E : Group ℓ) where

  -- the delooping B E, pointed at its base point
  BE : Pointed ℓ
  BE = EM₁ E , embase

  private
    isSetΩBE : isSet (typ (Ω BE))
    isSetΩBE = emsquash _ _

  -- ΩB E ≃ E (library), as types
  ΩBE≅E : Iso (typ (Ω BE)) (fst E)
  ΩBE≅E = ΩEM₁Iso E

  -- P3 Lem 3.1 at k = 0:  E ≅ π₁(B E) as groups, for any group E
  π₁BE : GroupIso E (πGr 0 BE)
  Iso.fun (fst π₁BE) g = ∣ emloop g ∣₂
  Iso.inv (fst π₁BE) = ST.rec (GroupStr.is-set (snd E)) (Iso.fun (ΩEM₁Iso E))
  Iso.rightInv (fst π₁BE) =
    ST.elim (λ _ → isOfHLevelPath 2 isSetSetTrunc _ _)
      λ p → cong ∣_∣₂ (Iso.leftInv (ΩEM₁Iso E) p)
  Iso.leftInv (fst π₁BE) g = Iso.rightInv (ΩEM₁Iso E) g
  snd π₁BE = makeIsGroupHom λ g h → cong ∣_∣₂ (emloop-comp E g h)
