{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The homotopy form of P1 Lem "Charge is the large gauge quotient" at X = S¹:

      π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹; ℤ) ≅ ℤ,

  with the winding reading: the class of the gauge transformation that winds along a loop ℓ is
  the winding of ℓ, and the winding-n transformation has charge n.

  Models: U(1) is replaced by its homotopy type S¹ (≃ K(ℤ,1) = coHomK 1 = ∥S¹∥₃); a gauge
  transformation on X = S¹ is a map S¹ → S¹. The smooth gauge group Gau(P) is not available.
-}
module SRFormal.LargeGauge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int using (ℤ)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Truncation as T using (∣_∣ₕ ; truncIdempotentIso)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (H¹-S¹≅ℤ)

-- K(ℤ,1) is the circle
K₁≃S¹ : coHomK 1 ≃ S¹
K₁≃S¹ = isoToEquiv (truncIdempotentIso 3 isGroupoidS¹)

-- H¹(S¹; ℤ) is, by definition, π₀ of the space of maps S¹ → K(ℤ,1)
H¹-is-π₀Map : coHom 1 (S₊ 1) ≡ ∥ (S₊ 1 → coHomK 1) ∥₂
H¹-is-π₀Map = refl

-- π₀(S¹ → S¹) ≅ H¹(S¹; ℤ), using U(1) ≃ S¹ ≃ K(ℤ,1)
π₀Map-S¹≅H¹ : Iso ∥ (S¹ → S¹) ∥₂ (coHom 1 (S₊ 1))
π₀Map-S¹≅H¹ = ST.setTruncIso (codomainIso (invIso (truncIdempotentIso 3 isGroupoidS¹)))

-- the charge: H¹(S¹; ℤ) ≅ ℤ (cubical library)
charge : GroupIso (coHomGr 1 (S₊ 1)) ℤGroup
charge = H¹-S¹≅ℤ

-- the gauge transformation that winds along a loop ℓ
windAlong : ΩS¹ → S¹ → S¹
windAlong ℓ base = base
windAlong ℓ (loop i) = ℓ i

-- the winding-n gauge transformation θ⁽ⁿ⁾
θ : ℤ → S¹ → S¹
θ n = windAlong (intLoop n)

-- the winding reading: the charge of the class of windAlong ℓ is the winding of ℓ
charge-winding : (ℓ : ΩS¹) → Iso.fun (fst charge) (Iso.fun π₀Map-S¹≅H¹ ∣ windAlong ℓ ∣₂) ≡ winding ℓ
charge-winding ℓ = refl

-- the winding-n gauge transformation has charge n
charge-θ : (n : ℤ) → Iso.fun (fst charge) (Iso.fun π₀Map-S¹≅H¹ ∣ θ n ∣₂) ≡ n
charge-θ n = windingℤLoop n

-- π₀(S¹ → S¹) ≅ ℤ
π₀Map-S¹≅ℤ : Iso ∥ (S¹ → S¹) ∥₂ ℤ
π₀Map-S¹≅ℤ = compIso π₀Map-S¹≅H¹ (fst charge)

-- every class of gauge transformations is that of some θ⁽ⁿ⁾, namely n = its charge
θ-surj : (c : ∥ (S¹ → S¹) ∥₂) → ∣ θ (Iso.fun π₀Map-S¹≅ℤ c) ∣₂ ≡ c
θ-surj c = sym (Iso.leftInv π₀Map-S¹≅ℤ ∣ θ (Iso.fun π₀Map-S¹≅ℤ c) ∣₂)
         ∙ cong (Iso.inv π₀Map-S¹≅ℤ) (charge-θ (Iso.fun π₀Map-S¹≅ℤ c))
         ∙ Iso.leftInv π₀Map-S¹≅ℤ c
