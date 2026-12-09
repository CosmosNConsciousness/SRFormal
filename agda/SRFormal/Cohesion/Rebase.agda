{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Cards 81, 82, 85, 86, 91, 99 and 103 re-based on ʃU(1) (Stage 13 (b)).

  Stages 8–11 modelled U(1) by its homotopy type S¹ ≃ K(ℤ,1) and the shape corner by K(ℤ,2).
  Stage 13 proves, from the axioms, that these *are* the shapes (cards 106, 108):
      ʃU1≃S¹ : ʃU(1) ≃ S¹ (pointed),      ʃBU1≃∙K₂ : K(ℤ,2) ≃∙ ʃBU(1),
  for the one U(1) = R/ℤ of card 107. This module restates each card's results with ʃU(1) and
  ʃBU(1) in place of the models, by composing with those equivalences. (Card 80 is re-based
  separately, through the cover R → U(1) itself: ShapeCover.)
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (ℤ ; pos ; -_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base)
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; setTruncIso)
open import Cubical.HITs.Truncation as T using (∣_∣ₕ)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM)
open import Cubical.ZCohomology.Base using (coHomK ; coHomK-ptd ; coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import Cubical.HITs.EilenbergMacLane1 using (embase)

open import SRFormal.Cohesion.Axioms
open import SRFormal.Suspension using (χ₁ ; χ₂ ; two-Z ; two-Z-charge ; π₂K₂)
open import SRFormal.LargeGauge using (θ ; charge-θ ; π₀Map-S¹≅ℤ)
open import SRFormal.EMCorollaries using (S¹≃∙K₁ ; K₂-models)
open import SRFormal.CycleGraph using (Cyc ; π₀Map-Cyc≅ℤ)
open import SRFormal.ChargeWitness using (Φ)
open import SRFormal.Bidirectional using (g*u ; [σ] ; [η]O ; class-equation ; class-is-charge)
open import SRFormal.SphereJ using (J-S² ; isContr-J-S²)
open import SRFormal.Witness using (module Witness)

module SRFormal.Cohesion.Rebase
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.U1Group Rring char0 using (G ; ιhom ; U1) renaming (π to πU)
open import SRFormal.Cohesion.ShapeCircle J♭crisp S¹crisp Rring r♭→ using (ʃ)
open import SRFormal.Cohesion.CircleU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃU1≃S¹ ; ʃU1≃S¹-pt ; ʃBU1≃∙K₂)

open CommRingStr (snd Rring) using (0r)

------------------------------------------------------------------------
-- The two shapes, pointed

-- ʃU(1), at the class of 0
ʃU1∙ : Pointed ℓ-zero
ʃU1∙ = ʃ (fst U1) , ∣ πU 0r ∣

-- ʃBU(1)
ʃBU1∙ : Pointed ℓ-zero
ʃBU1∙ = ʃ (EM₁ U1) , ∣ embase ∣

ʃU1≃∙S¹ : ʃU1∙ ≃∙ S₊∙ 1
ʃU1≃∙S¹ = ʃU1≃S¹ , ʃU1≃S¹-pt

-- **card 99, re-based: ΠU(1) ≃ Bℤ** (P1 eq. (u1-shape)), K(ℤ,1) ≃∙ ʃU(1)
K₁≃∙ʃU1 : EM∙ ℤAbGroup 1 ≃∙ ʃU1∙
K₁≃∙ʃU1 = compEquiv∙ S¹≃∙K₁ (invEquiv∙ ʃU1≃∙S¹)

-- card 99, re-based: both models of K(ℤ,2) are ʃBU(1)
K₂≃∙ʃBU1 : EM∙ ℤAbGroup 2 ≃∙ ʃBU1∙
K₂≃∙ʃBU1 = ʃBU1≃∙K₂

coHomK₂≃∙ʃBU1 : coHomK-ptd 2 ≃∙ ʃBU1∙
coHomK₂≃∙ʃBU1 = compEquiv∙ (invEquiv∙ K₂-models) K₂≃∙ʃBU1

------------------------------------------------------------------------
-- Card 81, re-based: H¹(S¹; ℤ) ≅ π₂(ʃBU(1)), with Σ sending n to n

-- these isomorphisms are opaque, as the delooping isomorphisms of card 83 are: comparing terms
-- that mention them would otherwise unfold the recognition proof of card 108
opaque
  πK₂≅πʃ : GroupIso (πGr 1 (coHomK-ptd 2)) (πGr 1 ʃBU1∙)
  πK₂≅πʃ = GroupEquiv→GroupIso (πIso coHomK₂≃∙ʃBU1 1)

-- π₂(ʃBU(1)) ≅ ℤ
π₂ʃBU1≅ℤ : GroupIso (πGr 1 ʃBU1∙) ℤGroup
π₂ʃBU1≅ℤ = compGroupIso (invGroupIso πK₂≅πʃ) π₂K₂

-- P1 Lem two-Z, with the shape corner ʃBU(1)
two-Z-ʃ : GroupIso (coHomGr 1 (S₊ 1)) (πGr 1 ʃBU1∙)
two-Z-ʃ = compGroupIso two-Z πK₂≅πʃ

two-Z-ʃ-charge : (c : coHom 1 (S₊ 1))
  → Iso.fun (fst π₂ʃBU1≅ℤ) (Iso.fun (fst two-Z-ʃ) c) ≡ Iso.fun (fst χ₁) c
two-Z-ʃ-charge c = cong (Iso.fun (fst π₂K₂)) (Iso.leftInv (fst πK₂≅πʃ) _) ∙ two-Z-charge c

-- P1 Lem two-Z by the paper's chain π₂K(ℤ,2) ≅ [S², K(ℤ,2)]_* ≅ H̃²(S²) (the direct route,
-- card 206), with the shape corner ʃBU(1); charge n goes to −n in card 81's ℤ-coordinate
open import SRFormal.TwoZDirect using (two-Z-direct ; two-Z-direct-charge)
open import Cubical.Data.Int using (-_)

two-Z-direct-ʃ : GroupIso (coHomGr 1 (S₊ 1)) (πGr 1 ʃBU1∙)
two-Z-direct-ʃ = compGroupIso two-Z-direct πK₂≅πʃ

two-Z-direct-ʃ-charge : (c : coHom 1 (S₊ 1))
  → Iso.fun (fst π₂ʃBU1≅ℤ) (Iso.fun (fst two-Z-direct-ʃ) c) ≡ - (Iso.fun (fst χ₁) c)
two-Z-direct-ʃ-charge c =
  cong (Iso.fun (fst π₂K₂)) (Iso.leftInv (fst πK₂≅πʃ) _) ∙ two-Z-direct-charge c

------------------------------------------------------------------------
-- Cards 82 and 91, re-based: gauge transformations X → ʃU(1)

-- maps into ʃU(1) are maps into S¹
postʃ : (X : Type) → Iso ∥ (X → ʃ (fst U1)) ∥₂ ∥ (X → S¹) ∥₂
postʃ X = setTruncIso (iso (equivFun ʃU1≃S¹ ∘_) (invEq ʃU1≃S¹ ∘_)
  (λ f → funExt λ x → secEq ʃU1≃S¹ (f x)) (λ f → funExt λ x → retEq ʃU1≃S¹ (f x)))

-- P1 Lem large-gauge-charge, homotopy form at X = S¹: π₀(S¹ → ʃU(1)) ≅ ℤ
π₀Map-S¹-ʃU1≅ℤ : Iso ∥ (S¹ → ʃ (fst U1)) ∥₂ ℤ
π₀Map-S¹-ʃU1≅ℤ = compIso (postʃ S¹) π₀Map-S¹≅ℤ

-- the winding-n gauge transformation, into ʃU(1)
θʃ : ℤ → S¹ → ʃ (fst U1)
θʃ n = invEq ʃU1≃S¹ ∘ θ n

charge-θʃ : (n : ℤ) → Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ θʃ n ∣₂ ≡ n
charge-θʃ n = cong (Iso.fun π₀Map-S¹≅ℤ) (cong ∣_∣₂ (funExt λ x → secEq ʃU1≃S¹ (θ n x))) ∙ charge-θ n

θʃ-surj : (c : ∥ (S¹ → ʃ (fst U1)) ∥₂) → ∣ θʃ (Iso.fun π₀Map-S¹-ʃU1≅ℤ c) ∣₂ ≡ c
θʃ-surj c = isoFunInjective π₀Map-S¹-ʃU1≅ℤ _ _ (charge-θʃ (Iso.fun π₀Map-S¹-ʃU1≅ℤ c))

-- P2 Cor 6.14 / P1 §4.6 at X = |C_N|: π₀(|C_N| → ʃU(1)) ≅ ℤ
π₀Map-Cyc-ʃU1≅ℤ : (M : ℕ) → Iso ∥ (Cyc M → ʃ (fst U1)) ∥₂ ℤ
π₀Map-Cyc-ʃU1≅ℤ M = compIso (postʃ (Cyc M)) (π₀Map-Cyc≅ℤ M)

------------------------------------------------------------------------
-- Card 86, re-based: Φ : ℤ ≅ π₂(ʃBU(1)), with 2-loop representatives

opaque
  Φʃ : GroupIso ℤGroup (πGr 1 ʃBU1∙)
  Φʃ = compGroupIso Φ πK₂≅πʃ

  -- ℤ ≅ π₂(ʃBU(1)) as the inverse of π₂ʃBU1≅ℤ: the class map used by the Steps below
  ʃclass : GroupIso ℤGroup (πGr 1 ʃBU1∙)
  ʃclass = invGroupIso π₂ʃBU1≅ℤ

private
  ʃBU1-lvl : isOfHLevel 4 (typ ʃBU1∙)
  ʃBU1-lvl = isOfHLevelRespectEquiv 4 (fst K₂≃∙ʃBU1) (hLevelEM ℤAbGroup 2)

isSetΩ²ʃBU1 : isSet (typ ((Ω^ 2) ʃBU1∙))
isSetΩ²ʃBU1 = isOfHLevelPath' 2 (isOfHLevelPath' 3 ʃBU1-lvl _ _) _ _

-- P3 Thm 4.1 at U(1): each Φʃ(n) is a 2-loop in ʃBU(1), Φʃ(−n) = −Φʃ(n), trivial composite
module ChargeWitnessʃ = Witness ℤGroup ʃBU1∙ 1 Φʃ isSetΩ²ʃBU1

------------------------------------------------------------------------
-- Card 85, re-based: bidirectional stability for a gauge transformation into ʃU(1)

module Stepsʃ = Witness ℤGroup ʃBU1∙ 1 ʃclass isSetΩ²ʃBU1

module _ (g : S₊∙ 1 →∙ ʃU1∙) where

  -- g as a based map into K(ℤ,1), through ʃU(1) ≃ S¹ ≃ K(ℤ,1)
  gK : S₊∙ 1 →∙ coHomK-ptd 1
  gK = (λ x → k₁ (equivFun ʃU1≃S¹ (fst g x))) , cong (k₁ ∘ equivFun ʃU1≃S¹) (snd g) ∙ cong k₁ ʃU1≃S¹-pt
    where
    k₁ : S¹ → coHomK 1
    k₁ y = ∣ y ∣ₕ

  -- the charge of g is its class in π₀(S¹ → ʃU(1)) ≅ ℤ
  charge-gK : Iso.fun (fst χ₁) (g*u gK) ≡ Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂
  charge-gK = refl

  -- the obstruction 2-loop η̄ and the extracted 2-loop σ, now in ʃBU(1)
  opaque
    η̄ʃ σʃ : typ ((Ω^ 2) ʃBU1∙)
    η̄ʃ = Stepsʃ.loopOf (Iso.fun (fst χ₂) ([η]O gK))
    σʃ = Stepsʃ.loopOf (Iso.fun (fst χ₂) ([σ] gK))

  opaque
    unfolding η̄ʃ σʃ

    -- σ has class n, the charge of g
    σʃ-class : Stepsʃ.Ψf ∣ σʃ ∣₂ ≡ Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂
    σʃ-class = Stepsʃ.loopOf-has-class (Iso.fun (fst χ₂) ([σ] gK))
      ∙ cong (Iso.fun (fst χ₂)) (class-equation gK) ∙ class-is-charge gK ∙ charge-gK

    -- Step 2′: the return 2-path σ⁻¹ has class −n, n the charge of g in π₀(S¹ → ʃU(1)) ≅ ℤ
    -- (round of 9 December: the right-hand side is stated on ʃU(1), not through coHomK)
    σʃ⁻¹-class : Stepsʃ.Ψf ∣ sym σʃ ∣₂ ≡ - (Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂)
    σʃ⁻¹-class = Stepsʃ.sym-loop-class (Iso.fun (fst χ₂) ([σ] gK))
      ∙ cong -_ (cong (Iso.fun (fst χ₂)) (class-equation gK) ∙ class-is-charge gK ∙ charge-gK)

    -- Step 3: η̄ · σ⁻¹ is the identity 2-path refl_refl, in ʃBU(1)
    bidirectionalʃ : η̄ʃ ∙ sym σʃ ≡ refl
    bidirectionalʃ = Stepsʃ.loop-sym-cancel (cong (Iso.fun (fst χ₂)) (sym (class-equation gK)))

------------------------------------------------------------------------
-- Card 103, re-based: J(S²) = 0 with real coefficients the line R

private
  Rab : AbGroup ℓ-zero
  Rab = CommRing→AbGroup Rring

  ιAb : AbGroupHom ℤAbGroup Rab
  ιAb = fst ιhom , makeIsGroupHom (IsGroupHom.pres· (snd ιhom))

-- J(S²) = H¹(S²; R)/H¹(S²; ℤ) is trivial, for the line R and the inclusion ℤ → R
isContr-J-S²-line : isContr (J-S² Rab ℤAbGroup ιAb)
isContr-J-S²-line = isContr-J-S² Rab ℤAbGroup ιAb
