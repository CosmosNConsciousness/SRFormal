{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Corollaries of Eilenberg–MacLane recognition (Stage 10, milestone (c); cards 97–99).

  • The halting form (P1 eq. (halting), with the shape left as a parameter): for a pointed,
    k-connected X with π_{k+1} X ≅ E, the truncation τ_{≤k+1} X is K(E, k+1). X stands in for
    Π Ê_ω; the shape modality itself is out of reach.
  • The Postnikov map: for a (k−1)-connected pointed type G, G → τ_{≤k} G ≃∙ K(π_k G, k), an
    isomorphism on π_k (k = 1 for any π₁; k ≥ 2 with π_k abelian).
  • At U(1): S¹ ≃∙ K(ℤ,1); the coHomK model of K(ℤ,2) used in the cohomology cards is the EM
    model, coHomK 2 ≃∙ K(ℤ,2); and τ_{≤2} S² ≃∙ K(ℤ,2).
-}
module SRFormal.EMCorollaries where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.S1 using (S¹ ; isGroupoidS¹)
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Truncation as T
  using (hLevelTrunc ; hLevelTrunc∙ ; ∣_∣ₕ ; isOfHLevelTrunc ; truncOfTruncIso)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅ℤ)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.ZCohomology.Base using (coHomK ; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn)

open import SRFormal.EMRecognition using (EM₁-recognition ; EM-recognition)
open import SRFormal.Delooping using (π₂K₂≅ℤ)

private
  variable
    ℓ : Level

-- truncation preserves connectivity below its level
private
  isConnectedTrunc : {A : Type ℓ} (k : ℕ) → isConnected (2 + k) A
    → isConnected (2 + k) (hLevelTrunc (3 + k) A)
  isConnectedTrunc {A = A} k h = isOfHLevelRetractFromIso 0 (invIso (truncOfTruncIso (2 + k) 1)) h

------------------------------------------------------------------------
-- The halting form

module _ (E : AbGroup ℓ) (k : ℕ) (X : Pointed ℓ) (conn : isConnected (2 + k) (typ X))
         (e : GroupIso (πGr k X) (AbGroup→Group E)) where

  -- **P1 eq. (halting), shape as a parameter**: τ_{≤k+1} X ≃∙ K(E, k+1)
  halting : EM∙ E (suc k) ≃∙ hLevelTrunc∙ (3 + k) X
  halting = EM-recognition E k (hLevelTrunc∙ (3 + k) X) (isConnectedTrunc k conn)
    (isOfHLevelTrunc (3 + k)) (compGroupIso (invGroupIso (πTruncGroupIso k)) e)

------------------------------------------------------------------------
-- The Postnikov map

module _ (G : Pointed ℓ) where

  -- k = 1: G connected; τ_{≤1} G ≃∙ K(π₁ G, 1), for any π₁
  postnikov₁ : isConnected 2 (typ G) → (EM₁ (πGr 0 G) , embase) ≃∙ hLevelTrunc∙ 3 G
  postnikov₁ conn = EM₁-recognition (πGr 0 G) (hLevelTrunc∙ 3 G) (isConnectedTrunc 0 conn)
    (isOfHLevelTrunc 3) (invGroupIso (πTruncGroupIso 0))

  postnikov-map₁ : isConnected 2 (typ G) → typ G → EM₁ (πGr 0 G)
  postnikov-map₁ conn x = invEq (fst (postnikov₁ conn)) ∣ x ∣ₕ

  -- k = j + 2 ≥ 2: π_k G is abelian
  πAb : (j : ℕ) → AbGroup ℓ
  πAb j = Group→AbGroup (πGr (suc j) G) (π-comm j)

  -- G (k−1)-connected:  τ_{≤k} G ≃∙ K(π_k G, k)
  postnikov : (j : ℕ) → isConnected (3 + j) (typ G)
    → EM∙ (πAb j) (suc (suc j)) ≃∙ hLevelTrunc∙ (4 + j) G
  postnikov j conn = halting (πAb j) (suc j) G conn idGroupIso

  -- the Postnikov map G → τ_{≤k} G ≃ K(π_k G, k)
  postnikov-map : (j : ℕ) → isConnected (3 + j) (typ G) → typ G → EM (πAb j) (suc (suc j))
  postnikov-map j conn x = invEq (fst (postnikov j conn)) ∣ x ∣ₕ

------------------------------------------------------------------------
-- At U(1)

-- S¹ ≃∙ K(ℤ,1)
S¹≃∙K₁ : EM∙ ℤAbGroup 1 ≃∙ S₊∙ 1
S¹≃∙K₁ = EM-recognition ℤAbGroup 0 (S₊∙ 1) (sphereConnected 1) isGroupoidS¹ (πₙSⁿ≅ℤ 0)

-- the coHomK model of K(ℤ,2) (cards 81–86) agrees with the EM model (cards 83, 87)
K₂-models : EM∙ ℤAbGroup 2 ≃∙ coHomK-ptd 2
K₂-models = EM-recognition ℤAbGroup 1 (coHomK-ptd 2) (isConnectedKn 1) (isOfHLevelTrunc 4) π₂K₂≅ℤ

-- τ_{≤2} S² ≃∙ K(ℤ,2): the halting form at U(1) for a 1-connected X with π₂ X ≅ ℤ
τ₂S²≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ hLevelTrunc∙ 4 (S₊∙ 2)
τ₂S²≃∙K₂ = halting ℤAbGroup 1 (S₊∙ 2) (sphereConnected 2) (πₙSⁿ≅ℤ 1)
