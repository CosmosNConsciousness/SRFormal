{-# OPTIONS --cubical --safe --guardedness #-}
{-
  (K(A,k) →∙ K(B,k)) ≅ Hom(A, B) and Hᵏ(X; A) ≅ Hom(πₖX, A) in every degree k ≥ 1
  (round of 9 December; card 202).

  Card 177 (EMMapsGeneral) proves both at k = 2. Here, for all abelian A, B and every k ≥ 1,
  with K(A,k) the Eilenberg–MacLane space of agda/cubical:
  • `Kn→∙Kn≅Hom k`: (K(A,k) →∙ K(B,k)) ≅ Hom(A, B), by induction on k: a pointed map out of
    K(A,k+1) = ‖Σ K_raw(A,k)‖ is a pointed map Σ K_raw(A,k) →∙ K(B,k+1) (truncation), hence a
    pointed map K_raw(A,k) →∙ ΩK(B,k+1) ≃∙ K(B,k) (Σ ⊣ Ω and the loop-space equivalence), hence
    a pointed map K(A,k) →∙ K(B,k) (truncation again); at k = 1 card 177's LoopHom≅Hom;
  • `idₙ↦id k`: the identity of K(A,k) goes to the identity of A;
  • for every pointed X with a delooping τ : K(E,k) ≃∙ τ_{≤k}X (k ≥ 2): `pointedτ≅`:
    (X →∙ K(A,k)) ≅ Hom(E, A), `Hⁿτ≅Hom`: Hᵏ(X; A) ≅ Hom(E, A), and `fundamentalτ↦id`: the
    fundamental class X → τ_{≤k}X ≃ K(E, k) goes to id_E;
  • with τ the Postnikov stage of a (k−1)-connected X: the same with E = πₖX (`pointedₙ≅`,
    `Hⁿ≅Hom`, `fundamentalₙ↦id`).
-}
module SRFormal.EMMapsAll where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙ ; rUnit ; lUnit)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.EilenbergMacLane1 as EM1 using (EM₁ ; embase ; emloop)
open import Cubical.HITs.Susp using (Susp ; north ; merid ; Susp∙)
open import Cubical.HITs.Susp.LoopAdjunction using (ΣΩAdjunction)
open import Cubical.HITs.Truncation as Trunc using (∣_∣ₕ ; hLevelTrunc∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; setTruncIdempotentIso)
open import Cubical.Homotopy.EilenbergMacLane.Base
  using (EM ; EM∙ ; EM-raw ; EM-raw∙ ; ptEM-raw ; EM-raw→EM ; 0ₖ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1 ; ΩEM+1→EM ; EM→ΩEM+1 ; EM→ΩEM+1-0ₖ ; isOfHLevel↑∙ ; isHomogeneousEM ; ΩEM₁Iso)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom ; coHom≅coHomRed)

open import SRFormal.EMMaps using (EM₁→∙≅)
open import SRFormal.EMMapsGeneral using (LoopHom≅Hom)
open import SRFormal.EMCorollaries using (πAb ; postnikov)

module _ (A B : AbGroup ℓ-zero) where

  -- pointed maps out of K(A,k) are pointed maps out of the raw space
  raw≅ : (n : ℕ) → Iso (EM∙ A (suc n) →∙ EM∙ B (suc n)) (EM-raw∙ A (suc n) →∙ EM∙ B (suc n))
  raw≅ zero = idIso
  Iso.fun (raw≅ (suc n)) (f , p) = (λ x → f ∣ x ∣ₕ) , p
  Iso.inv (raw≅ (suc n)) (g , p) = Trunc.rec (hLevelEM B (suc (suc n))) g , p
  Iso.rightInv (raw≅ (suc n)) (g , p) = refl
  Iso.leftInv (raw≅ (suc n)) (f , p) =
    ΣPathP (funExt (Trunc.elim (λ _ → isOfHLevelPath (4 + n) (hLevelEM B (suc (suc n))) _ _)
      (λ _ → refl)) , refl)

  -- ΩK(B,k+1) ≃∙ K(B,k)
  ΩK≃∙K : (n : ℕ) → Ω (EM∙ B (suc (suc n))) ≃∙ EM∙ B (suc n)
  ΩK≃∙K n = invEquiv (isoToEquiv (Iso-EM-ΩEM+1 {G = B} (suc n)))
    , cong (ΩEM+1→EM {G = B} (suc n)) (sym (EM→ΩEM+1-0ₖ {G = B} (suc n)))
      ∙ Iso.leftInv (Iso-EM-ΩEM+1 {G = B} (suc n)) (0ₖ (suc n))

  -- down from degree k+1 to degree k
  downₙ≅ : (n : ℕ) → Iso (EM∙ A (suc (suc n)) →∙ EM∙ B (suc (suc n))) (EM∙ A (suc n) →∙ EM∙ B (suc n))
  downₙ≅ n = compIso (raw≅ (suc n))
    (compIso (equivToIso (ΣΩAdjunction (EM-raw∙ A (suc n)) (EM∙ B (suc (suc n)))))
      (compIso (pre∘∙equiv (ΩK≃∙K n)) (invIso (raw≅ n))))

  -- **(K(A,k) →∙ K(B,k)) ≅ Hom(A, B), k = n + 1**
  Kn→∙Kn≅Hom : (n : ℕ) → Iso (EM∙ A (suc n) →∙ EM∙ B (suc n)) (AbGroupHom A B)
  Kn→∙Kn≅Hom zero = compIso (EM₁→∙≅ (AbGroup→Group A) (EM∙ B 1) (hLevelEM B 1)) (LoopHom≅Hom A B)
  Kn→∙Kn≅Hom (suc n) = compIso (downₙ≅ n) (Kn→∙Kn≅Hom n)

  isSetKn→∙Kn : (n : ℕ) → isSet (EM∙ A (suc n) →∙ EM∙ B (suc n))
  isSetKn→∙Kn n = isOfHLevelRetractFromIso 2 (Kn→∙Kn≅Hom n)
    (isSetGroupHom {G = AbGroup→Group A} {H = AbGroup→Group B})

-- **the identity goes to the identity, in every degree**
module _ (A : AbGroup ℓ-zero) where
  private
    σ≡ : (n : ℕ) (y : EM-raw A (suc n))
      → (refl ∙ cong (∣_∣ₕ {n = 4 + n}) (merid y))
          ∙ sym (refl ∙ cong (∣_∣ₕ {n = 4 + n}) (merid (ptEM-raw {n = suc n} {G = A})))
        ≡ EM→ΩEM+1 {G = A} (suc n) (EM-raw→EM A (suc n) y)
    σ≡ zero y = cong₂ _∙_ (sym (lUnit _)) (cong sym (sym (lUnit _)))
      ∙ sym (cong-∙ (∣_∣ₕ {n = 4}) (merid y) (sym (merid embase)))
    σ≡ (suc n) y = cong₂ _∙_ (sym (lUnit _)) (cong sym (sym (lUnit _)))
      ∙ sym (cong-∙ (∣_∣ₕ {n = 5 + n}) (merid y) (sym (merid north)))

    down-id : (n : ℕ) → Iso.fun (downₙ≅ A A n) (idfun∙ (EM∙ A (suc (suc n)))) ≡ idfun∙ (EM∙ A (suc n))
    down-id zero = →∙Homogeneous≡ (isHomogeneousEM {G = A} 1)
      (funExt λ x → cong (ΩEM+1→EM {G = A} 1) (σ≡ zero x) ∙ Iso.leftInv (Iso-EM-ΩEM+1 {G = A} 1) x)
    down-id (suc n) = →∙Homogeneous≡ (isHomogeneousEM {G = A} (suc (suc n)))
      (funExt (Trunc.elim (λ _ → isOfHLevelPath (4 + n) (hLevelEM A (suc (suc n))) _ _)
        λ y → cong (ΩEM+1→EM {G = A} (suc (suc n))) (σ≡ (suc n) y)
            ∙ Iso.leftInv (Iso-EM-ΩEM+1 {G = A} (suc (suc n))) ∣ y ∣ₕ))

  idₙ↦id : (n : ℕ) → Iso.fun (Kn→∙Kn≅Hom A A n) (idfun∙ (EM∙ A (suc n))) ≡ idGroupHom
  idₙ↦id zero = GroupHom≡ (funExt λ g →
    cong (ΩEM+1→EM {G = A} 0) (sym (rUnit (emloop g))) ∙ Iso.rightInv (ΩEM₁Iso (AbGroup→Group A)) g)
  idₙ↦id (suc n) = cong (Iso.fun (Kn→∙Kn≅Hom A A n)) (down-id n) ∙ idₙ↦id n

------------------------------------------------------------------------
-- **Hᵏ(X; A) ≅ Hom(E, A) for every X with a delooping τ_{≤k}X ≃∙ K(E,k), k = j + 2**

-- (named, so that concrete instances are made by module application, which substitutes the
-- types without a conversion check; checking `fundamentalτ↦id` at a concrete X, j = 2, E = ℤ
-- against a written type did not finish)
module Delooped (X : Pointed ℓ-zero) (j : ℕ) (E : AbGroup ℓ-zero)
         (τ : EM∙ E (suc (suc j)) ≃∙ hLevelTrunc∙ (4 + j) X) where

  -- pointed maps into the k-type K(A,k) factor through τ_{≤k}
  truncₙ≅ : (A : AbGroup ℓ-zero)
    → Iso (hLevelTrunc∙ (4 + j) X →∙ EM∙ A (suc (suc j))) (X →∙ EM∙ A (suc (suc j)))
  Iso.fun (truncₙ≅ A) (f , p) = (λ x → f ∣ x ∣ₕ) , p
  Iso.inv (truncₙ≅ A) (g , p) = Trunc.rec (hLevelEM A (suc (suc j))) g , p
  Iso.rightInv (truncₙ≅ A) (g , p) = refl
  Iso.leftInv (truncₙ≅ A) (f , p) =
    ΣPathP (funExt (Trunc.elim (λ _ → isOfHLevelPath (4 + j) (hLevelEM A (suc (suc j))) _ _)
      (λ _ → refl)) , refl)

  -- reduced form: pointed maps X →∙ K(A,k) are homomorphisms E → A
  pointedτ≅ : (A : AbGroup ℓ-zero) → Iso (X →∙ EM∙ A (suc (suc j))) (AbGroupHom E A)
  pointedτ≅ A = compIso (invIso (truncₙ≅ A))
    (compIso (invIso (post∘∙equiv τ)) (Kn→∙Kn≅Hom E A (suc j)))

  isSetPointedτ : (A : AbGroup ℓ-zero) → isSet (X →∙ EM∙ A (suc (suc j)))
  isSetPointedτ A = isOfHLevelRetractFromIso 2 (pointedτ≅ A)
    (isSetGroupHom {G = AbGroup→Group E} {H = AbGroup→Group A})

  -- **Hᵏ(X; A) ≅ Hom(E, A)**
  Hⁿτ≅Hom : (A : AbGroup ℓ-zero) → Iso (coHom (suc (suc j)) A (typ X)) (AbGroupHom E A)
  Hⁿτ≅Hom A = compIso (equivToIso (fst (coHom≅coHomRed (suc j) A X)))
    (compIso (setTruncIdempotentIso (isSetPointedτ A)) (pointedτ≅ A))

  -- **the fundamental class X → τ_{≤k}X ≃ K(E, k) goes to id_E**
  fundamentalτ : X →∙ EM∙ E (suc (suc j))
  fundamentalτ = Iso.fun (truncₙ≅ E) (≃∙map (invEquiv∙ τ))

  private
    inv∘τ : (≃∙map (invEquiv∙ τ) ∘∙ ≃∙map τ) ≡ idfun∙ (EM∙ E (suc (suc j)))
    inv∘τ = →∙Homogeneous≡ (isHomogeneousEM {G = E} (suc (suc j))) (funExt (retEq (fst τ)))

  fundamentalτ↦id : Iso.fun (pointedτ≅ E) fundamentalτ ≡ idGroupHom
  fundamentalτ↦id = cong (Iso.fun (Kn→∙Kn≅Hom E E (suc j))) back ∙ idₙ↦id E (suc j)
    where
    back : Iso.fun (invIso (post∘∙equiv τ)) (Iso.inv (truncₙ≅ E) fundamentalτ)
         ≡ idfun∙ (EM∙ E (suc (suc j)))
    back = cong (_∘∙ ≃∙map τ) (Iso.leftInv (truncₙ≅ E) (≃∙map (invEquiv∙ τ))) ∙ inv∘τ

  -- the same in unreduced Hᵏ
  fundamental-classτ : coHom (suc (suc j)) E (typ X)
  fundamental-classτ = invEq (fst (coHom≅coHomRed (suc j) E X)) ∣ fundamentalτ ∣₂

  fundamental-classτ↦id : Iso.fun (Hⁿτ≅Hom E) fundamental-classτ ≡ idGroupHom
  fundamental-classτ↦id =
    cong (λ c → Iso.fun (pointedτ≅ E) (Iso.fun (setTruncIdempotentIso (isSetPointedτ E)) c))
      (secEq (fst (coHom≅coHomRed (suc j) E X)) ∣ fundamentalτ ∣₂)
    ∙ fundamentalτ↦id

open Delooped public

------------------------------------------------------------------------
-- **Hᵏ(X; A) ≅ Hom(πₖX, A) for every (k−1)-connected X**: τ the Postnikov stage

module _ (X : Pointed ℓ-zero) (j : ℕ) (conn : isConnected (3 + j) (typ X)) where
  pointedₙ≅ : (A : AbGroup ℓ-zero) → Iso (X →∙ EM∙ A (suc (suc j))) (AbGroupHom (πAb X j) A)
  pointedₙ≅ = pointedτ≅ X j (πAb X j) (postnikov X j conn)

  Hⁿ≅Hom : (A : AbGroup ℓ-zero) → Iso (coHom (suc (suc j)) A (typ X)) (AbGroupHom (πAb X j) A)
  Hⁿ≅Hom = Hⁿτ≅Hom X j (πAb X j) (postnikov X j conn)

  fundamentalₙ : X →∙ EM∙ (πAb X j) (suc (suc j))
  fundamentalₙ = fundamentalτ X j (πAb X j) (postnikov X j conn)

  fundamentalₙ↦id : Iso.fun (pointedₙ≅ (πAb X j)) fundamentalₙ ≡ idGroupHom
  fundamentalₙ↦id = fundamentalτ↦id X j (πAb X j) (postnikov X j conn)

  fundamental-classₙ↦id : Iso.fun (Hⁿ≅Hom (πAb X j)) (fundamental-classτ X j (πAb X j) (postnikov X j conn))
                        ≡ idGroupHom
  fundamental-classₙ↦id = fundamental-classτ↦id X j (πAb X j) (postnikov X j conn)
