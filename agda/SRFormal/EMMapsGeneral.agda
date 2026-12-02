{-# OPTIONS --cubical --safe --guardedness #-}
{-
  E ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) beyond U(1) (Step 10a (a); card 177).

  P1 §2.4.4: "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is
  the universal obstruction to lifting a G-bundle along ρ; for cyclic π₁(G) this group is π₁(G)".

  Card 124 proved the chain at U(1), with (K(ℤ,2) →∙ K(ℤ,2)) ≅ Hom(ℤ, ℤ) ≅ ℤ (EMMaps). Here, for all
  abelian groups:
  • `K₂→∙K₂≅Hom`: (K(A,2) →∙ K(B,2)) ≅ Hom(A, B), and `id↦id`: the identity goes to the identity;
  • **`H²≅Hom`**: for every 1-connected pointed X and abelian A, H²(X; A) ≅ Hom(π₂X, A).
    For X = ΠBG (G with connected shape, so ΠBG is 1-connected and π₂ΠBG ≅ π₁ΠG, card 166) and
    A = π₁G this is P1's H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), for every such G.
  Route: H² = reduced H² (agda/cubical, degree ≥ 1); pointed maps into the 2-type K(A,2) factor
  through τ_{≤2}X ≃∙ K(π₂X, 2) (the halting form, card 99); then K₂→∙K₂≅Hom.
  Not here: E = π₀ hofib(Γη) ≅ H²(ΠBG; π₁G) beyond U(1) (card 124 proves it at U(1)).
-}
module SRFormal.EMMapsGeneral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙ ; rUnit ; lUnit)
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
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; setTruncIdempotentIso ; setTruncIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1 ; ΩEM+1→EM ; EM→ΩEM+1 ; ΩEM+1→EM-hom ; EM→ΩEM+1-hom ; isOfHLevel↑∙
       ; isHomogeneousEM ; ΩEM₁Iso)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom ; coHom≅coHomRed)

open import SRFormal.EMMaps using (LoopHom ; EM₁→∙≅)
open import SRFormal.EMCorollaries using (πAb ; postnikov)

-- (no local abbreviations: the identity lemma below must see literally the same terms)
module _ (A B : AbGroup ℓ-zero) where

  -- homomorphisms A → ΩK(B,1) are homomorphisms A → B
  LoopHom≅Hom : Iso (LoopHom (AbGroup→Group A) (EM∙ B 1) (hLevelEM B 1)) (AbGroupHom A B)
  Iso.fun LoopHom≅Hom (φ , hom) = (λ g → ΩEM+1→EM {G = B} 0 (φ g)) , makeIsGroupHom λ g h →
    cong (ΩEM+1→EM {G = B} 0) (hom g h) ∙ ΩEM+1→EM-hom {G = B} 0 (φ g) (φ h)
  Iso.inv LoopHom≅Hom (ψ , hψ) = (λ g → EM→ΩEM+1 {G = B} 0 (ψ g)) , λ g h →
    cong (EM→ΩEM+1 {G = B} 0) (IsGroupHom.pres· hψ g h) ∙ EM→ΩEM+1-hom {G = B} 0 (ψ g) (ψ h)
  Iso.rightInv LoopHom≅Hom (ψ , hψ) = Σ≡Prop (λ _ → isPropIsGroupHom _ _)
    (funExt λ g → Iso.leftInv (Iso-EM-ΩEM+1 {G = B} 0) (ψ g))
  Iso.leftInv LoopHom≅Hom (φ , hom) = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → hLevelEM B 1 _ _ _ _)
    (funExt λ g → Iso.rightInv (Iso-EM-ΩEM+1 {G = B} 0) (φ g))

  -- down from K(−,2) to K(−,1)
  trunc→∙≅ : Iso (EM∙ A 2 →∙ EM∙ B 2) (Susp∙ (EM₁ (AbGroup→Group A)) →∙ EM∙ B 2)
  Iso.fun trunc→∙≅ (f , p) = (λ x → f ∣ x ∣ₕ) , p
  Iso.inv trunc→∙≅ (g , p) = Trunc.rec (hLevelEM B 2) g , p
  Iso.rightInv trunc→∙≅ (g , p) = refl
  Iso.leftInv trunc→∙≅ (f , p) =
    ΣPathP (funExt (Trunc.elim (λ _ → isOfHLevelPath 4 (hLevelEM B 2) _ _) (λ _ → refl)) , refl)

  ΩK₂≃∙K₁ : Ω (EM∙ B 2) ≃∙ EM∙ B 1
  ΩK₂≃∙K₁ = invEquiv (isoToEquiv (Iso-EM-ΩEM+1 {G = B} 1)) , refl

  down≅ : Iso (EM∙ A 2 →∙ EM∙ B 2) (EM∙ A 1 →∙ EM∙ B 1)
  down≅ = compIso trunc→∙≅
    (compIso (equivToIso (ΣΩAdjunction (EM₁ (AbGroup→Group A) , embase) (EM∙ B 2))) (pre∘∙equiv ΩK₂≃∙K₁))

  -- **(K(A,2) →∙ K(B,2)) ≅ Hom(A, B)**
  -- opaque: later lemmas compare its values without unfolding it (only `id↦id` unfolds it)
  opaque
    K₂→∙K₂≅Hom : Iso (EM∙ A 2 →∙ EM∙ B 2) (AbGroupHom A B)
    K₂→∙K₂≅Hom = compIso down≅ (compIso (EM₁→∙≅ (AbGroup→Group A) (EM∙ B 1) (hLevelEM B 1)) LoopHom≅Hom)

  isSetK₂→∙K₂ : isSet (EM∙ A 2 →∙ EM∙ B 2)
  isSetK₂→∙K₂ = isOfHLevel↑∙ {G = A} {H = B} 0 1

-- **the identity goes to the identity**
module _ (A : AbGroup ℓ-zero) where
  private
    σ≡ : (x : EM₁ (AbGroup→Group A))
      → (refl ∙ cong ∣_∣ₕ (merid x)) ∙ sym (refl ∙ cong ∣_∣ₕ (merid embase))
        ≡ EM→ΩEM+1 {G = A} 1 x
    σ≡ x = cong₂ _∙_ (sym (lUnit _)) (cong sym (sym (lUnit _)))
      ∙ sym (cong-∙ (∣_∣ₕ {n = 4}) (merid x) (sym (merid embase)))

    down-id : Iso.fun (down≅ A A) (idfun∙ (EM∙ A 2)) ≡ idfun∙ (EM∙ A 1)
    down-id = →∙Homogeneous≡ (isHomogeneousEM {G = A} 1)
      (funExt λ x → cong (ΩEM+1→EM {G = A} 1) (σ≡ x) ∙ Iso.leftInv (Iso-EM-ΩEM+1 {G = A} 1) x)

  opaque
    unfolding K₂→∙K₂≅Hom
    id↦id-pt : (g : fst A) → fst (Iso.fun (K₂→∙K₂≅Hom A A) (idfun∙ (EM∙ A 2))) g ≡ g
    id↦id-pt g =
      cong (λ f → fst (Iso.fun (LoopHom≅Hom A A) (Iso.fun (EM₁→∙≅ (AbGroup→Group A) (EM∙ A 1) (hLevelEM A 1)) f)) g)
        down-id
      ∙ cong (ΩEM+1→EM {G = A} 0) (sym (rUnit (emloop g))) ∙ Iso.rightInv (ΩEM₁Iso (AbGroup→Group A)) g

  id↦id : Iso.fun (K₂→∙K₂≅Hom A A) (idfun∙ (EM∙ A 2)) ≡ idGroupHom
  id↦id = GroupHom≡ (funExt id↦id-pt)

------------------------------------------------------------------------
-- **H²(X; A) ≅ Hom(π₂X, A) for every 1-connected X**

module _ (X : Pointed ℓ-zero) (conn : isConnected 3 (typ X)) where
  -- τ_{≤2}X ≃∙ K(π₂X, 2)
  τ₂ : EM∙ (πAb X 0) 2 ≃∙ hLevelTrunc∙ 4 X
  τ₂ = postnikov X 0 conn

  -- pointed maps into the 2-type K(A,2) factor through τ_{≤2}
  trunc≅ : (A : AbGroup ℓ-zero) → Iso (hLevelTrunc∙ 4 X →∙ EM∙ A 2) (X →∙ EM∙ A 2)
  Iso.fun (trunc≅ A) (f , p) = (λ x → f ∣ x ∣ₕ) , p
  Iso.inv (trunc≅ A) (g , p) = Trunc.rec (hLevelEM A 2) g , p
  Iso.rightInv (trunc≅ A) (g , p) = refl
  Iso.leftInv (trunc≅ A) (f , p) =
    ΣPathP (funExt (Trunc.elim (λ _ → isOfHLevelPath 4 (hLevelEM A 2) _ _) (λ _ → refl)) , refl)

  -- reduced form: pointed maps X →∙ K(A,2) are homomorphisms π₂X → A
  pointed≅ : (A : AbGroup ℓ-zero) → Iso (X →∙ EM∙ A 2) (AbGroupHom (πAb X 0) A)
  pointed≅ A = compIso (invIso (trunc≅ A)) (compIso (invIso (post∘∙equiv τ₂)) (K₂→∙K₂≅Hom (πAb X 0) A))

  isSetPointed : (A : AbGroup ℓ-zero) → isSet (X →∙ EM∙ A 2)
  isSetPointed A = isOfHLevelRetractFromIso 2 (pointed≅ A)
    (isSetGroupHom {G = AbGroup→Group (πAb X 0)} {H = AbGroup→Group A})

  -- **H²(X; A) ≅ Hom(π₂X, A)**
  H²≅Hom : (A : AbGroup ℓ-zero) → Iso (coHom 2 A (typ X)) (AbGroupHom (πAb X 0) A)
  H²≅Hom A = compIso (equivToIso (fst (coHom≅coHomRed 1 A X)))
    (compIso (setTruncIdempotentIso (isSetPointed A)) (pointed≅ A))

  -- **the fundamental class X → τ_{≤2}X ≃ K(π₂X, 2) goes to the identity of π₂X**
  fundamental : X →∙ EM∙ (πAb X 0) 2
  fundamental = Iso.fun (trunc≅ (πAb X 0)) (≃∙map (invEquiv∙ τ₂))

  private
    inv∘τ : (≃∙map (invEquiv∙ τ₂) ∘∙ ≃∙map τ₂) ≡ idfun∙ (EM∙ (πAb X 0) 2)
    inv∘τ = →∙Homogeneous≡ (isHomogeneousEM {G = πAb X 0} 2) (funExt (retEq (fst τ₂)))

  fundamental↦id : Iso.fun (pointed≅ (πAb X 0)) fundamental ≡ idGroupHom
  fundamental↦id = cong (Iso.fun (K₂→∙K₂≅Hom (πAb X 0) (πAb X 0))) back ∙ id↦id (πAb X 0)
    where
    back : Iso.fun (invIso (post∘∙equiv τ₂)) (Iso.inv (trunc≅ (πAb X 0)) fundamental)
         ≡ idfun∙ (EM∙ (πAb X 0) 2)
    back = cong (_∘∙ ≃∙map τ₂) (Iso.leftInv (trunc≅ (πAb X 0)) (≃∙map (invEquiv∙ τ₂))) ∙ inv∘τ

  -- the same in unreduced H²: the class of the fundamental map goes to the identity
  fundamental-class : coHom 2 (πAb X 0) (typ X)
  fundamental-class = invEq (fst (coHom≅coHomRed 1 (πAb X 0) X)) ∣ fundamental ∣₂

  fundamental-class↦id : Iso.fun (H²≅Hom (πAb X 0)) fundamental-class ≡ idGroupHom
  fundamental-class↦id =
    cong (λ c → Iso.fun (pointed≅ (πAb X 0)) (Iso.fun (setTruncIdempotentIso (isSetPointed (πAb X 0))) c))
      (secEq (fst (coHom≅coHomRed 1 (πAb X 0) X)) ∣ fundamental ∣₂)
    ∙ fundamental↦id
