{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Pointed self-maps of K(ℤ,2) are classified by ℤ (Stage 16 review; card 124).

  P1 §2.4.4: "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is
  the universal obstruction to lifting a G-bundle along ρ".

  At G = U(1), ΠBG = K(ℤ,2) and the classification needed is
      (K(ℤ,2) →∙ K(ℤ,2)) ≃ Hom(ℤ, ℤ) ≃ ℤ,  with the identity going to 1.
  The chain:
    1. K(ℤ,2) = τ_{≤2} ΣK(ℤ,1) and the target is 2-truncated: precompose with |_|.
    2. Σ ⊣ Ω (ΣΩAdjunction): pointed maps ΣK(ℤ,1) → K(ℤ,2) are pointed maps K(ℤ,1) → ΩK(ℤ,2).
    3. ΩK(ℤ,2) ≃∙ K(ℤ,1).
    4. Pointed maps K(G,1) → B into a 1-type are homomorphisms G → ΩB (`EM₁→∙≅`, general G, B).
    5. ΩK(ℤ,1) ≅ ℤ as groups, so these are Hom(ℤ, ℤ); and Hom(ℤ, ℤ) ≅ ℤ by evaluation at 1.
  The pointed mapping type is already a set (agda/cubical's isOfHLevel↑∙), so π₀ changes nothing.
-}
module SRFormal.EMMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙ ; rUnit ; lUnit)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Int using (ℤ ; pos ; ·IdR) renaming (_·_ to _·ℤ_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup ; ℤHom)
open import Cubical.Algebra.Group.ZAction using (characGroupHomℤ)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.EilenbergMacLane1 as EM1 using (EM₁ ; embase ; emloop)
open import Cubical.HITs.Susp using (Susp ; north ; merid ; Susp∙)
open import Cubical.HITs.Susp.LoopAdjunction using (ΣΩAdjunction)
open import Cubical.HITs.Truncation as Trunc using (∣_∣ₕ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1 ; ΩEM+1→EM ; EM→ΩEM+1 ; ΩEM+1→EM-hom ; EM→ΩEM+1-hom ; isOfHLevel↑∙
       ; isHomogeneousEM ; ΩEM₁Iso)

------------------------------------------------------------------------
-- 4. Pointed maps out of K(G,1) into a 1-type are homomorphisms into its loops

module _ (G : Group ℓ-zero) (B : Pointed ℓ-zero) (gpd : isGroupoid (typ B)) where
  private
    b = pt B
    open GroupStr (snd G)

  -- homomorphisms G → ΩB, written out
  LoopHom : Type
  LoopHom = Σ[ φ ∈ (fst G → b ≡ b) ] ((g h : fst G) → φ (g · h) ≡ φ g ∙ φ h)

  private
    conj-∙ : {x y : typ B} (p : x ≡ y) (a c : x ≡ x)
      → sym p ∙∙ (a ∙ c) ∙∙ p ≡ (sym p ∙∙ a ∙∙ p) ∙ (sym p ∙∙ c ∙∙ p)
    conj-∙ {x} p a c = J (λ y p → sym p ∙∙ (a ∙ c) ∙∙ p ≡ (sym p ∙∙ a ∙∙ p) ∙ (sym p ∙∙ c ∙∙ p))
      (sym (rUnit (a ∙ c)) ∙ cong₂ _∙_ (rUnit a) (rUnit c)) p

  EM₁→∙≅ : Iso ((EM₁ G , embase) →∙ B) LoopHom
  Iso.fun EM₁→∙≅ (f , p) = (λ g → sym p ∙∙ cong f (emloop g) ∙∙ p) , λ g h →
      cong (λ q → sym p ∙∙ q ∙∙ p) (cong (cong f) (EM1.emloop-comp G g h) ∙ cong-∙ f (emloop g) (emloop h))
    ∙ conj-∙ p (cong f (emloop g)) (cong f (emloop h))
  Iso.inv EM₁→∙≅ (φ , hom) = EM1.rec' G gpd b φ hom , refl
  Iso.rightInv EM₁→∙≅ (φ , hom) =
    Σ≡Prop (λ _ → isPropΠ2 λ _ _ → gpd _ _ _ _) (funExt λ g → sym (rUnit (φ g)))
  Iso.leftInv EM₁→∙≅ (f , p) = ΣPathP (funExt H , λ i j → p (~ i ∨ j))
    where
    H : (x : EM₁ G) → EM1.rec' G gpd b (fst (Iso.fun EM₁→∙≅ (f , p))) (snd (Iso.fun EM₁→∙≅ (f , p))) x ≡ f x
    H = EM1.elimSet G (λ _ → gpd _ _) (sym p)
      λ g i j → doubleCompPath-filler (sym p) (cong f (emloop g)) p (~ j) i

------------------------------------------------------------------------
-- 5. At G = ℤ, B = K(ℤ,1): Hom(ℤ, ℤ) ≅ ℤ

private
  ℤ₁ : Group ℓ-zero
  ℤ₁ = AbGroup→Group ℤAbGroup

  K₁ K₂ : Pointed ℓ-zero
  K₁ = EM∙ ℤAbGroup 1
  K₂ = EM∙ ℤAbGroup 2

  enc : typ (Ω K₁) → ℤ
  enc = ΩEM+1→EM {G = ℤAbGroup} 0

  dec : ℤ → typ (Ω K₁)
  dec = EM→ΩEM+1 {G = ℤAbGroup} 0

LoopHom≅Hom : Iso (LoopHom ℤ₁ K₁ (hLevelEM ℤAbGroup 1)) (GroupHom ℤGroup ℤGroup)
Iso.fun LoopHom≅Hom (φ , hom) = (λ g → enc (φ g)) , makeIsGroupHom λ g h →
  cong enc (hom g h) ∙ ΩEM+1→EM-hom {G = ℤAbGroup} 0 (φ g) (φ h)
Iso.inv LoopHom≅Hom (ψ , hψ) = (λ g → dec (ψ g)) , λ g h →
  cong dec (IsGroupHom.pres· hψ g h) ∙ EM→ΩEM+1-hom {G = ℤAbGroup} 0 (ψ g) (ψ h)
Iso.rightInv LoopHom≅Hom (ψ , hψ) = Σ≡Prop (λ _ → isPropIsGroupHom ℤGroup ℤGroup)
  (funExt λ g → Iso.leftInv (Iso-EM-ΩEM+1 {G = ℤAbGroup} 0) (ψ g))
Iso.leftInv LoopHom≅Hom (φ , hom) = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → hLevelEM ℤAbGroup 1 _ _ _ _)
  (funExt λ g → Iso.rightInv (Iso-EM-ΩEM+1 {G = ℤAbGroup} 0) (φ g))

Hom≅ℤ : Iso (GroupHom ℤGroup ℤGroup) ℤ
Iso.fun Hom≅ℤ e = fst e (pos 1)
Iso.inv Hom≅ℤ = ℤHom
Iso.rightInv Hom≅ℤ = ·IdR
Iso.leftInv Hom≅ℤ e = sym (characGroupHomℤ e)

------------------------------------------------------------------------
-- 1–3. Down from K(ℤ,2) to K(ℤ,1)

-- 1. the truncation's universal property, pointed
trunc→∙≅ : Iso (K₂ →∙ K₂) (Susp∙ (EM₁ ℤ₁) →∙ K₂)
Iso.fun trunc→∙≅ (f , p) = (λ x → f ∣ x ∣ₕ) , p
Iso.inv trunc→∙≅ (g , p) = Trunc.rec (hLevelEM ℤAbGroup 2) g , p
Iso.rightInv trunc→∙≅ (g , p) = refl
Iso.leftInv trunc→∙≅ (f , p) =
  ΣPathP (funExt (Trunc.elim (λ _ → isOfHLevelPath 4 (hLevelEM ℤAbGroup 2) _ _) (λ _ → refl)) , refl)

-- 3. ΩK(ℤ,2) ≃∙ K(ℤ,1)
ΩK₂≃∙K₁ : Ω K₂ ≃∙ K₁
ΩK₂≃∙K₁ = invEquiv (isoToEquiv (Iso-EM-ΩEM+1 {G = ℤAbGroup} 1)) , refl

down≅ : Iso (K₂ →∙ K₂) (K₁ →∙ K₁)
down≅ = compIso trunc→∙≅ (compIso (equivToIso (ΣΩAdjunction (EM₁ ℤ₁ , embase) K₂)) (pre∘∙equiv ΩK₂≃∙K₁))

------------------------------------------------------------------------
-- The classification

-- **(K(ℤ,2) →∙ K(ℤ,2)) ≅ ℤ**
K₂→∙K₂≅ℤ : Iso (K₂ →∙ K₂) ℤ
K₂→∙K₂≅ℤ = compIso down≅ (compIso (EM₁→∙≅ ℤ₁ K₁ (hLevelEM ℤAbGroup 1)) (compIso LoopHom≅Hom Hom≅ℤ))

-- the mapping type is a set, so its π₀ is itself
isSetK₂→∙K₂ : isSet (K₂ →∙ K₂)
isSetK₂→∙K₂ = isOfHLevel↑∙ {G = ℤAbGroup} {H = ℤAbGroup} 0 1

-- **the identity goes to 1**
private
  σ≡ : (x : EM₁ ℤ₁)
    → (refl ∙ cong ∣_∣ₕ (merid x)) ∙ sym (refl ∙ cong ∣_∣ₕ (merid embase))
      ≡ EM→ΩEM+1 {G = ℤAbGroup} 1 x
  σ≡ x = cong₂ _∙_ (sym (lUnit _)) (cong sym (sym (lUnit _)))
    ∙ sym (cong-∙ (∣_∣ₕ {n = 4}) (merid x) (sym (merid embase)))

  down-id : Iso.fun down≅ (idfun∙ K₂) ≡ idfun∙ K₁
  down-id = →∙Homogeneous≡ (isHomogeneousEM {G = ℤAbGroup} 1)
    (funExt λ x → cong (ΩEM+1→EM {G = ℤAbGroup} 1) (σ≡ x) ∙ Iso.leftInv (Iso-EM-ΩEM+1 {G = ℤAbGroup} 1) x)

id↦1 : Iso.fun K₂→∙K₂≅ℤ (idfun∙ K₂) ≡ pos 1
id↦1 = cong (λ f → Iso.fun Hom≅ℤ (Iso.fun LoopHom≅Hom (Iso.fun (EM₁→∙≅ ℤ₁ K₁ (hLevelEM ℤAbGroup 1)) f))) down-id
     ∙ cong enc (sym (rUnit (emloop (pos 1)))) ∙ Iso.rightInv (ΩEM₁Iso ℤ₁) (pos 1)

------------------------------------------------------------------------
-- Conjugating a self-map that is the identity by a pointed equivalence gives the identity

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)

-- conjugation by a pointed equivalence
conj : {A B : Pointed ℓ-zero} → A ≃∙ B → Iso (B →∙ B) (A →∙ A)
conj e = invIso (compIso (pre∘∙equiv e) (post∘∙equiv e))

conj-id : {A B : Pointed ℓ-zero} (e : A ≃∙ B) → isHomogeneous A → (g : B →∙ B) → fst g ≡ (λ x → x)
  → Iso.fun (conj e) g ≡ idfun∙ A
conj-id e hA g h = →∙Homogeneous≡ hA
  (funExt λ z → cong (invEq (fst e)) (funExt⁻ h (equivFun (fst e) z)) ∙ retEq (fst e) z)

------------------------------------------------------------------------
-- Pointed maps K(A,1) →∙ ΩW into a 1-type are H-maps: ρ(x +ₖ y) ≡ ρ x ∙ ρ y (Stage 17)

open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)

module _ (A : AbGroup ℓ-zero) {W : Type} {w : W} (gpd : isGroupoid (w ≡ w)) where
  private
    A₁ : Group ℓ-zero
    A₁ = AbGroup→Group A

    _+₁_ : EM₁ A₁ → EM₁ A₁ → EM₁ A₁
    x +₁ y = _+ₖ_ {G = A} {n = 1} x y

  -- for the representative EM₁.rec' (pointed by refl)
  H-map-rec : (φ : fst A → Path (w ≡ w) refl refl)
    (hom : (g h : fst A) → φ (AbGroupStr._+_ (snd A) g h) ≡ φ g ∙ φ h)
    (x y : EM₁ A₁) → EM1.rec' A₁ gpd refl φ hom (x +₁ y)
      ≡ EM1.rec' A₁ gpd refl φ hom x ∙ EM1.rec' A₁ gpd refl φ hom y
  H-map-rec φ hom x y = EM1.elimSet A₁ {B = Q} (λ x → isSetΠ λ y → gpd _ _)
    (λ y → lUnit (ρ y))
    (λ g i y → loop-case g y i) x y
    where
    Q : EM₁ A₁ → Type
    Q x = (y : EM₁ A₁) → EM1.rec' A₁ gpd refl φ hom (x +₁ y)
      ≡ EM1.rec' A₁ gpd refl φ hom x ∙ EM1.rec' A₁ gpd refl φ hom y
    ρ : EM₁ A₁ → w ≡ w
    ρ = EM1.rec' A₁ gpd refl φ hom
    loop-case : (g : fst A) (y : EM₁ A₁)
      → PathP (λ i → ρ (emloop g i +₁ y) ≡ ρ (emloop g i) ∙ ρ y) (lUnit (ρ y)) (lUnit (ρ y))
    loop-case g = EM1.elimProp A₁
      {B = λ y → PathP (λ i → ρ (emloop g i +₁ y) ≡ ρ (emloop g i) ∙ ρ y) (lUnit (ρ y)) (lUnit (ρ y))}
      (λ y → isOfHLevelPathP' 1 (gpd _ _) _ _)
      (λ i → rUnit (φ g i))

  -- **every pointed map K(A,1) →∙ ΩW into a 1-type is an H-map**
  H-map : (ρ : (EM₁ A₁ , embase) →∙ ((w ≡ w) , refl)) (x y : EM₁ A₁)
    → fst ρ (x +₁ y) ≡ fst ρ x ∙ fst ρ y
  H-map ρ = subst (λ f → (x y : EM₁ A₁) → f (x +₁ y) ≡ f x ∙ f y)
      (cong fst (Iso.leftInv (EM₁→∙≅ A₁ ((w ≡ w) , refl) gpd) ρ))
      (H-map-rec (fst (Iso.fun (EM₁→∙≅ A₁ ((w ≡ w) , refl) gpd) ρ))
                 (snd (Iso.fun (EM₁→∙≅ A₁ ((w ≡ w) , refl) gpd) ρ)))
