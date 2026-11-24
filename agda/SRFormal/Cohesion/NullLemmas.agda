{-# OPTIONS --cubical --safe --guardedness #-}
{-
  General facts about nullification at a family S (Stage 13; card 107). Plain HoTT, no ♭.

  • A type is S-connected when its nullification is contractible. Maps from an S-connected
    type into an S-null type are constant.
  • A map with S-connected fibres induces equivalences on maps into every S-null type
    (`precomp-equiv`). Its nullification is then an equivalence (`null-equiv`).
  • Descent: for a family G of S-null types over Null X, Null (Σ X (G ∘ ∣_∣)) ≃ Σ (Null X) G.
  • Yoneda in the null subuniverse: a map between S-null types inducing equivalences on maps
    into every S-null type is an equivalence.

  These are standard for modalities (Rijke–Shulman–Spitters, "Modalities in HoTT", LMCS 2020).
  The library's Nullification module does not have them, so they are proved here.
-}
module SRFormal.Cohesion.NullLemmas where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.PathSplit using (toIsEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.HITs.Nullification

module _ {ℓα ℓs : Level} {A : Type ℓα} (S : A → Type ℓs) where

  -- S-connected: the nullification is contractible
  isNullConn : {ℓ : Level} → Type ℓ → Type (ℓ-max (ℓ-max ℓα ℓs) ℓ)
  isNullConn X = isContr (Null S X)

  -- every map from a generator into a null type is constant
  const-isEquiv : {ℓ : Level} {B : Type ℓ} → isNull S B → (α : A) → isEquiv (λ (b : B) (_ : S α) → b)
  const-isEquiv nB α = toIsEquiv _ (nB α)

  -- rec of a constant map is constant
  rec-const : {ℓ ℓ' : Level} {X : Type ℓ} {B : Type ℓ'} (nB : isNull S B) (b : B)
    (y : Null S X) → rec nB (λ _ → b) y ≡ b
  rec-const nB b = elim (λ _ → isNull≡ nB) (λ _ → refl)

  -- maps from an S-connected type into an S-null type are constant
  module _ {ℓ ℓ' : Level} {X : Type ℓ} {B : Type ℓ'} (cX : isNullConn X) (nB : isNull S B) where

    conn-const : isEquiv (λ (b : B) (_ : X) → b)
    conn-const = isoToIsEquiv (iso (λ b _ → b) inv rinv linv)
      where
      inv : (X → B) → B
      inv f = rec nB f (fst cX)
      rinv : (f : X → B) → (λ _ → inv f) ≡ f
      rinv f = funExt λ x → cong (rec nB f) (snd cX ∣ x ∣)
      linv : (b : B) → inv (λ _ → b) ≡ b
      linv b = rec-const nB b (fst cX)

  ----------------------------------------------------------------------
  -- Maps with S-connected fibres

  module _ {ℓ : Level} {X Y : Type ℓ} (f : X → Y) (cf : (y : Y) → isNullConn (fiber f y)) where

    precomp-equiv : {ℓ' : Level} (B : Type ℓ') → isNull S B → isEquiv (λ (h : Y → B) → h ∘ f)
    precomp-equiv B nB = subst isEquiv (funExt λ h → refl) (snd chain)
      where
      -- (Y → B) ≃ ((y : Y) → fiber f y → B) ≃ (Σ Y (fiber f) → B) ≃ (X → B)
      step1 : (Y → B) ≃ ((y : Y) → fiber f y → B)
      step1 = equivΠCod (λ y → (λ b _ → b) , conn-const (cf y) nB)
      step2 : ((y : Y) → fiber f y → B) ≃ (Σ Y (fiber f) → B)
      step2 = isoToEquiv (iso (λ g p → g (fst p) (snd p)) (λ g y z → g (y , z)) (λ _ → refl) (λ _ → refl))
      step3 : (Σ Y (fiber f) → B) ≃ (X → B)
      step3 = isoToEquiv (iso (λ g x → g (f x , x , refl)) (λ g p → g (fst (snd p)))
                (λ _ → refl)
                (λ g → funExt λ { (y , x , p) → cong g (ΣPathP (p , ΣPathP (refl , λ i j → p (i ∧ j)))) }))
      chain : (Y → B) ≃ (X → B)
      chain = compEquiv step1 (compEquiv step2 step3)

  ----------------------------------------------------------------------
  -- Yoneda in the null subuniverse

  module _ {ℓ : Level} {X Y : Type ℓ} (f : X → Y) (nX : isNull S X) (nY : isNull S Y)
           (pre : (B : Type ℓ) → isNull S B → isEquiv (λ (h : Y → B) → h ∘ f)) where

    private
      eX : (Y → X) ≃ (X → X)
      eX = _ , pre X nX
      eY : (Y → Y) ≃ (X → Y)
      eY = _ , pre Y nY
      g : Y → X
      g = invEq eX (idfun X)
      gf : g ∘ f ≡ idfun X
      gf = secEq eX (idfun X)
      fg : f ∘ g ≡ idfun Y
      fg = invEq (congEquiv eY) (cong (f ∘_) gf)

    null-yoneda : isEquiv f
    null-yoneda = isoToIsEquiv (iso f g (funExt⁻ fg) (funExt⁻ gf))

  -- the nullification of a map with S-connected fibres is an equivalence
  module _ {ℓ : Level} {X Y : Type ℓ} (f : X → Y) (cf : (y : Y) → isNullConn (fiber f y)) where

    Null-map : Null S X → Null S Y
    Null-map = rec (isNull-Null S) (∣_∣ ∘ f)

    null-equiv : isEquiv Null-map
    null-equiv = null-yoneda Null-map (isNull-Null S) (isNull-Null S) pre
      where
      pre : (B : Type _) → isNull S B → isEquiv (λ (h : Null S Y → B) → h ∘ Null-map)
      pre B nB =
        isEquiv[equivFunA≃B∘f]→isEquiv[f'] _ (NullRecEquiv nB)
          (subst isEquiv (funExt λ h → refl)
            (compEquiv (NullRecEquiv nB) (_ , precomp-equiv f cf B nB) .snd))
        where
        isEquiv[equivFunA≃B∘f]→isEquiv[f'] : {C D E : Type _} (k : C → D) (e : D ≃ E)
          → isEquiv (equivFun e ∘ k) → isEquiv k
        isEquiv[equivFunA≃B∘f]→isEquiv[f'] k e h =
          subst isEquiv (funExt λ c → retEq e (k c)) (snd (compEquiv (_ , h) (invEquiv e)))

  ----------------------------------------------------------------------
  -- Descent: Null (Σ X (G ∘ ∣_∣)) ≃ Σ (Null X) G for a family G of null types

  module _ {ℓ ℓ' : Level} {X : Type ℓ} (G : Null S X → Type ℓ') (nG : (y : Null S X) → isNull S (G y)) where

    private
      T : Type _
      T = Σ (Null S X) G
      nT : isNull S T
      nT = isNullΣ (isNull-Null S) nG

    to : Null S (Σ X (G ∘ ∣_∣)) → T
    to = rec nT (λ p → ∣ fst p ∣ , snd p)

    from : T → Null S (Σ X (G ∘ ∣_∣))
    from (y , g) = elim {Y = λ y → G y → Null S (Σ X (G ∘ ∣_∣))}
                        (λ _ → isNullΠ (λ _ → isNull-Null S)) (λ x g → ∣ x , g ∣) y g

    to-from : (t : T) → to (from t) ≡ t
    to-from (y , g) = elim {Y = λ y → (g : G y) → to (from (y , g)) ≡ (y , g)}
                           (λ y → isNullΠ (λ _ → isNull≡ nT)) (λ x g → refl) y g

    from-to : (z : Null S (Σ X (G ∘ ∣_∣))) → from (to z) ≡ z
    from-to = elim (λ _ → isNull≡ (isNull-Null S)) (λ p → refl)

    descent : Null S (Σ X (G ∘ ∣_∣)) ≃ T
    descent = isoToEquiv (iso to from to-from from-to)
