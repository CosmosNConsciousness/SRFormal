{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Change of coefficients on H¹ (Stage 16; card 119). For abelian groups A, B and any X: sums and
  multiples of homomorphisms, and the change of coefficients K(ϕ,1) : K(A,1) → K(B,1) on classes.
  K(ϕ ⊕ ψ, 1) is the pointwise sum (`K-⊕`, from the library's `cong₂+₁`), so the k-fold sum of a
  class is the change of coefficients along k·ϕ (`CM-times`).
-}
module SRFormal.Cohesion.CoeffChange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash ; emloop-comp ; emloop-1g)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_ ; cong₂+₁)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom ; coHomGr)

------------------------------------------------------------------------
-- The k-fold sum in an abelian group

-- opaque, so that conversion never unfolds a group structure through it
opaque
  times : (G : AbGroup ℓ-zero) → ℕ → fst G → fst G
  times G k x = pos k ℤ[ AbGroup→Group G ]· x

module _ (G : AbGroup ℓ-zero) where
  opaque
    unfolding times
    times-zero : (x : fst G) → times G zero x ≡ AbGroupStr.0g (snd G)
    times-zero x = refl

    times-suc : (k : ℕ) (x : fst G) → times G (suc k) x ≡ AbGroupStr._+_ (snd G) x (times G k x)
    times-suc k x = refl

    times-ℤ : (k : ℕ) (x : fst G) → times G k x ≡ pos k ℤ[ AbGroup→Group G ]· x
    times-ℤ k x = refl

------------------------------------------------------------------------
-- Sums of homomorphisms and the change of coefficients on K(−,1)

module _ {A B : AbGroup ℓ-zero} where
  private
    module B = AbGroupStr (snd B)

    swap : (a b c d : fst B) → (a B.+ b) B.+ (c B.+ d) ≡ (a B.+ c) B.+ (b B.+ d)
    swap a b c d = sym (B.+Assoc a b (c B.+ d)) ∙ cong (a B.+_) (B.+Assoc b c d
      ∙ cong (B._+ d) (B.+Comm b c) ∙ sym (B.+Assoc c b d)) ∙ B.+Assoc a c (b B.+ d)

  _⊕_ : AbGroupHom A B → AbGroupHom A B → AbGroupHom A B
  ϕ ⊕ ψ = (λ a → fst ϕ a B.+ fst ψ a) , makeIsGroupHom λ x y →
    cong₂ B._+_ (IsGroupHom.pres· (snd ϕ) x y) (IsGroupHom.pres· (snd ψ) x y) ∙ swap _ _ _ _

  zeroHom : AbGroupHom A B
  zeroHom = (λ _ → B.0g) , makeIsGroupHom λ _ _ → sym (B.+IdR B.0g)

  timesHom : ℕ → AbGroupHom A B → AbGroupHom A B
  timesHom zero ϕ = zeroHom
  timesHom (suc k) ϕ = ϕ ⊕ timesHom k ϕ

  timesHom-fst : (k : ℕ) (ϕ : AbGroupHom A B) (a : fst A) → fst (timesHom k ϕ) a ≡ times B k (fst ϕ a)
  timesHom-fst zero ϕ a = sym (times-zero B (fst ϕ a))
  timesHom-fst (suc k) ϕ a = cong (fst ϕ a B.+_) (timesHom-fst k ϕ a) ∙ sym (times-suc B k (fst ϕ a))

  _+₁_ : EM B 1 → EM B 1 → EM B 1
  _+₁_ = _+ₖ_ {G = B} {n = 1}

  -- the change of coefficients K(ϕ, 1)
  K : AbGroupHom A B → EM A 1 → EM B 1
  K ϕ = inducedFun-EM {G' = A} {H' = B} ϕ 1

  K-⊕ : (ϕ ψ : AbGroupHom A B) (z : EM A 1) → K (ϕ ⊕ ψ) z ≡ K ϕ z +₁ K ψ z
  K-⊕ ϕ ψ = EM₁.elimSet (AbGroup→Group A) {B = λ z → K (ϕ ⊕ ψ) z ≡ K ϕ z +₁ K ψ z}
    (λ _ → emsquash _ _) refl (λ g i j → sq g j i)
    where
    sq : (g : fst A) → cong (K (ϕ ⊕ ψ)) (emloop g) ≡ cong (λ z → K ϕ z +₁ K ψ z) (emloop g)
    sq g = emloop-comp _ (fst ϕ g) (fst ψ g) ∙ sym (cong₂+₁ {G = B} (emloop (fst ϕ g)) (emloop (fst ψ g)))

  K-0 : (z : EM A 1) → K zeroHom z ≡ embase
  K-0 = EM₁.elimSet (AbGroup→Group A) {B = λ z → K zeroHom z ≡ embase}
    (λ _ → emsquash _ _) refl (λ g i j → emloop-1g (AbGroup→Group B) j i)

  K≡ : (ϕ ψ : AbGroupHom A B) → ((a : fst A) → fst ϕ a ≡ fst ψ a) → (z : EM A 1) → K ϕ z ≡ K ψ z
  K≡ ϕ ψ h z i = K (Σ≡Prop (λ _ → isPropIsGroupHom _ _) {u = ϕ} {v = ψ} (funExt h) i) z


  -- on classes
  CM : (X : Type) → AbGroupHom A B → coHom 1 A X → coHom 1 B X
  CM X ϕ = ST.map (λ a x → K ϕ (a x))

  CM≡ : (X : Type) (ϕ ψ : AbGroupHom A B) → ((a : fst A) → fst ϕ a ≡ fst ψ a)
    → (x : coHom 1 A X) → CM X ϕ x ≡ CM X ψ x
  CM≡ X ϕ ψ h = ST.elim {B = λ x → CM X ϕ x ≡ CM X ψ x} (λ _ → isProp→isSet (squash₂ _ _)) λ a → cong ∣_∣₂ (funExt λ y → K≡ ϕ ψ h (a y))

  CM-times : (X : Type) (k : ℕ) (ϕ : AbGroupHom A B) (x : coHom 1 A X)
    → CM X (timesHom k ϕ) x ≡ times (coHomGr 1 B X) k (CM X ϕ x)
  CM-times X zero ϕ x = ST.elim {B = λ x → CM X zeroHom x ≡ AbGroupStr.0g (snd (coHomGr 1 B X))}
    (λ _ → isProp→isSet (squash₂ _ _)) (λ a → cong ∣_∣₂ (funExt λ x → K-0 (a x))) x
    ∙ sym (times-zero (coHomGr 1 B X) (CM X ϕ x))
  CM-times X (suc k) ϕ x = lem x ∙ cong (GroupStr._·_ (snd (AbGroup→Group (coHomGr 1 B X))) (CM X ϕ x)) (CM-times X k ϕ x)
    ∙ sym (times-suc (coHomGr 1 B X) k (CM X ϕ x))
    where
    lem : (x : coHom 1 A X) → CM X (ϕ ⊕ timesHom k ϕ) x
      ≡ GroupStr._·_ (snd (AbGroup→Group (coHomGr 1 B X))) (CM X ϕ x) (CM X (timesHom k ϕ) x)
    lem = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ a → cong ∣_∣₂ (funExt λ x → K-⊕ ϕ (timesHom k ϕ) (a x))

-- the identity homomorphism
module _ {A : AbGroup ℓ-zero} where
  idH : AbGroupHom A A
  idH = (λ a → a) , makeIsGroupHom λ _ _ → refl

  K-id : (z : EM A 1) → K {A} {A} idH z ≡ z
  K-id = EM₁.elimSet (AbGroup→Group A) {B = λ z → K {A} {A} idH z ≡ z} (λ _ → emsquash _ _) refl (λ g i → refl)

  CM-id : (X : Type) (x : coHom 1 A X) → CM {A} {A} X idH x ≡ x
  CM-id X = ST.elim {B = λ x → CM {A} {A} X idH x ≡ x} (λ _ → isProp→isSet (squash₂ _ _))
    λ a → cong ∣_∣₂ (funExt λ y → K-id (a y))

