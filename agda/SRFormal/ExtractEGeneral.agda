{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The extracted invariant beyond U(1), with the 2 December E (Step 2 of 3 December; card 188).

  P1 §2.4.4 (text of 2 December): "In every case $E$ is the lowest homotopy group of the fiber of
  the comparison and $k$ is its degree. The invariant the tower carries forward … is $E$, the group
  of which the class is the identity; $\pi_0\hofib\cong\mathrm{Hom}(E,E)$ coincides with it when $E$
  is cyclic." and "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G}
  is the universal obstruction to lifting a G-bundle along ρ".

  Generic in the nullification ʃ = Null S (so it applies to the shape of the cohesive layer, with
  S the line). For a comparison q : BG̃ → BG with ʃBG̃ 2-connected and ʃBG 1-connected:

  • the new E. `fibʃq` is the fiber of ʃq over the base point.
    - `fibʃq-conn`: it is connected.
    - **`E≅π₂`**: its π₁ (the lowest homotopy group, so k = 1) is π₂(ʃBG), as groups, by the long
      exact sequence (π₁ʃBG̃ = π₂ʃBG̃ = 0).
  • π₀hofib. The cell is restriction along q (`restrict`, = `cell q` of `TowerCells`); the test object
    is K(A,2), assumed S-null (P1's "Disc K(E,k+1)": discrete by construction).
    - **`fib≃`**: the fiber of the cell over the constant map is the type of pointed maps
      ʃBG →∙ K(A,2) (maps BG̃ → K(A,2) are constant, ʃBG̃ being 2-connected; maps BG → K(A,2)
      factor through ʃ).
    - **`π₀hofib≅H²`**: π₀ of it is H²(ʃBG; A) (pointed and unpointed classes agree, ʃBG being
      connected).
    - **`π₀hofib≅Hom`**: π₀hofib ≅ Hom(π₂ʃBG, A).
    - `obstruction↦id`: for A = π₂ʃBG the class of the fundamental map goes to the identity.
-}
module SRFormal.ExtractEGeneral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIdempotent≃)
open import Cubical.HITs.Truncation as Tr using (hLevelTrunc)
open import Cubical.HITs.Truncation.Properties using (setTruncTrunc2Iso)
open import Cubical.HITs.Nullification
open import Cubical.HITs.Nullification.Properties using (NullRecEquiv)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π ; πGr)
open import Cubical.Homotopy.Group.LES using (module πLES)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup

open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.EMCorollaries using (πAb)
open import SRFormal.EMMapsGeneral using (H²≅Hom ; pointed≅ ; isSetPointed ; fundamental ; fundamental↦id)

------------------------------------------------------------------------
-- Homotopy groups of a 2-connected type vanish in degrees 1 and 2

module _ (Y : Pointed ℓ-zero) (c : isConnected 4 (typ Y)) where
  private
    c₁ : isConnected 3 (pt Y ≡ pt Y)
    c₁ = isConnectedPath 3 c _ _

    set-contr : {X : Type} → isConnected 2 X → isContr ∥ X ∥₂
    set-contr cX = isOfHLevelRetractFromIso 0 setTruncTrunc2Iso cX

  π₁-contr : isContr (π 1 Y)
  π₁-contr = set-contr (isConnectedSubtr 2 1 c₁)

  π₂-contr : isContr (π 2 Y)
  π₂-contr = set-contr (isConnectedPath 2 c₁ refl refl)

------------------------------------------------------------------------
-- The comparison and its shape

module _ {I : Type} (S : I → Type) (BG̃ BG : Type) (q : BG̃ → BG) (b̃₀ : BG̃)
  (conn̂ : isConnected 4 (Null S BG̃)) (conn : isConnected 3 (Null S BG)) where

  b₀ : BG
  b₀ = q b̃₀

  ʃBG̃∙ ʃBG∙ : Pointed ℓ-zero
  ʃBG̃∙ = Null S BG̃ , ∣ b̃₀ ∣
  ʃBG∙ = Null S BG , ∣ b₀ ∣

  -- Πq : ʃBG̃ → ʃBG
  ʃq : ʃBG̃∙ →∙ ʃBG∙
  ʃq = rec (isNull-Null S) (λ y → ∣ q y ∣) , refl

  open πLES ʃq using (fib ; A→B ; B→fib ; fib→A ; Ker-B→fib⊂Im-A→B ; Ker-fib→A⊂Im-B→fib)

  -- the homotopy fiber of Πq over the base point
  fibʃq : Pointed ℓ-zero
  fibʃq = fib

  -- **it is connected**
  fibʃq-conn : Conn (typ fibʃq)
  fibʃq-conn (y , r) (y' , r') = PT.rec2 squash₁ (λ a a' → ∣ a ∙ sym a' ∣₁) (to₀ y r) (to₀ y' r')
    where
    Ωconn : Conn (Path (Null S BG) ∣ b₀ ∣ ∣ b₀ ∣)
    Ωconn = isConnected→Conn 0 (isConnectedPath 2 conn _ _)

    base : (r : Path (Null S BG) ∣ b₀ ∣ ∣ b₀ ∣) → ∥ (∣ b̃₀ ∣ , r) ≡ pt fibʃq ∥₁
    base r = PT.map (λ s → ΣPathP (refl , s)) (Ωconn r refl)

    to₀ : (y : Null S BG̃) (r : fst ʃq y ≡ ∣ b₀ ∣) → ∥ (y , r) ≡ pt fibʃq ∥₁
    to₀ y r = PT.rec squash₁
      (λ p → J (λ y' _ → (r : fst ʃq y' ≡ ∣ b₀ ∣) → ∥ (y' , r) ≡ pt fibʃq ∥₁) base p r)
      (isConnected→Conn 2 conn̂ ∣ b̃₀ ∣ y)

  -- **E: the lowest homotopy group of the fiber is π₂(ʃBG)** (k = 1)
  E≅π₂ : GroupIso (πGr 1 ʃBG∙) (πGr 0 fibʃq)
  E≅π₂ = BijectionIso→GroupIso (bijIso (B→fib 0) inj surj)
    where
    inj : isInjective (B→fib 0)
    inj x k = PT.rec (squash₂ _ _)
      (λ { (g , p) → sym p ∙ cong (fst (A→B 1)) (isContr→isProp (π₂-contr ʃBG̃∙ conn̂) g (GroupStr.1g (snd (πGr 1 ʃBG̃∙))))
                     ∙ IsGroupHom.pres1 (snd (A→B 1)) })
      (Ker-B→fib⊂Im-A→B 0 x k)
    surj : isSurjective (B→fib 0)
    surj y = Ker-fib→A⊂Im-B→fib 0 y
      (isContr→isProp (π₁-contr ʃBG̃∙ conn̂) _ (GroupStr.1g (snd (πGr 0 ʃBG̃∙))))

  ----------------------------------------------------------------------
  -- π₀ hofib of the cell at the test object K(A,2)

  module _ (A : AbGroup ℓ-zero) (nK : isNull S (EM A 2)) where
    private
      K : Type
      K = EM A 2

      k₀ : K
      k₀ = pt (EM∙ A 2)

    -- the cell: restriction along q (definitionally `res q (λ _ → K)` of `TowerContexts`)
    restrict : (BG → K) → (BG̃ → K)
    restrict f = λ y → f (q y)

    private
      -- maps BG̃ → K are constant: K is a 2-type, ʃBG̃ is 2-connected, and K is S-null
      ce : K ≃ (BG̃ → K)
      ce = compEquiv (compEquiv e0 (_ , elim.isEquivPrecompose (λ (_ : Null S BG̃) → tt) 4
               (λ _ → K , hLevelEM A 2) (isConnected→isConnectedFun 4 conn̂)))
             (NullRecEquiv nK)
        where
        e0 : K ≃ (Unit → K)
        e0 = isoToEquiv (iso (λ k _ → k) (λ f → f tt) (λ _ → refl) (λ _ → refl))

      ev : (BG̃ → K) → K
      ev h = h b̃₀

      ev≡ : (h : BG̃ → K) → ev h ≡ invEq ce h
      ev≡ h = cong ev (sym (secEq ce h))

      evEquiv : (BG̃ → K) ≃ K
      evEquiv = ev , subst isEquiv (sym (funExt ev≡)) (snd (invEquiv ce))

      ΣNR : (ʃBG∙ →∙ EM∙ A 2) ≃ (Σ[ f ∈ (BG → K) ] f b₀ ≡ k₀)
      ΣNR = Σ-cong-equiv-fst {B = λ f → f b₀ ≡ k₀} (NullRecEquiv nK)

    -- **the fiber of the cell over the constant map is the type of pointed maps ʃBG →∙ K(A,2)**
    fib≃ : fiber restrict (λ _ → k₀) ≃ (ʃBG∙ →∙ EM∙ A 2)
    fib≃ = compEquiv (Σ-cong-equiv-snd λ f → congEquiv evEquiv) (invEquiv ΣNR)

    -- P1's π₀ hofib(Γη_{X_G})
    π₀hofib : Type
    π₀hofib = ∥ fiber restrict (λ _ → k₀) ∥₂

    isSetFib : isSet (fiber restrict (λ _ → k₀))
    isSetFib = isOfHLevelRespectEquiv 2 (invEquiv fib≃) (isSetPointed ʃBG∙ conn A)

    π₀hofib≃ : π₀hofib ≃ (ʃBG∙ →∙ EM∙ A 2)
    π₀hofib≃ = compEquiv (setTruncIdempotent≃ isSetFib) fib≃

    -- **π₀ hofib ≅ Hom(π₂ΠBG, A)**
    π₀hofib≅Hom : Iso π₀hofib (AbGroupHom (πAb ʃBG∙ 0) A)
    π₀hofib≅Hom = compIso (equivToIso π₀hofib≃) (pointed≅ ʃBG∙ conn A)

    -- **π₀ hofib ≅ H²(ΠBG; A)**
    π₀hofib≅H² : Iso π₀hofib (coHom 2 A (Null S BG))
    π₀hofib≅H² = compIso π₀hofib≅Hom (invIso (H²≅Hom ʃBG∙ conn A))

  -- with A = π₂ΠBG (≅ E, `E≅π₂`): the obstruction class, the fundamental map, goes to the identity
  module _ (nK : isNull S (EM (πAb ʃBG∙ 0) 2)) where
    obstruction : π₀hofib (πAb ʃBG∙ 0) nK
    obstruction = ∣ invEq (fib≃ (πAb ʃBG∙ 0) nK) (fundamental ʃBG∙ conn) ∣₂

    obstruction↦id : Iso.fun (π₀hofib≅Hom (πAb ʃBG∙ 0) nK) obstruction ≡ idGroupHom
    obstruction↦id = cong (Iso.fun (pointed≅ ʃBG∙ conn (πAb ʃBG∙ 0)))
        (secEq (fib≃ (πAb ʃBG∙ 0) nK) (fundamental ʃBG∙ conn))
      ∙ fundamental↦id ʃBG∙ conn
