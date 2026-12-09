{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Lem 3.1 for every k ≥ 1, with P1's E (round of 9 December; card 202).

  P1 §2.4.4 (text of 2 December): "In every case E is the lowest homotopy group of the fiber of the
  comparison and k is its degree. The invariant the tower carries forward … is E, the group of
  which the class is the identity; π₀hofib ≅ Hom(E,E) coincides with it when E is cyclic."
  P3 Lem 3.1: "τ_{≤k+1}ΠÊ_ω ≃ B^{k+1}(π₀(hofib(Γη_X))) … The first delooping exists for any
  group, and further ones require it abelian, so k ≥ 1 forces the group abelian."

  Card 188 (ExtractEGeneral) does k = 1. Here, for every k = j + 1 ≥ 1, generic in the
  nullification ʃ = Null S, for a comparison q : BG̃ → BG with ʃBG̃ (k+1)-connected and ʃBG
  k-connected:
  • P1's E: the fiber F of ʃq over the base point is connected (`fibʃq-conn`), its homotopy groups
    vanish in degrees 1, …, k−1 (`lower-vanish`), and in degree k it is π_{k+1}(ʃBG)
    (**`E≅π`**, by the long exact sequence). `E` is this group, abelian (`Eab`).
  • **Lem 3.1 with P1's E** (`delooping`): τ_{≤k+1}ʃBG ≃∙ K(E, k+1) = B^{k+1}E, for E the lowest
    homotopy group of the fiber; the iterated-delooping identification E ≅ π_{k+1}(ʃBG) is `E≅π`.
  • the cell at the test object K(A, k+1) (S-null by assumption): restriction along q.
    - `fib≃`: its fiber over the constant map is the type of pointed maps ʃBG →∙ K(A,k+1);
    - **`π₀hofib≅Hom`**: π₀hofib ≅ Hom(E, A) (through the delooping), and `π₀hofib≅H`:
      ≅ H^{k+1}(ʃBG; A);
    - **`obstruction↦id`**: at A = E the class of the fundamental map is id_E ∈ Hom(E, E).
  So P3's "B^{k+1}(π₀ hofib)" holds with π₀ hofib replaced by E; π₀ hofib ≅ Hom(E, E) is E only
  for cyclic E (card 188's finding, now in every degree).
-}
module SRFormal.ExtractEAll where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; +-comm ; +-suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIdempotent≃)
open import Cubical.HITs.Truncation as Tr using (hLevelTrunc ; hLevelTrunc∙)
open import Cubical.HITs.Truncation.Properties using (setTruncTrunc2Iso)
open import Cubical.HITs.Nullification
open import Cubical.HITs.Nullification.Properties using (NullRecEquiv)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω ; Ω^_)
open import Cubical.Homotopy.Group.Base using (π ; πGr ; π-comm)
open import Cubical.Homotopy.Group.LES using (module πLES)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup

open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.EMCorollaries using (halting)
open import SRFormal.EMMapsAll using (pointedτ≅ ; isSetPointedτ ; Hⁿτ≅Hom ; fundamentalτ ; fundamentalτ↦id)

------------------------------------------------------------------------
-- Homotopy groups below the connectivity vanish

ΩⁿConn : (Y : Pointed ℓ-zero) (n k : ℕ) → isConnected (n + k) (typ Y) → isConnected k (typ ((Ω^ n) Y))
ΩⁿConn Y zero k c = c
ΩⁿConn Y (suc n) k c =
  isConnectedPath k (ΩⁿConn Y n (suc k) (subst (λ m → isConnected m (typ Y)) (sym (+-suc n k)) c)) _ _

πcontr : (Y : Pointed ℓ-zero) (n : ℕ) → isConnected (2 + n) (typ Y) → isContr (π n Y)
πcontr Y n c = isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
  (ΩⁿConn Y n 2 (subst (λ m → isConnected m (typ Y)) (+-comm 2 n) c))

private
  ar : (k x : ℕ) → k + (3 + x) ≡ 3 + (k + x)
  ar k x = +-suc k (2 + x) ∙ cong suc (+-suc k (1 + x) ∙ cong suc (+-suc k x))

------------------------------------------------------------------------
-- The comparison and its shape, at degree k = j + 1

module _ {I : Type} (S : I → Type) (BG̃ BG : Type) (q : BG̃ → BG) (b̃₀ : BG̃) (j : ℕ)
  (conn̂ : isConnected (4 + j) (Null S BG̃)) (conn : isConnected (3 + j) (Null S BG)) where

  b₀ : BG
  b₀ = q b̃₀

  ʃBG̃∙ ʃBG∙ : Pointed ℓ-zero
  ʃBG̃∙ = Null S BG̃ , ∣ b̃₀ ∣
  ʃBG∙ = Null S BG , ∣ b₀ ∣

  ʃq : ʃBG̃∙ →∙ ʃBG∙
  ʃq = rec (isNull-Null S) (λ y → ∣ q y ∣) , refl

  open πLES ʃq using (fib ; A→B ; B→fib ; fib→A ; Ker-B→fib⊂Im-A→B ; Ker-fib→A⊂Im-B→fib)

  private
    conn̂₄ : isConnected 4 (Null S BG̃)
    conn̂₄ = isConnectedSubtr 4 j (subst (λ m → isConnected m (Null S BG̃)) (+-comm 4 j) conn̂)

    conn₃ : isConnected 3 (Null S BG)
    conn₃ = isConnectedSubtr 3 j (subst (λ m → isConnected m (Null S BG)) (+-comm 3 j) conn)

  fibʃq : Pointed ℓ-zero
  fibʃq = fib

  -- **the fiber is connected**
  fibʃq-conn : Conn (typ fibʃq)
  fibʃq-conn (y , r) (y' , r') = PT.rec2 squash₁ (λ a a' → ∣ a ∙ sym a' ∣₁) (to₀ y r) (to₀ y' r')
    where
    Ωconn : Conn (Path (Null S BG) ∣ b₀ ∣ ∣ b₀ ∣)
    Ωconn = isConnected→Conn 0 (isConnectedPath 2 conn₃ _ _)

    base : (r : Path (Null S BG) ∣ b₀ ∣ ∣ b₀ ∣) → ∥ (∣ b̃₀ ∣ , r) ≡ pt fibʃq ∥₁
    base r = PT.map (λ s → ΣPathP (refl , s)) (Ωconn r refl)

    to₀ : (y : Null S BG̃) (r : fst ʃq y ≡ ∣ b₀ ∣) → ∥ (y , r) ≡ pt fibʃq ∥₁
    to₀ y r = PT.rec squash₁
      (λ p → J (λ y' _ → (r : fst ʃq y' ≡ ∣ b₀ ∣) → ∥ (y' , r) ≡ pt fibʃq ∥₁) base p r)
      (isConnected→Conn 2 conn̂₄ ∣ b̃₀ ∣ y)

  -- **its homotopy groups vanish below degree k**: π_{i+1} F = 0 for i + 1 < k
  lower-vanish : (i : ℕ) → i < j → isContr (π (suc i) fibʃq)
  lower-vanish i (k , p) = GroupStr.1g (snd (πGr i fibʃq)) , λ y → sym (to1 y)
    where
    cA : isContr (π (suc i) ʃBG̃∙)
    cA = πcontr ʃBG̃∙ (suc i) (isConnectedSubtr (3 + i) (2 + k)
      (subst (λ m → isConnected m (Null S BG̃)) (sym (cong (2 +_) (ar k i) ∙ cong (4 +_) (sym (+-suc k i)) ∙ cong (4 +_) p))
        conn̂))
    cB : isContr (π (suc (suc i)) ʃBG∙)
    cB = πcontr ʃBG∙ (suc (suc i)) (isConnectedSubtr (4 + i) k
      (subst (λ m → isConnected m (Null S BG)) (sym (ar k (suc i) ∙ cong (3 +_) p)) conn))
    to1 : (y : π (suc i) fibʃq) → y ≡ GroupStr.1g (snd (πGr i fibʃq))
    to1 y = PT.rec (squash₂ _ _)
      (λ { (x , r) → sym r ∙ cong (fst (B→fib i)) (isContr→isProp cB x (GroupStr.1g (snd (πGr (suc i) ʃBG∙))))
                     ∙ IsGroupHom.pres1 (snd (B→fib i)) })
      (Ker-fib→A⊂Im-B→fib i y (isContr→isProp cA (fst (fib→A i) y) (GroupStr.1g (snd (πGr i ʃBG̃∙)))))

  -- **E: the lowest homotopy group of the fiber, in degree k, is π_{k+1}(ʃBG)**
  E≅π : GroupIso (πGr (suc j) ʃBG∙) (πGr j fibʃq)
  E≅π = BijectionIso→GroupIso (bijIso (B→fib j) inj surj)
    where
    inj : isInjective (B→fib j)
    inj x k = PT.rec (squash₂ _ _)
      (λ { (g , p) → sym p
           ∙ cong (fst (A→B (suc j))) (isContr→isProp (πcontr ʃBG̃∙ (suc (suc j)) conn̂) g
               (GroupStr.1g (snd (πGr (suc j) ʃBG̃∙))))
           ∙ IsGroupHom.pres1 (snd (A→B (suc j))) })
      (Ker-B→fib⊂Im-A→B j x k)
    surj : isSurjective (B→fib j)
    surj y = Ker-fib→A⊂Im-B→fib j y
      (isContr→isProp (πcontr ʃBG̃∙ (suc j) (isConnectedSubtr (3 + j) 1 conn̂)) (fst (fib→A j) y)
        (GroupStr.1g (snd (πGr j ʃBG̃∙))))

  -- P1's E, abelian
  Eab : AbGroup ℓ-zero
  Eab = Group→AbGroup (πGr j fibʃq) comm
    where
    φ = GroupIso→GroupHom E≅π
    φ⁻ = Iso.inv (fst E≅π)
    comm : (x y : π (suc j) fibʃq)
      → GroupStr._·_ (snd (πGr j fibʃq)) x y ≡ GroupStr._·_ (snd (πGr j fibʃq)) y x
    comm x y =
      cong₂ (GroupStr._·_ (snd (πGr j fibʃq))) (sym (Iso.rightInv (fst E≅π) x)) (sym (Iso.rightInv (fst E≅π) y))
      ∙ sym (IsGroupHom.pres· (snd φ) (φ⁻ x) (φ⁻ y))
      ∙ cong (fst φ) (π-comm j (φ⁻ x) (φ⁻ y))
      ∙ IsGroupHom.pres· (snd φ) (φ⁻ y) (φ⁻ x)
      ∙ cong₂ (GroupStr._·_ (snd (πGr j fibʃq))) (Iso.rightInv (fst E≅π) y) (Iso.rightInv (fst E≅π) x)

  -- **P3 Lem 3.1 with P1's E: τ_{≤k+1}ʃBG ≃∙ K(E, k+1)**
  delooping : EM∙ Eab (suc (suc j)) ≃∙ hLevelTrunc∙ (4 + j) ʃBG∙
  delooping = halting Eab (suc j) ʃBG∙ conn E≅π

  ----------------------------------------------------------------------
  -- π₀ hofib of the cell at the test object K(A, k+1)

  module _ (A : AbGroup ℓ-zero) (nK : isNull S (EM A (suc (suc j)))) where
    private
      K : Type
      K = EM A (suc (suc j))

      k₀ : K
      k₀ = pt (EM∙ A (suc (suc j)))

    -- the cell: restriction along q
    restrict : (BG → K) → (BG̃ → K)
    restrict f = λ y → f (q y)

    private
      -- maps BG̃ → K are constant: K is a (k+1)-type, ʃBG̃ is (k+1)-connected, and K is S-null
      ce : K ≃ (BG̃ → K)
      ce = compEquiv (compEquiv e0 (_ , elim.isEquivPrecompose (λ (_ : Null S BG̃) → tt) (4 + j)
               (λ _ → K , hLevelEM A (suc (suc j))) (isConnected→isConnectedFun (4 + j) conn̂)))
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

      ΣNR : (ʃBG∙ →∙ EM∙ A (suc (suc j))) ≃ (Σ[ f ∈ (BG → K) ] f b₀ ≡ k₀)
      ΣNR = Σ-cong-equiv-fst {B = λ f → f b₀ ≡ k₀} (NullRecEquiv nK)

    -- **the fiber of the cell over the constant map is the type of pointed maps ʃBG →∙ K(A,k+1)**
    -- (kept opaque so that conversion checking does not unfold it)
    opaque
      fib≃ : fiber restrict (λ _ → k₀) ≃ (ʃBG∙ →∙ EM∙ A (suc (suc j)))
      fib≃ = compEquiv (Σ-cong-equiv-snd λ f → congEquiv evEquiv) (invEquiv ΣNR)

    π₀hofib : Type
    π₀hofib = ∥ fiber restrict (λ _ → k₀) ∥₂

    isSetFib : isSet (fiber restrict (λ _ → k₀))
    isSetFib = isOfHLevelRespectEquiv 2 (invEquiv fib≃) (isSetPointedτ ʃBG∙ j Eab delooping A)

    π₀hofib≃ : π₀hofib ≃ (ʃBG∙ →∙ EM∙ A (suc (suc j)))
    π₀hofib≃ = compEquiv (setTruncIdempotent≃ isSetFib) fib≃

    -- **π₀ hofib ≅ Hom(E, A)**
    π₀hofib≅Hom : Iso π₀hofib (AbGroupHom Eab A)
    π₀hofib≅Hom = compIso (equivToIso π₀hofib≃) (pointedτ≅ ʃBG∙ j Eab delooping A)

    -- **π₀ hofib ≅ H^{k+1}(ʃBG; A)**
    π₀hofib≅H : Iso π₀hofib (coHom (suc (suc j)) A (Null S BG))
    π₀hofib≅H = compIso π₀hofib≅Hom (invIso (Hⁿτ≅Hom ʃBG∙ j Eab delooping A))

  -- with A = E: the obstruction class, the fundamental map, goes to id_E
  module _ (nK : isNull S (EM Eab (suc (suc j)))) where
    obstruction : π₀hofib Eab nK
    obstruction = ∣ invEq (fib≃ Eab nK) (fundamentalτ ʃBG∙ j Eab delooping) ∣₂

    -- **the class is id_E ∈ Hom(E, E)**
    obstruction↦id : Iso.fun (π₀hofib≅Hom Eab nK) obstruction ≡ idGroupHom
    obstruction↦id = cong (Iso.fun (pointedτ≅ ʃBG∙ j Eab delooping Eab))
        (secEq (fib≃ Eab nK) (fundamentalτ ʃBG∙ j Eab delooping))
      ∙ fundamentalτ↦id ʃBG∙ j Eab delooping
