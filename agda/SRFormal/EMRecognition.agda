{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Eilenberg–MacLane recognition (Stage 10, cards 95–96).

  For n ≥ 1, a pointed, (n−1)-connected, n-truncated type X with π_n X ≅ G (G abelian when n ≥ 2)
  is pointed-equivalent to K(G, n).

  Route (as in Licata–Finster, "Eilenberg–MacLane spaces in HoTT", 2014):
    • a map between connected types that is an equivalence on loops at the base point is an
      equivalence (`connected-ΩEquiv→Equiv`, from the library's `congEquiv→Equiv`);
    • n = 1: the map K(G,1) = EM₁ G → X is built by EM₁ elimination into the 1-type X, sending
      emloop g to the loop of class g; it is the iso π₁ on loops;
    • n + 1 ≥ 2: K(G, n+1) = ∥Σ K(G,n)∥, so a map out of it is given by north, south ↦ x₀ and
      merid a ↦ ε(a) for the equivalence ε : K(G,n) ≃∙ ΩX of the induction hypothesis; its loop map
      is ε.
-}
module SRFormal.EMRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (idfun ; _∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; +-comm)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.Truncation as T using (hLevelTrunc ; ∣_∣ₕ ; propTruncTrunc1Iso ; PathIdTruncIso)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop)
open import Cubical.HITs.Susp
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.WhiteheadsLemma using (congEquiv→Equiv)
open import Cubical.Homotopy.EilenbergMacLane.Base renaming (elim to EM-elim)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (ΩEM₁Iso ; isConnectedEM₁ ; isConnectedEM ; Iso-EM-ΩEM+1 ; EM≃ΩEM+1 ; EM→ΩEM+1 ; ΩEM+1→EM)

private
  variable
    ℓ : Level

------------------------------------------------------------------------
-- Connectedness in the form used below

-- a 0-connected type: any two points are merely equal
Conn : Type ℓ → Type ℓ
Conn A = (x y : A) → ∥ x ≡ y ∥₁

isConnected→Conn : {A : Type ℓ} (n : ℕ) → isConnected (2 + n) A → Conn A
isConnected→Conn {A = A} n h x y =
  Iso.inv propTruncTrunc1Iso
    (Iso.fun (PathIdTruncIso 1) (isContr→isProp
      (isConnectedSubtr 2 n (subst (λ k → isConnected k A) (+-comm 2 n) h)) ∣ x ∣ₕ ∣ y ∣ₕ))

------------------------------------------------------------------------
-- A map between connected types that is an equivalence on loops at the base point is an
-- equivalence

module _ {A B : Type ℓ} (f : A → B) (a₀ : A) (connA : Conn A) (connB : Conn B)
         (hΩ : isEquiv {A = a₀ ≡ a₀} (cong f)) where

  private
    isContrSetTrunc : {C : Type ℓ} → Conn C → C → isContr ∥ C ∥₂
    isContrSetTrunc conn c =
      ∣ c ∣₂ , ST.elim (λ _ → isOfHLevelPath 2 squash₂ _ _)
                 λ x → PT.rec (squash₂ _ _) (cong ∣_∣₂) (conn c x)

    isEquiv-map : isEquiv (ST.map f)
    isEquiv-map = isoToIsEquiv (iso (ST.map f) (λ _ → ∣ a₀ ∣₂)
      (λ y → isContr→isProp (isContrSetTrunc connB (f a₀)) _ y)
      (λ x → isContr→isProp (isContrSetTrunc connA a₀) _ x))

    isEquiv-cong : (a b : A) → isEquiv {A = a ≡ b} (cong f)
    isEquiv-cong a b =
      PT.rec2 (isPropIsEquiv _)
        (λ p q → J (λ a _ → isEquiv {A = a ≡ b} (cong f))
                   (J (λ b _ → isEquiv {A = a₀ ≡ b} (cong f)) hΩ q) p)
        (connA a₀ a) (connA a₀ b)

  connected-ΩEquiv→Equiv : isEquiv f
  connected-ΩEquiv→Equiv = congEquiv→Equiv f isEquiv-map isEquiv-cong

------------------------------------------------------------------------
-- Milestone (a): n = 1, for any group G
--   a pointed connected 1-type X with π₁ X ≅ G is pointed-equivalent to K(G,1) = EM₁ G

module _ (G : Group ℓ) (X : Pointed ℓ) (conn : isConnected 2 (typ X))
         (gpd : isGroupoid (typ X)) (e : GroupIso (πGr 0 X) G) where

  private
    module G = GroupStr (snd G)
    x₀ : typ X
    x₀ = pt X
    isSetΩX : isSet (x₀ ≡ x₀)
    isSetΩX = gpd x₀ x₀
    Ψ : GroupIso G (πGr 0 X)
    Ψ = invGroupIso e

  -- the loop of class g
  φ : fst G → x₀ ≡ x₀
  φ g = ST.rec isSetΩX (idfun _) (Iso.fun (fst Ψ) g)

  private
    φ-class : (g : fst G) → ∣ φ g ∣₂ ≡ Iso.fun (fst Ψ) g
    φ-class g = ST.elim {B = λ c → ∣ ST.rec isSetΩX (idfun _) c ∣₂ ≡ c}
      (λ _ → isOfHLevelPath 2 squash₂ _ _) (λ _ → refl) (Iso.fun (fst Ψ) g)

  φ-hom : (g h : fst G) → φ (g G.· h) ≡ φ g ∙ φ h
  φ-hom g h = cong (ST.rec isSetΩX (idfun _))
    (φ-class (g G.· h) ∙ IsGroupHom.pres· (snd Ψ) g h
     ∙ cong₂ (·π 0) (sym (φ-class g)) (sym (φ-class h)))

  φ-isEquiv : isEquiv φ
  φ-isEquiv = isoToIsEquiv
    (compIso (fst Ψ) (ST.setTruncIdempotentIso isSetΩX))

  -- the map K(G,1) → X
  recog₁ : EM₁ G → typ X
  recog₁ = EM₁.rec' G gpd x₀ φ φ-hom

  private
    cong-recog₁ : (p : embase ≡ embase) → cong recog₁ p ≡ φ (Iso.fun (ΩEM₁Iso G) p)
    cong-recog₁ p = cong (cong recog₁) (sym (Iso.leftInv (ΩEM₁Iso G) p))

    recog₁-Ω : isEquiv {A = embase ≡ embase} (cong recog₁)
    recog₁-Ω = subst isEquiv (sym (funExt cong-recog₁))
      (snd (compEquiv (isoToEquiv (ΩEM₁Iso G)) (φ , φ-isEquiv)))

  -- **EM recognition, n = 1**:  K(G,1) ≃∙ X
  EM₁-recognition : (EM₁ G , embase) ≃∙ X
  fst (fst EM₁-recognition) = recog₁
  snd (fst EM₁-recognition) =
    connected-ΩEquiv→Equiv recog₁ embase
      (isConnected→Conn 0 (isConnectedEM₁ G)) (isConnected→Conn 0 conn) recog₁-Ω
  snd EM₁-recognition = refl

------------------------------------------------------------------------
-- Milestone (b): every n ≥ 1, for abelian G
--   K(G, suc n) ≃∙ X  for X pointed, n-connected, (suc n)-truncated, with π_{suc n} X ≅ G

module _ (G : AbGroup ℓ) where

  -- the map K(G, n+2) → X out of an equivalence ε : K(G, n+1) ≃∙ ΩX
  F-raw : (n : ℕ) (X : Pointed ℓ) (ε : EM∙ G (suc n) ≃∙ Ω X) → Susp (EM-raw G (suc n)) → typ X
  F-raw n X ε north = pt X
  F-raw n X ε south = pt X
  F-raw n X ε (merid a i) = fst (fst ε) (EM-raw→EM G (suc n) a) i

  F : (n : ℕ) (X : Pointed ℓ) (h : isOfHLevel (4 + n) (typ X)) (ε : EM∙ G (suc n) ≃∙ Ω X)
    → EM G (suc (suc n)) → typ X
  F n X h ε = T.rec h (F-raw n X ε)

  -- on the image of a raw point, the loop map of F is ε
  private
    cong-F-raw : (n : ℕ) (X : Pointed ℓ) (h : isOfHLevel (4 + n) (typ X))
      (ε : EM∙ G (suc n) ≃∙ Ω X) (a : EM-raw G (suc n))
      → cong (F n X h ε) (EM→ΩEM+1 {G = G} (suc n) (EM-raw→EM G (suc n) a))
      ≡ fst (fst ε) (EM-raw→EM G (suc n) a)
    cong-F-raw zero X h ε a =
        cong-∙ (F-raw zero X ε) (merid a) (sym (merid (ptEM-raw {n = 1} {G = G})))
      ∙ cong (fst (fst ε) a ∙_) (cong sym (snd ε))
      ∙ sym (rUnit _)
    cong-F-raw (suc m) X h ε a =
        cong-∙ (F-raw (suc m) X ε) (merid a) (sym (merid (ptEM-raw {n = suc (suc m)} {G = G})))
      ∙ cong (fst (fst ε) ∣ a ∣ₕ ∙_) (cong sym (snd ε))
      ∙ sym (rUnit _)

  cong-F : (n : ℕ) (X : Pointed ℓ) (h : isOfHLevel (4 + n) (typ X))
    (ε : EM∙ G (suc n) ≃∙ Ω X) (x : EM G (suc n))
    → cong (F n X h ε) (EM→ΩEM+1 {G = G} (suc n) x) ≡ fst (fst ε) x
  cong-F n X h ε = EM-elim (suc n)
    (λ _ → isOfHLevelPath (3 + n) (isOfHLevelPath' (3 + n) h (pt X) (pt X)) _ _)
    (cong-F-raw n X h ε)

  F-Ω : (n : ℕ) (X : Pointed ℓ) (h : isOfHLevel (4 + n) (typ X)) (ε : EM∙ G (suc n) ≃∙ Ω X)
    → isEquiv {A = 0ₖ {G = G} (suc (suc n)) ≡ 0ₖ (suc (suc n))} (cong (F n X h ε))
  F-Ω n X h ε =
    subst isEquiv (sym (funExt λ p →
        cong (cong (F n X h ε)) (sym (Iso.rightInv (Iso-EM-ΩEM+1 {G = G} (suc n)) p))
      ∙ cong-F n X h ε (ΩEM+1→EM {G = G} (suc n) p)))
      (snd (compEquiv (invEquiv (EM≃ΩEM+1 {G = G} (suc n))) (fst ε)))

  -- **EM recognition**: for every n,  K(G, n+1) ≃∙ X
  EM-recognition : (n : ℕ) (X : Pointed ℓ)
    → isConnected (2 + n) (typ X) → isOfHLevel (3 + n) (typ X)
    → GroupIso (πGr n X) (AbGroup→Group G)
    → EM∙ G (suc n) ≃∙ X
  EM-recognition zero X conn h e = EM₁-recognition (AbGroup→Group G) X conn h e
  EM-recognition (suc n) X conn h e = (F n X h ε , isEquivF) , refl
    where
    ε : EM∙ G (suc n) ≃∙ Ω X
    ε = EM-recognition n (Ω X) (isConnectedPath (2 + n) conn (pt X) (pt X))
          (isOfHLevelPath' (3 + n) h (pt X) (pt X)) (compGroupIso (GrIso-πΩ-π n) e)
    isEquivF : isEquiv (F n X h ε)
    isEquivF = connected-ΩEquiv→Equiv (F n X h ε) (0ₖ (suc (suc n)))
      (isConnected→Conn (suc n) (isConnectedEM {G' = G} (suc (suc n))))
      (isConnected→Conn (suc n) conn) (F-Ω n X h ε)
