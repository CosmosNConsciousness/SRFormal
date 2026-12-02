{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The intrinsic cell for every crisp structure group G (Step 4, L-G; card 166).

  P1 §2.3.1: "Let Ã_ω → A_ω be the map of classifying objects induced by the universal cover of the
  structure group of a level, BG̃ → BG for A_ω ≃ BG … It is an equivalence precisely when c_ω is,
  that is, precisely when π₁(G) = 0."
  P1 Rem classifying-objects-status: "a classifier that is not simply connected cannot enter with
  its intrinsic cell silent."
  P1 Rem shape-corner-identification: "For G a smooth group, the shape modality returns
  Π BG_conn ≃ B(ΠG), which agrees with the discrete B^{k+1}E only when ΠG is itself an
  Eilenberg–MacLane space K(E,k)".

  G is a crisp ∞-group given by its crisp, pointed, connected delooping BG; G = Ω(BG, pt). Its
  topological π₁ is π₁(ʃG): for a closed manifold that is π₁ of its homotopy type by the cited
  hypothesis `ClosedManifoldShape` (Cited.agda, card 167).
  • `cω : BG̃ → BG`: the universal cover, the pullback of the 2-connected cover of ʃBG along the
    shape unit (UniversalCover, card 165).
  • `intrinsic-cell≃π₂` / **`intrinsic-cell≃π₁`**: for G with connected shape, the intrinsic cell
    η_cov (the unit whiskered by π*, card 156) is invertible exactly when π₁(ʃG) is trivial.
  • `not-simply-connected→not-silent`: Rem classifying-objects-status.
  • `shape-corner-only-when`: if ʃBG ≃∙ K(E, k+1) then ʃG ≃ K(E, k) (Rem shape-corner-identification).
  • Instances: U(1) (π₂ʃBU(1) = π₂K(ℤ,2) ≅ ℤ: the cell is not invertible) and the additive line
    R (ʃBR contractible: the cell is invertible).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathlEquiv ; compPathrEquiv)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; snotz)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.Nullification using (∣_∣ ; elim ; isNull ; isNullΠ)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1 ; EM→ΩEM+1-0ₖ)
open import Cubical.Foundations.Equiv.PathSplit using (fromIsEquiv)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.UniversalCover
open import SRFormal.Cohesion.TowerMechanisms using (ηInvertible ; π* ; ηcov-invertible≃equiv)

module SRFormal.Cohesion.GeneralG
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.Deloop J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (Ωʃ ; Ωʃ-σ)

------------------------------------------------------------------------
-- Small lemmas

-- propositions are ʃ-modal (the line is inhabited)
isNullProp : {P : Type} → isProp P → isNull S P
isNullProp pP _ = fromIsEquiv _ (isoToIsEquiv
  (iso _ (λ f → f (CommRingStr.0r (snd Rring))) (λ f → funExt λ r → pP _ _) (λ _ → refl)))

-- ʃ preserves connectedness
ʃ-Conn : {A : Type} → Conn A → Conn (ʃ A)
ʃ-Conn c = elim (λ _ → isNullΠ λ _ → isNullProp squash₁)
  (λ a → elim (λ _ → isNullProp squash₁) (λ b → PT.map (cong ∣_∣) (c a b)))

Conn-equiv : {A B : Type} → A ≃ B → Conn B → Conn A
Conn-equiv e c x y = PT.map (λ p → sym (retEq e x) ∙∙ cong (invEq e) p ∙∙ retEq e y)
  (c (equivFun e x) (equivFun e y))

-- loops along an equivalence carrying a to b
Ω≃ : {A B : Type} {a : A} {b : B} (e : A ≃ B) → equivFun e a ≡ b → (a ≡ a) ≃ (b ≡ b)
Ω≃ e p = compEquiv (congEquiv e) (compEquiv (compPathlEquiv (sym p)) (compPathrEquiv p))

Ω≃-refl : {A B : Type} {a : A} {b : B} (e : A ≃ B) (p : equivFun e a ≡ b) → equivFun (Ω≃ e p) refl ≡ refl
Ω≃-refl e p = cong (_∙ p) (sym (rUnit (sym p))) ∙ lCancel p
  where open import Cubical.Foundations.GroupoidLaws using (rUnit ; lCancel)

π₁≃ : {A B : Type} {a : A} {b : B} (e : A ≃ B) (p : equivFun e a ≡ b)
  → ∥ Path (a ≡ a) refl refl ∥₂ ≃ ∥ Path (b ≡ b) refl refl ∥₂
π₁≃ e p = isoToEquiv (ST.setTruncIso (equivToIso (Ω≃ (Ω≃ e p) (Ω≃-refl e p))))

------------------------------------------------------------------------
-- The universal cover of a crisp structure group, and its intrinsic cell

module _ (@♭ BG : Type) (@♭ b₀ : BG) (@♭ conn : Conn BG) where

  G : Type
  G = b₀ ≡ b₀

  ʃBG∙ : Pointed ℓ-zero
  ʃBG∙ = ʃ BG , ∣ b₀ ∣

  -- **P1's universal cover BG̃ → BG**
  BG̃ : Type
  BG̃ = B̃ ʃBG∙ ∣_∣

  cω : BG̃ → BG
  cω = c ʃBG∙ ∣_∣

  -- **its intrinsic cell is invertible iff π₂(ʃBG) is trivial** (when ΩʃBG is connected)
  intrinsic-cell≃π₂ : Conn (Path (ʃ BG) ∣ b₀ ∣ ∣ b₀ ∣)
    → ((Y : Type) → ηInvertible cω (π* cω Y)) ≃ isContr ∥ Path (Path (ʃ BG) ∣ b₀ ∣ ∣ b₀ ∣) refl refl ∥₂
  intrinsic-cell≃π₂ connΩ = compEquiv (ηcov-invertible≃equiv cω)
    (cover-equiv≃π₁ ʃBG∙ ∣_∣ (ʃ-Conn conn) b₀ refl connΩ)

  -- ΩʃBG ≃ ʃG, pointed ([My] Lemma 2.4.1)
  ʃG≃ΩʃBG : ʃ G ≃ Path (ʃ BG) ∣ b₀ ∣ ∣ b₀ ∣
  ʃG≃ΩʃBG = Ωʃ b₀ conn

  -- π₁(ʃG)
  π₁ʃG : Type
  π₁ʃG = ∥ Path (ʃ G) ∣ refl ∣ ∣ refl ∣ ∥₂

  -- **P1 §2.3.1: the intrinsic cell is an equivalence precisely when π₁(G) = 0** (G connected)
  intrinsic-cell≃π₁ : Conn (ʃ G) → ((Y : Type) → ηInvertible cω (π* cω Y)) ≃ isContr π₁ʃG
  intrinsic-cell≃π₁ connʃG =
    compEquiv (intrinsic-cell≃π₂ (Conn-equiv (invEquiv ʃG≃ΩʃBG) connʃG))
      (propBiimpl→Equiv isPropIsContr isPropIsContr
        (isOfHLevelRespectEquiv 0 (invEquiv e))
        (isOfHLevelRespectEquiv 0 e))
    where
    e : π₁ʃG ≃ ∥ Path (Path (ʃ BG) ∣ b₀ ∣ ∣ b₀ ∣) refl refl ∥₂
    e = isoToEquiv (ST.setTruncIso (equivToIso (Ω≃ ʃG≃ΩʃBG (Ωʃ-σ b₀ conn refl))))

  -- **Rem classifying-objects-status: a classifier that is not simply connected cannot enter with
  -- its intrinsic cell silent**
  not-simply-connected→not-silent : Conn (ʃ G) → ¬ isContr π₁ʃG
    → ¬ ((Y : Type) → ηInvertible cω (π* cω Y))
  not-simply-connected→not-silent connʃG h silent = h (equivFun (intrinsic-cell≃π₁ connʃG) silent)

  -- **Rem shape-corner-identification: ʃBG agrees with B^{k+1}E only when ʃG ≃ K(E, k)**
  shape-corner-only-when : (E : AbGroup ℓ-zero) (k : ℕ) → EM∙ E (suc k) ≃∙ ʃBG∙ → ʃ G ≃ EM E k
  shape-corner-only-when E k (e , e₀) =
    compEquiv ʃG≃ΩʃBG (compEquiv (invEquiv (Ω≃ e e₀)) (invEquiv (EM≃ΩEM+1 {G = E} k)))

------------------------------------------------------------------------
-- With the cited Layer 2 hypothesis: G a closed manifold (card 167)

open import SRFormal.Cohesion.Cited using (ClosedManifoldShape ; Sph)
open import Cubical.HITs.Nullification using (nullPreservesEquiv)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Truncation as T using (∥_∥_)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)

module _ (𝒞 : ClosedManifoldShape Rring ʃ) (@♭ BG : Type) (@♭ b₀ : BG) (@♭ conn : Conn BG)
         (M : Type) (m : ClosedManifoldShape.ClosedManifold 𝒞 M) (e : G BG b₀ conn ≃ M) where
  open ClosedManifoldShape 𝒞

  -- ʃG ≃ the homotopy type of the manifold
  ʃG≃H : ʃ (G BG b₀ conn) ≃ homotopyType M m
  ʃG≃H = compEquiv (nullPreservesEquiv S e) (shape M m)

  h₀ : homotopyType M m
  h₀ = equivFun ʃG≃H ∣ refl ∣

  -- **the intrinsic cell is invertible exactly when π₁ of the manifold's homotopy type is trivial**
  manifold-cell≃π₁ : Conn (ʃ (G BG b₀ conn))
    → ((Y : Type) → ηInvertible (cω BG b₀ conn) (π* (cω BG b₀ conn) Y)) ≃ isContr ∥ h₀ ≡ h₀ ∥₂
  manifold-cell≃π₁ connʃG = compEquiv (intrinsic-cell≃π₁ BG b₀ conn connʃG)
    (propBiimpl→Equiv isPropIsContr isPropIsContr
      (isOfHLevelRespectEquiv 0 eπ) (isOfHLevelRespectEquiv 0 (invEquiv eπ)))
    where
    eπ : π₁ʃG BG b₀ conn ≃ ∥ h₀ ≡ h₀ ∥₂
    eπ = isoToEquiv (ST.setTruncIso (equivToIso (Ω≃ ʃG≃H refl)))

-- **a structure group whose underlying manifold is the 3-sphere (SU(2)) enters silently**
S³-silent : (𝒞 : ClosedManifoldShape Rring ʃ) (@♭ BG : Type) (@♭ b₀ : BG) (@♭ conn : Conn BG)
  (e : G BG b₀ conn ≃ Sph Rring 3)
  → (Y : Type) → ηInvertible (cω BG b₀ conn) (π* (cω BG b₀ conn) Y)
S³-silent 𝒞 BG b₀ conn e =
  invEq (manifold-cell≃π₁ 𝒞 BG b₀ conn (Sph Rring 3) (sphere 3) e connʃG) (π₁-trivial _)
  where
  open ClosedManifoldShape 𝒞
  H = homotopyType (Sph Rring 3) (sphere 3)
  conn4 : isConnected 4 H
  conn4 = subst (isConnected 4) (sym (sphere-type 3)) (sphereConnected 3)
  π₁-trivial : (x : H) → isContr ∥ x ≡ x ∥₂
  π₁-trivial x = isOfHLevelRespectEquiv 0 (isoToEquiv (invIso T.setTruncTrunc2Iso))
    (isConnectedSubtr 2 1 (isConnectedPath 3 conn4 x x))
  connʃG : Conn (ʃ (G BG b₀ conn))
  connʃG = Conn-equiv (ʃG≃H 𝒞 BG b₀ conn (Sph Rring 3) (sphere 3) e)
    (isConnected→Conn 2 conn4)

------------------------------------------------------------------------
-- Instances

module Instances
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  where

  open import Cubical.Algebra.Group.Base using (Group)
  open import Cubical.Data.Int using (isSetℤ)
  open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU)
  open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
    using (ʃBU≃∙K₂ ; ʃBR-isContr ; ʃBU-isConnected)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM₁)

  connEM₁ : {G : Group ℓ-zero} → Conn (EM₁ G)
  connEM₁ {G} = isConnected→Conn 0 (isConnectedEM₁ G)

  private
    connΩU : Conn (Path (ʃ BU) ∣ embase ∣ ∣ embase ∣)
    connΩU = isConnected→Conn 0 (isConnectedPath 2 ʃBU-isConnected _ _)

    -- π₂ K(ℤ,2) ≃ ∥ℤ∥₂
    e₁ : EM ℤAbGroup 1 ≃ Path (EM ℤAbGroup 2) (0ₖ {G = ℤAbGroup} 2) (0ₖ {G = ℤAbGroup} 2)
    e₁ = EM≃ΩEM+1 {G = ℤAbGroup} 1
    e₀ : EM ℤAbGroup 0 ≃ Path (EM ℤAbGroup 1) (0ₖ {G = ℤAbGroup} 1) (0ₖ {G = ℤAbGroup} 1)
    e₀ = EM≃ΩEM+1 {G = ℤAbGroup} 0
    e₁⁻refl : invEq e₁ refl ≡ 0ₖ {G = ℤAbGroup} 1
    e₁⁻refl = cong (invEq e₁) (sym (EM→ΩEM+1-0ₖ {G = ℤAbGroup} 1)) ∙ retEq e₁ (0ₖ {G = ℤAbGroup} 1)
    π₂K₂≃ℤ : ∥ Path (Path (EM ℤAbGroup 2) (0ₖ {G = ℤAbGroup} 2) (0ₖ {G = ℤAbGroup} 2)) refl refl ∥₂ ≃ ∥ ℤ ∥₂
    π₂K₂≃ℤ = isoToEquiv (ST.setTruncIso (equivToIso
      (compEquiv (Ω≃ (invEquiv e₁) e₁⁻refl) (invEquiv e₀))))

    ℤ-not-contr : ¬ isContr ∥ ℤ ∥₂
    ℤ-not-contr h = snotz (injPos (PT.rec (isSetℤ _ _) (λ p → p)
      (Iso.fun PathIdTrunc₀Iso (isContr→isProp h ∣ pos 1 ∣₂ ∣ pos 0 ∣₂))))
      where open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso)

    π₂ʃBU-not-contr : ¬ isContr ∥ Path (Path (ʃ BU) ∣ embase ∣ ∣ embase ∣) refl refl ∥₂
    π₂ʃBU-not-contr h = ℤ-not-contr (isOfHLevelRespectEquiv 0
      (compEquiv (invEquiv (π₁≃ (fst ʃBU≃∙K₂) (snd ʃBU≃∙K₂))) π₂K₂≃ℤ) h)

  -- **U(1): the intrinsic cell is not invertible** (π₂ ʃBU(1) = π₂ K(ℤ,2) ≅ ℤ)
  u1-not-silent : ¬ ((Y : Type) → ηInvertible (cω BU embase connEM₁) (π* (cω BU embase connEM₁) Y))
  u1-not-silent h = π₂ʃBU-not-contr (equivFun (intrinsic-cell≃π₂ BU embase connEM₁ connΩU) h)

  -- **the additive line R: the intrinsic cell is invertible** (ʃBR is contractible)
  R-silent : (Y : Type) → ηInvertible (cω BR embase connEM₁) (π* (cω BR embase connEM₁) Y)
  R-silent = invEq (intrinsic-cell≃π₂ BR embase connEM₁ connΩR) π₂-contr
    where
    ΩR-contr : isContr (Path (ʃ BR) ∣ embase ∣ ∣ embase ∣)
    ΩR-contr = isContr→isContrPath ʃBR-isContr _ _
    connΩR : Conn (Path (ʃ BR) ∣ embase ∣ ∣ embase ∣)
    connΩR x y = ∣ isContr→isProp ΩR-contr x y ∣₁
    π₂-contr : isContr ∥ Path (Path (ʃ BR) ∣ embase ∣ ∣ embase ∣) refl refl ∥₂
    π₂-contr = ∣ refl ∣₂ , ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      (λ p → cong ∣_∣₂ (isProp→isSet (isContr→isProp ΩR-contr) _ _ refl p))
