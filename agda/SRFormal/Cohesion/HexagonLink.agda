{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  One BU(1)_conn for cards 116 and 118 (Stage 16 review).

  Card 116 presents BU(1)_conn as Ω³Y₄, the loops of a triple delooping (DeloopU1), and gives the
  class sets Being(X) the group structure Be(X) of the hexagon one degree up. Card 118 works with
  BU(1)_conn := Λ¹//U(1) = fib(Bd) directly and computes J(X) = im(j) ⊆ Being(X). This file links
  the two:
  • `Transfer`: a crisp pointed equivalence e : (A, a) ≃ (B, b) carries the left half of the
    hexagon along: ʃe : ʃA ≃ ʃB, e∞ : A∞ ≃ B∞ and ♭e∞ : ♭A∞ ≃ ♭B∞, commuting with the shape units
    σ, the projections π∞ and j = π∞ ∘ (−)♭, and preserving the base points.
  • `link`: BU(1)_conn ≃ Ω³Y₄ (DeloopU1), crisp and pointed (b₀ ↦ refl).
  • `J-link`: card 118's J(X), the image of j on classes, is exactly the image of card 116's group
    homomorphism Post X 0 j♭∙ : Cl X 0 ♭G∞∙ → Be(X), under card 116's bijection Being(X) ≃ Be(X).
    So J(X) is a subgroup of the abelian group Be(X) (the image of a homomorphism), and card 118's
    statements are about the same BU(1)_conn as card 116's.
  Not shown: that the bijection J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) of card 118 is a homomorphism for the
  group structure J(X) inherits from Be(X) (see card 118).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.CommRing
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIso)
open import Cubical.HITs.Nullification
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.FibreGroups using (Cl ; Post)
import SRFormal.Cohesion.ClassesU1
import SRFormal.Cohesion.FlatHolonomyJ

module SRFormal.Cohesion.HexagonLink
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  (@♭ res : FormClassifiers.FormResolution Rring char0 D)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭-equiv)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn)
open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (Ω³Y₄ ; Ω³Y₄≃BU1conn ; Ω³Y₄≃BU1conn-pt)

module C = SRFormal.Cohesion.ClassesU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
module F = SRFormal.Cohesion.FlatHolonomyJ J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res

------------------------------------------------------------------------
-- Carrying the hexagon's left half along a crisp pointed equivalence

module Transfer {@♭ A B : Type} (@♭ a : A) (@♭ b : B) (@♭ e : A ≃ B) (@♭ ep : equivFun e a ≡ b) where

  ʃe : ʃ A ≃ ʃ B
  ʃe = isoToEquiv (iso (rec (isNull-Null S) (λ x → ∣ equivFun e x ∣))
    (rec (isNull-Null S) (λ y → ∣ invEq e y ∣))
    (elim (λ _ → isNull≡ (isNull-Null S)) (λ y → cong ∣_∣ (secEq e y)))
    (elim (λ _ → isNull≡ (isNull-Null S)) (λ x → cong ∣_∣ (retEq e x))))

  -- the shape units
  σA : A → ʃ A
  σA = ∣_∣

  σB : B → ʃ B
  σB = ∣_∣

  σ-compat : (x : A) → equivFun ʃe (σA x) ≡ σB (equivFun e x)
  σ-compat x = refl

  -- the universal ∞-covers: fibres of the shape units over the base points
  A∞ B∞ : Type
  A∞ = fiber σA (σA a)
  B∞ = fiber σB (σB b)

  e∞ : A∞ ≃ B∞
  e∞ = Σ-cong-equiv e (λ x → compEquiv (congEquiv ʃe) (compPathrEquiv (cong σB ep)))

  π∞-compat : (w : A∞) → fst (equivFun e∞ w) ≡ equivFun e (fst w)
  π∞-compat w = refl

  e∞-pt : equivFun e∞ (a , refl) ≡ (b , refl)
  e∞-pt = ΣPathP (ep , (sym (lUnit (cong σB ep)) ◁ λ i j → σB (ep (i ∨ j))))

  ♭e∞ : ♭ A∞ ≃ ♭ B∞
  ♭e∞ = ♭-equiv e∞

  -- j = π∞ ∘ (−)♭ commutes with the transfer
  j-compat : (v : ♭ A∞) → fst (ε {A = B∞} (equivFun ♭e∞ v)) ≡ equivFun e (fst (ε {A = A∞} v))
  j-compat = ♭-ind (λ v → fst (ε {A = B∞} (equivFun ♭e∞ v)) ≡ equivFun e (fst (ε {A = A∞} v))) (λ x → refl)

------------------------------------------------------------------------
-- Images correspond along equivalences of source and target

im-transfer : {U V U' V' : Type} (eU : U ≃ U') (eV : V ≃ V') (m : U → V) (m' : U' → V')
  → ((h : U) → m' (equivFun eU h) ≡ equivFun eV (m h))
  → (y : V) → ∥ Σ[ h ∈ U ] m h ≡ y ∥₁ ≃ ∥ Σ[ h' ∈ U' ] m' h' ≡ equivFun eV y ∥₁
im-transfer eU eV m m' nat y = propBiimpl→Equiv PT.squash₁ PT.squash₁
  (PT.map λ (h , p) → equivFun eU h , nat h ∙ cong (equivFun eV) p)
  (PT.map λ (h' , p) → invEq eU h' ,
    invEq (congEquiv eV) (sym (nat (invEq eU h')) ∙ cong m' (secEq eU h') ∙ p))

------------------------------------------------------------------------
-- The link at U(1)

-- **BU(1)_conn ≃ Ω³Y₄, crisp and pointed** (kept opaque; `link≡` unfolds it)
opaque
  link : BU1conn ≃ Ω³Y₄
  link = invEquiv Ω³Y₄≃BU1conn

  link≡ : link ≡ invEquiv Ω³Y₄≃BU1conn
  link≡ = refl

  link-pt : equivFun link F.b₀ ≡ refl
  link-pt = sym (cong (invEq Ω³Y₄≃BU1conn) Ω³Y₄≃BU1conn-pt) ∙ retEq Ω³Y₄≃BU1conn refl

module T = Transfer F.b₀ refl link link-pt

-- card 118's ♭G∞ is card 116's lower ♭G∞, compatibly with j (both sides definitionally as above)
♭G∞-link : ♭ F.G∞ ≃ ♭ C.D3.L.G∞
♭G∞-link = T.♭e∞

j-link : (v : ♭ F.G∞) → C.D3.L.π∞ (ε (equivFun ♭G∞-link v)) ≡ equivFun link (F.j v)
j-link = T.j-compat

module _ (X : Type) where

  private
    -- classes along the link; the same map as in card 116's Being≃Be
    eB' : BU1conn ≃ Ω³Y₄ → F.Being X ≃ ∥ (X → Ω³Y₄) ∥₂
    eB' e = isoToEquiv (setTruncIso (equivToIso (equivΠCod (λ _ → e))))

    eB : F.Being X ≃ ∥ (X → Ω³Y₄) ∥₂
    eB = eB' link

    e♭ : ∥ (X → ♭ F.G∞) ∥₂ ≃ ∥ (X → ♭ C.D3.L.G∞) ∥₂
    e♭ = isoToEquiv (setTruncIso (equivToIso (equivΠCod (λ _ → T.♭e∞))))

    nat₁ : (h : ∥ (X → ♭ F.G∞) ∥₂)
      → C.CS.map₂ X (C.CS.j X) (equivFun e♭ h) ≡ equivFun eB (ST.map (λ k x → F.j (k x)) h)
    nat₁ = ST.elim {B = λ h → C.CS.map₂ X (C.CS.j X) (equivFun e♭ h) ≡ equivFun eB (ST.map (λ k x → F.j (k x)) h)}
      (λ _ → isProp→isSet (squash₂ _ _)) λ (k : X → ♭ F.G∞) → cong ∣_∣₂
      (funExt {f = λ x → fst (ε {A = T.B∞} (equivFun T.♭e∞ (k x)))} {g = λ x → equivFun link (F.j (k x))}
        λ x → T.j-compat (k x))

    nat₂ : (h : ∥ (X → ♭ C.D3.L.G∞) ∥₂)
      → fst (Post X 0 (C.j♭∙ X)) (equivFun (C.βL.β X) h) ≡ equivFun (C.βG.β X) (C.CS.map₂ X (C.CS.j X) h)
    nat₂ h = sym (C.β-j X h)

  -- **card 118's J(X) is the image of card 116's homomorphism j_* in Be(X)**
  J-link : (O : F.Being X)
    → F.inJ X O ≃ isInIm (Post X 0 (C.j♭∙ X)) (equivFun (C.βG.β X) (equivFun eB O))
  J-link O = compEquiv (im-transfer e♭ eB (ST.map (λ k x → F.j (k x))) (C.CS.map₂ X (C.CS.j X)) nat₁ O)
    (im-transfer (C.βL.β X) (C.βG.β X) (C.CS.map₂ X (C.CS.j X)) (fst (Post X 0 (C.j♭∙ X))) nat₂ (equivFun eB O))

  -- the bijection used is card 116's Being(X) ≃ Be(X)
  J-link-Be : (O : F.Being X) → equivFun (C.βG.β X) (equivFun eB O) ≡ equivFun (C.Being≃Be X) O
  J-link-Be O = cong (λ e → equivFun (C.βG.β X) (equivFun (eB' e) O)) link≡
