{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Classes at a circle test object in a simply connected discrete corner (Stage 25, (4a); card 143).

  P1 §3.1.2 (The Gauge-Fixing Lift): "On classes at a test object X it is surjective when X is a
  closed manifold, every real class having a closed representative (de~Rham's theorem), and when
  π₀𝓔_ω(X, Π♭_dR Ê_ω) = 0, as at the U(1) level over C_N, where this group is H²(S¹;ℝ) = 0."

  This file proves the vanishing in general, with no de Rham hypothesis and no form classifiers:
  • `circle-classes`: for a ʃ-modal (discrete) Z, connected, with a base point whose loop space is
    connected, and a test type X with ʃX ≃ S¹, the class set ∥X → Z∥₂ is contractible. Maps out of
    X factor through ʃX ≃ S¹; a map S¹ → Z is a free loop (z, p); connectivity of Z moves z to the
    base point, and connectivity of Ω Z contracts p.
  • `Corner.ʃg-conn`: for every crisp pointed connected BG, the corner ʃg of its hexagon (card 110)
    is connected: ʃg ≃ ♭BG∞, ♭ preserves connectivity, and BG∞ = fib(BG → ʃBG) is connected,
    because every loop of ʃBG at the base point is merely the shape of a loop of BG
    ([My] Lemma 2.4.1, `Ωʃ`).
  • Non-vacuity of the loop-space hypothesis: Z = S¹ is discrete and connected, X = S¹ has
    ʃS¹ ≃ S¹, and ∥S¹ → S¹∥₂ is not contractible (the degree separates id from the constant map).
    So the degree-1 analogue, H¹(S¹; ℤ) at the corner ʃG ≃ S¹, does not vanish; the argument uses
    that Ω Z is connected, i.e. that the corner is a degree-2 object.
  The instance at U(1), for P1's Π♭_dR Ê_ω with Ê_ω = BU(1)_conn, is in DeRhamU1.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.PathSplit using (fromIsEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int using (ℤ ; pos ; injPos ; isSetℤ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; winding ; toPropElim ; basechange2⁻)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)
import SRFormal.Cohesion.Hexagon

module SRFormal.Cohesion.CircleClasses
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (♭-Conn)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.Deloop J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (Ωʃ ; Ωʃ-σ)
open import SRFormal.Cohesion.Discrete J♭crisp S¹crisp using (isEquiv-εS¹)

------------------------------------------------------------------------
-- Small lemmas

Conn-equiv' : {A B : Type} → A ≃ B → Conn B → Conn A
Conn-equiv' e c x y = PT.map (λ p → sym (retEq e x) ∙∙ cong (invEq e) p ∙∙ retEq e y)
  (c (equivFun e x) (equivFun e y))

-- connected from a base point
Conn-from : {A : Type} (a : A) → ((x : A) → ∥ x ≡ a ∥₁) → Conn A
Conn-from a h x y = PT.rec2 squash₁ (λ p q → ∣ p ∙ sym q ∣₁) (h x) (h y)

-- propositions are ʃ-modal (the line is inhabited)
isNullProp : {P : Type} → isProp P → isNull S P
isNullProp pP _ = fromIsEquiv _ (isoToIsEquiv
  (iso _ (λ f → f (CommRingStr.0r (snd Rring))) (λ f → funExt λ r → pP _ _) (λ _ → refl)))

------------------------------------------------------------------------
-- A map out of the circle is a free loop

private
  fl : {Z : Type} (z : Z) → z ≡ z → S¹ → Z
  fl z p base = z
  fl z p (loop i) = p i

  fl-η : {Z : Type} (h : S¹ → Z) → h ≡ fl (h base) (cong h loop)
  fl-η h = funExt λ { base → refl ; (loop i) → refl }

  fl-const : {Z : Type} (z : Z) → (λ (_ : S¹) → z) ≡ fl z refl
  fl-const z = funExt λ { base → refl ; (loop i) → refl }

-- every map S¹ → Z is merely constant, when Z and its loop space are connected
loops-trivial : {Z : Type} (z₀ : Z) → Conn Z → Conn (z₀ ≡ z₀)
  → (h : S¹ → Z) → ∥ h ≡ (λ _ → z₀) ∥₁
loops-trivial z₀ cZ cΩ h = PT.rec squash₁ step (cZ (h base) z₀)
  where
  step : h base ≡ z₀ → ∥ h ≡ (λ _ → z₀) ∥₁
  step a = PT.map
    (λ s → fl-η h ∙∙ cong (λ (w : Σ[ z ∈ _ ] z ≡ z) → fl (fst w) (snd w)) (ΣPathP (a , toPathP s))
                  ∙∙ sym (fl-const z₀))
    (cΩ (subst (λ w → w ≡ w) a (cong h loop)) refl)

------------------------------------------------------------------------
-- **The class set at a circle test object is trivial**

circle-classes : {Z : Type} → isNull S Z → (z₀ : Z) → Conn Z → Conn (z₀ ≡ z₀)
  → (X : Type) → ∥ ʃ X ≃ S¹ ∥₁ → isContr ∥ (X → Z) ∥₂
circle-classes {Z} nZ z₀ cZ cΩ X eX = ∣ (λ _ → z₀) ∣₂ ,
  ST.elim (λ _ → isProp→isSet (squash₂ _ _))
    (λ f → PT.rec (squash₂ _ _) (λ e → PT.rec (squash₂ _ _) (λ H → sym (cong ∣_∣₂ (path f e H)))
      (loops-trivial z₀ cZ cΩ (rec nZ f ∘ invEq e))) eX)
  where
  path : (f : X → Z) (e : ʃ X ≃ S¹) → rec nZ f ∘ invEq e ≡ (λ _ → z₀) → f ≡ (λ _ → z₀)
  path f e H = funExt λ x → cong (rec nZ f) (sym (retEq e ∣ x ∣)) ∙ funExt⁻ H (equivFun e ∣ x ∣)

------------------------------------------------------------------------
-- The corner ʃg of the hexagon of a crisp pointed connected BG is connected

module Corner (@♭ BG : Type) (@♭ pt : BG) (@♭ conn : Conn BG) where
  open SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← BG pt conn
    using (BG∞ ; g ; g₀ ; ʃg≃♭BG∞)

  -- every loop of ʃBG at the base point is merely the shape of a loop of BG
  ʃloop : (q : Path (ʃ BG) ∣ pt ∣ ∣ pt ∣) → ∥ Σ[ l ∈ pt ≡ pt ] cong ∣_∣ l ≡ q ∥₁
  ʃloop q = PT.map (λ (l , r) → l , sym (Ωʃ-σ pt conn l) ∙ cong (equivFun (Ωʃ pt conn)) r ∙ secEq (Ωʃ pt conn) q)
    (elim {Y = λ c → ∥ Σ[ l ∈ pt ≡ pt ] ∣ l ∣ ≡ c ∥₁} (λ _ → isNullProp squash₁)
      (λ l → ∣ l , refl ∣₁) (invEq (Ωʃ pt conn) q))

  private
    to-base₀ : (q : Path (ʃ BG) ∣ pt ∣ ∣ pt ∣) → ∥ Path BG∞ (pt , q) (pt , refl) ∥₁
    to-base₀ q = PT.map (λ (l , r) → cong (pt ,_) (sym r) ∙ ΣPathP (l , λ i j → ∣ l (i ∨ j) ∣)) (ʃloop q)

    to-base : (x : BG∞) → ∥ x ≡ (pt , refl) ∥₁
    to-base (b , q) = PT.rec squash₁
      (λ a → J (λ b' a' → (q' : Path (ʃ BG) ∣ b' ∣ ∣ pt ∣) → ∥ Path BG∞ (b' , q') (pt , refl) ∥₁)
        to-base₀ (sym a) q)
      (conn b pt)

  BG∞-conn : Conn BG∞
  BG∞-conn = Conn-from (pt , refl) to-base

  -- **ʃg is connected**
  ʃg-conn : Conn (ʃ g)
  ʃg-conn = Conn-equiv' ʃg≃♭BG∞ (♭-Conn BG∞-conn)

------------------------------------------------------------------------
-- Non-vacuity: the loop-space hypothesis cannot be dropped

S¹-null : isNull S S¹
S¹-null = r♭→ S¹ isEquiv-εS¹

S¹-conn : Conn S¹
S¹-conn = Conn-from base (toPropElim (λ _ → squash₁) ∣ refl ∣₁)

ʃS¹≃S¹ : ʃ S¹ ≃ S¹
ʃS¹≃S¹ = invEquiv (isoToEquiv (iso ∣_∣ (rec S¹-null (λ x → x))
  (elim (λ _ → isNull≡ (isNull-Null S)) (λ _ → refl)) (λ _ → refl)))

-- the degree of a map S¹ → S¹, defined on classes
deg : ∥ (S¹ → S¹) ∥₂ → ℤ
deg = ST.rec isSetℤ (λ f → winding (basechange2⁻ (f base) (cong f loop)))

deg-id : deg ∣ (λ x → x) ∣₂ ≡ pos 1
deg-id = refl

deg-const : deg ∣ (λ _ → base) ∣₂ ≡ pos 0
deg-const = refl

-- **Z = S¹ meets every hypothesis of `circle-classes` but Conn (Ω Z), and the conclusion fails**
S¹-classes-nontrivial : ¬ (∣ (λ (x : S¹) → x) ∣₂ ≡ ∣ (λ _ → base) ∣₂)
S¹-classes-nontrivial p = snotz (injPos (sym deg-id ∙ cong deg p ∙ deg-const))

S¹-not-contr : ¬ isContr ∥ (S¹ → S¹) ∥₂
S¹-not-contr c = S¹-classes-nontrivial (isContr→isProp c _ _)
