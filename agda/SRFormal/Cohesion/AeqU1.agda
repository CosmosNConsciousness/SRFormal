{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Stage 6's `A_eq` at U(1) (Stage 16; card 120). Lean card 62 takes, as P1 Rem "Why A is the shape
  unit", the hypothesis A O = reg (flatOut O) on flat classes O (θ O = 0).

  ClassSequences proves it for any crisp hexagon once (−)♭ : ♭G → G is injective on classes
  (`A-eq`). At U(1), card 116's hexagon has G = Ω³Y₄ ≃ BU(1)_conn, and card 118 proves that
  (−)♭ is an embedding on BU(1)_conn (`ε-inj₂`). It transfers along the crisp equivalence
  (`ε-inj-transfer`).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
import SRFormal.Cohesion.ClassSequences
import SRFormal.Cohesion.Hexagon

module SRFormal.Cohesion.AeqU1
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

open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (Ω²Y₄ ; Ω³Y₄ ; Ω³Y₄≃BU1conn ; connΩ²₄)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn)
open import SRFormal.Cohesion.FlatHolonomyJ J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (ε-inj₂)

module CS = SRFormal.Cohesion.ClassSequences J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← Ω²Y₄ refl connΩ²₄
module H = SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← Ω²Y₄ refl connΩ²₄

-- injectivity of (−)♭ on classes transfers along a crisp equivalence
ε-inj-transfer : {@♭ A B : Type} (@♭ e : A ≃ B) {X : Type}
  → ((k k' : X → ♭ B) → Path ∥ (X → B) ∥₂ ∣ (λ x → ε (k x)) ∣₂ ∣ (λ x → ε (k' x)) ∣₂ → Path ∥ (X → ♭ B) ∥₂ ∣ k ∣₂ ∣ k' ∣₂)
  → (u u' : ∥ (X → ♭ A) ∥₂)
  → ST.map {A = X → ♭ A} {B = X → A} (λ k x → ε (k x)) u ≡ ST.map {A = X → ♭ A} {B = X → A} (λ k x → ε (k x)) u' → u ≡ u'
ε-inj-transfer {A} {B} e {X} injB = ST.elim2
  {C = λ u u' → ST.map {A = X → ♭ A} {B = X → A} (λ k x → ε (k x)) u ≡ ST.map {A = X → ♭ A} {B = X → A} (λ k x → ε (k x)) u' → u ≡ u'}
  (λ _ _ → isSetΠ λ _ → isProp→isSet (squash₂ _ _)) go
  where
  E : ♭ A ≃ ♭ B
  E = ♭-equiv' e
    where
    open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp renaming (♭-equiv to ♭-equiv')

  push : (k : X → ♭ A) → Path ∥ (X → B) ∥₂ ∣ (λ x → equivFun e (ε (k x))) ∣₂ ∣ (λ x → ε (equivFun E (k x))) ∣₂
  push k = cong ∣_∣₂ (funExt λ x → sym (ε-natural (equivFun e) (k x)))

  back : (k : X → ♭ A) → Path ∥ (X → ♭ A) ∥₂ (ST.map (λ (m : X → ♭ B) x → invEq E (m x)) ∣ (λ x → equivFun E (k x)) ∣₂) ∣ k ∣₂
  back k = cong ∣_∣₂ (funExt λ x → retEq E (k x))

  go : (k k' : X → ♭ A) → Path ∥ (X → A) ∥₂ ∣ (λ x → ε (k x)) ∣₂ ∣ (λ x → ε (k' x)) ∣₂ → Path ∥ (X → ♭ A) ∥₂ ∣ k ∣₂ ∣ k' ∣₂
  go k k' q = sym (back k)
    ∙ cong (ST.map (λ (m : X → ♭ B) x → invEq E (m x)))
        (injB (λ x → equivFun E (k x)) (λ x → equivFun E (k' x))
          (sym (push k) ∙ cong (ST.map (λ (h : X → A) x → equivFun e (h x))) q ∙ push k'))
    ∙ back k'

module _ (X : Type) where

  -- (−)♭ is injective on classes for card 116's G = Ω³Y₄
  ε-inj-G : (u u' : ∥ (X → ♭ Ω³Y₄) ∥₂)
    → ST.map {A = X → ♭ Ω³Y₄} {B = X → Ω³Y₄} (λ k x → ε (k x)) u ≡ ST.map {A = X → ♭ Ω³Y₄} {B = X → Ω³Y₄} (λ k x → ε (k x)) u' → u ≡ u'
  ε-inj-G = ε-inj-transfer {A = Ω³Y₄} {B = BU1conn} Ω³Y₄≃BU1conn {X = X} (ε-inj₂ {X = X})

  -- **Stage 6's A_eq at U(1)**: on flat classes, A O = reg (flatOut O)
  A-eq-U1 : (O : CS.[_,_] X X Ω³Y₄) (p : CS.map₂ X H.θ O ≡ CS.0g X)
    → CS.map₂ X H.σG O ≡ CS.map₂ X H.σε (CS.flatOut X ε-inj-G O p)
  A-eq-U1 O p = CS.A-eq X ε-inj-G O p
