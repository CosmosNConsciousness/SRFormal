{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Ê_U(1) as a spectrum, and eq. (u1-shape) ΠÊ_ω ≃ Σ²Hℤ as spectra (Step 3, L-S; card 163).

  P1 eq. (u1-shape): "ΠÊ_ω ≃ Σ²Hℤ", with Ω^∞Ê_ω ≃ BU(1)_conn (P1 §3.2: "for … Ω^∞Ê_ω ≃
  BU(1)_conn"). Cards 106 and 108 proved the unstable form ʃBU(1)_conn ≃∙ K(ℤ,2).

  • `Ê`: the spectrum with levels Y(n+1) of card 116 (Y k = fib(K(U(1),k) → K(Λ¹,k)), Y 1 ≃
    BU(1)_conn, ΩY(k+2) ≃ Y(k+1)); `Ê-Ω∞`: its level 0 is BU(1)_conn.
  • `ΠÊ = ʃSp Ê`: ʃ levelwise (card 161), the levels Y(n+2) being connected.
  • `ΠÊ≃Σ²Hℤ : SpEquiv Σ²Hℤ ΠÊ`: levelwise pointed equivalences K(ℤ, n+2) ≃∙ ʃY(n+1), whose squares
    with the structure maps commute. Level 0 is card 108; level n+1 is the delooping of level n,
    built by card 96's construction F, which is an equivalence because ʃY(n+2) is connected and its
    loop map is the previous level.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit ; doubleCompPath-elim)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.EilenbergMacLane1 using (embase)
open import Cubical.HITs.Nullification using (∣_∣ ; nullPreservesEquiv ; elim ; isNull)
open import Cubical.HITs.Nullification.Base using (Null)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Foundations.Equiv.PathSplit using (fromIsEquiv)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn ; F ; cong-F ; F-Ω ; connected-ΩEquiv→Equiv)
open import SRFormal.Spectra

module SRFormal.Cohesion.EhatU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (Y ; y₀ ; ΩY ; Y-conn ; Y₁≃BU1conn)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (BU1conn ; ʃBU1conn≃∙K₂)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.StableLayer J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃSp ; ʃlvl ; ♭ℕ)
open import SRFormal.Cohesion.FibreGroups using (rebase)
import SRFormal.Cohesion.Hexagon

------------------------------------------------------------------------
-- Ê_U(1)

-- **the spectrum Ê_U(1)**: levels Y(n+1), structure maps ΩY (re-based to be pointed)
Ê : ΩSpectrum
space Ê n = Y (suc n) , y₀ (suc n)
σ Ê n = rebase (y₀ (suc n)) (ΩY n)

-- Ω^∞Ê ≃ BU(1)_conn
Ê-Ω∞ : typ (space Ê 0) ≃ BU1conn
Ê-Ω∞ = Y₁≃BU1conn

Ê-conn : (@♭ m : ℕ) → Conn (typ (space Ê (suc m)))
Ê-conn m = Y-conn m

-- **ΠÊ_U(1)**
ΠÊ : ΩSpectrum
ΠÊ = ʃSp Ê Ê-conn

------------------------------------------------------------------------
-- Small lemmas

private
  -- propositions are ʃ-modal (the line is inhabited)
  isNullProp : {P : Type} → isProp P → isNull S P
  isNullProp pP _ = fromIsEquiv _ (isoToIsEquiv
    (iso _ (λ f → f (CommRingStr.0r (snd Rring))) (λ f → funExt λ r → pP _ _) (λ _ → refl)))

  -- ʃ preserves connectedness
  ʃ-Conn : {A : Type} → Conn A → Conn (ʃ A)
  ʃ-Conn {A} c = elim (λ _ → isNullΠ λ _ → isNullProp squash₁)
    (λ a → elim (λ _ → isNullProp squash₁) (λ b → PT.map (cong ∣_∣) (c a b)))
    where open import Cubical.HITs.Nullification using (isNullΠ)

  -- a connected type whose loop space is (n+1)-truncated is (n+2)-truncated
  conn-lvl : {X : Type} (x₀ : X) → Conn X → (n : ℕ) → isOfHLevel (suc n) (x₀ ≡ x₀) → isOfHLevel (2 + n) X
  conn-lvl x₀ c n h = isOfHLevelΩ→isOfHLevel n λ x →
    PT.rec (isPropIsOfHLevel (suc n)) (λ p → J (λ x _ → isOfHLevel (suc n) (x ≡ x)) h p) (c x₀ x)

  ∙∙refl : {A : Type} {a b : A} (p : a ≡ b) → refl ∙∙ p ∙∙ refl ≡ p
  ∙∙refl p = doubleCompPath-elim refl p refl ∙ sym (rUnit _) ∙ sym (lUnit p)

-- the levels of ΠÊ above 0 are connected
ΠÊ-conn : (n : ℕ) → Conn (typ (space ΠÊ (suc n)))
ΠÊ-conn n = ♭-ind (λ c → Conn (typ (ʃlvl Ê (♭-map suc c)))) (λ m → ʃ-Conn (Y-conn m)) (♭ℕ n)

------------------------------------------------------------------------
-- **eq. (u1-shape): ΠÊ ≃ Σ²Hℤ, as spectra**

private
  e₀ : EM∙ ℤAbGroup 2 ≃∙ space ΠÊ 0
  e₀ = compEquiv∙ ʃBU1conn≃∙K₂
    (nullPreservesEquiv S (invEquiv Y₁≃BU1conn) , cong ∣_∣ (ΣPathP (refl , sym (lUnit refl))))

  -- level n+1 deloops level n
  e : (n : ℕ) → EM∙ ℤAbGroup (suc (suc n)) ≃∙ space ΠÊ n
  εl : (n : ℕ) → EM∙ ℤAbGroup (suc (suc n)) ≃∙ Ω (space ΠÊ (suc n))
  εl n = compEquiv∙ (e n) (σ ΠÊ n)

  X : ℕ → Pointed ℓ-zero
  X n = space ΠÊ (suc n)

  h : (n : ℕ) → isOfHLevel (4 + suc n) (typ (X n))
  h n = conn-lvl (pt (X n)) (ΠÊ-conn n) (3 + n)
    (isOfHLevelRespectEquiv (4 + n) (fst (εl n)) (hLevelEM ℤAbGroup (suc (suc n))))

  e zero = e₀
  e (suc n) = (F ℤAbGroup (suc n) (X n) (h n) (εl n)
    , connected-ΩEquiv→Equiv (F ℤAbGroup (suc n) (X n) (h n) (εl n)) (0ₖ (suc (suc (suc n))))
        (isConnected→Conn (suc (suc n)) (isConnectedEM (suc (suc (suc n)))))
        (ΠÊ-conn n) (F-Ω ℤAbGroup (suc n) (X n) (h n) (εl n)))
    , refl

ΠÊ≃Σ²Hℤ : SpEquiv Σ²Hℤ ΠÊ
SpEquiv.e ΠÊ≃Σ²Hℤ = e
SpEquiv.square ΠÊ≃Σ²Hℤ n x = ∙∙refl _ ∙ cong-F ℤAbGroup (suc n) (X n) (h n) (εl n) x

------------------------------------------------------------------------
-- The stable hexagon of Ê_U(1), levelwise: card 110's hexagon of each crisp level Y(n+2), whose
-- G is Ω Y(n+2) ≃ Y(n+1), the level below; card 115 (Deloop) relates consecutive levels

module LevelHexagon (@♭ n : ℕ) =
  SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← (Y (suc (suc n))) (y₀ (suc (suc n))) (Y-conn n)

level-G : (@♭ n : ℕ) → LevelHexagon.G n ≃ typ (space Ê n)
level-G n = invEquiv (fst (σ Ê n))
