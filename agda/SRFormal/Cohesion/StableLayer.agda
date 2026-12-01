{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The stable layer: ♭ and ʃ on spectra, and P1 Def being-becoming (Step 3, L-S; cards 161, 162).

  P1 Def being-becoming: "Let Being_ω := Stab(𝓔_ω), and let Becoming_ω := {A ∈ Stab(𝓔_ω) | the
  counit ♭A → A is an equivalence}, so that Becoming_ω is the full subcategory of ♭-modal
  (equivalently, discrete) stable types … Being_ω(X) := 𝓔_ω(X, Ê_ω), Becoming_ω(X) :=
  𝓔_ω(X, ΠÊ_ω) … these are abelian groups". P1 §2.2, Convention: "We write Stab(𝓔_ω) and
  𝓔_ω(X,−) for Stab(𝓔_dSt) and 𝓔_dSt(Σ_{A_ω}X,−) with this level fixed."

  • `♭Sp`: ♭ of a crisp spectrum, levelwise, by [Sh] Thm 6.1 (♭ commutes with Ω on crisp points);
    `εSp`: its counit, levelwise.
  • `ʃSp`: ʃ of a crisp spectrum whose levels Eₙ₊₁ are connected, levelwise, by [My] Lemma 2.4.1
    (ʃ commutes with Ω on crisp connected types; `Deloop.Ωʃ`).
  • `Being`, `Becoming` (♭-modal crisp spectra), `Being-at`, `Becoming-at`, and their abelian groups
    of classes (`Spectra.classesAb`).
  Levels are indexed by ℕ, which is crisply discrete: a level n is first made crisp (`♭ℕ`).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Nullification using (∣_∣ ; nullPreservesEquiv)
open import Cubical.Homotopy.Loopspace using (Ω)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)
open import SRFormal.Spectra

module SRFormal.Cohesion.StableLayer
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.FlatPath J♭crisp using (flat-path ; con≡ ; con≡-refl)
open import SRFormal.Cohesion.Deloop J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← using (Ωʃ ; Ωʃ-σ ; ♭-equiv ; con≡-cong)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)

-- ℕ is crisply discrete: every level is a crisp one
♭ℕ : ℕ → ♭ ℕ
♭ℕ zero = con zero
♭ℕ (suc n) = ♭-map suc (♭ℕ n)

------------------------------------------------------------------------
-- ♭ on spectra

module _ (@♭ E : ΩSpectrum) where

  ♭lvl : ♭ ℕ → Pointed ℓ-zero
  ♭lvl = ♭-ind (λ _ → Pointed ℓ-zero) (λ m → ♭ (typ (space E m)) , con (pt (space E m)))

  private
    lvl = ♭lvl

    -- at a crisp level: ♭Eₘ ≃ ♭(ΩEₘ₊₁) ≃ Ω♭Eₘ₊₁
    σ♭ : (@♭ m : ℕ) → lvl (con m) ≃∙ Ω (lvl (con (suc m)))
    σ♭ m = compEquiv (♭-equiv (fst (σ E m)))
                     (isoToEquiv (invIso (flat-path (pt (space E (suc m))) (pt (space E (suc m))))))
         , con≡-cong (snd (σ E m)) ∙ con≡-refl _

    σ-at : (c : ♭ ℕ) → lvl c ≃∙ Ω (lvl (♭-map suc c))
    σ-at = ♭-ind (λ c → lvl c ≃∙ Ω (lvl (♭-map suc c))) σ♭

  -- **♭ of a crisp spectrum, levelwise**
  ♭Sp : ΩSpectrum
  space ♭Sp n = lvl (♭ℕ n)
  σ ♭Sp n = σ-at (♭ℕ n)

  private
    ε-at : (c : ♭ ℕ) → typ (lvl c) → typ (space E (ε c))
    ε-at = ♭-ind (λ c → typ (lvl c) → typ (space E (ε c))) (λ m → ε)

    ε♭ℕ : (n : ℕ) → ε (♭ℕ n) ≡ n
    ε♭ℕ zero = refl
    ε♭ℕ (suc n) = ε-natural suc (♭ℕ n) ∙ cong suc (ε♭ℕ n)

  -- its counit ♭E → E, levelwise
  εSp : (n : ℕ) → typ (space ♭Sp n) → typ (space E n)
  εSp n x = subst (λ k → typ (space E k)) (ε♭ℕ n) (ε-at (♭ℕ n) x)


------------------------------------------------------------------------
-- P1 Def being-becoming

-- **Being_ω := Stab(𝓔_ω)** (with P1's convention, Stab(𝓔_dSt)): the spectra
Being : Type₁
Being = ΩSpectrum

-- the counit ♭A → A is an equivalence, levelwise (at every crisp level)
isBecoming : (@♭ E : ΩSpectrum) → Type
isBecoming E = (@♭ m : ℕ) → isEquiv (ε {A = typ (space E m)})

-- **Becoming_ω := {A ∈ Stab | ♭A → A an equivalence}**: crisp spectra that are ♭-modal
Becoming : Type₁
Becoming = Σ[ E ∈ ♭ ΩSpectrum ] ♭-ind (λ _ → Type) (λ E → isBecoming E) E

-- non-vacuity: the zero spectrum is in Becoming
0Sp : ΩSpectrum
space 0Sp _ = Unit , tt
σ 0Sp _ = isoToEquiv (iso (λ _ → refl) (λ _ → tt) (λ p → refl) (λ _ → refl)) , refl

0Sp-becoming : isBecoming 0Sp
0Sp-becoming m = isoToIsEquiv (iso ε (λ _ → con tt) (λ _ → refl) (♭-ind _ (λ _ → refl)))

-- Being_ω(X) := 𝓔_ω(X, Ê_ω), Becoming_ω(X) := 𝓔_ω(X, ΠÊ_ω); their classes are abelian groups
Being-at Becoming-at : ΩSpectrum → Type → AbGroup ℓ-zero
Being-at E X = classesAb E X
Becoming-at ΠE X = classesAb ΠE X

------------------------------------------------------------------------
-- ʃ on spectra with connected levels

ʃlvl : (@♭ E : ΩSpectrum) → ♭ ℕ → Pointed ℓ-zero
ʃlvl E = ♭-ind (λ _ → Pointed ℓ-zero) (λ m → ʃ (typ (space E m)) , ∣ pt (space E m) ∣)

module _ (@♭ E : ΩSpectrum) (@♭ conn : (@♭ m : ℕ) → Conn (typ (space E (suc m)))) where

  private
    lvl = ʃlvl E

    -- ʃEₘ ≃ ʃ(ΩEₘ₊₁) ≃ ΩʃEₘ₊₁
    σʃ : (@♭ m : ℕ) → lvl (con m) ≃∙ Ω (lvl (con (suc m)))
    σʃ m = compEquiv (nullPreservesEquiv S (fst (σ E m))) (Ωʃ (pt (space E (suc m))) (conn m))
         , Ωʃ-σ (pt (space E (suc m))) (conn m) (fst (fst (σ E m)) (pt (space E m)))
           ∙ cong (cong ∣_∣) (snd (σ E m))

    σ-at : (c : ♭ ℕ) → lvl c ≃∙ Ω (lvl (♭-map suc c))
    σ-at = ♭-ind (λ c → lvl c ≃∙ Ω (lvl (♭-map suc c))) σʃ

  -- **ʃ of a crisp spectrum with connected levels, levelwise**
  ʃSp : ΩSpectrum
  space ʃSp n = lvl (♭ℕ n)
  σ ʃSp n = σ-at (♭ℕ n)

  -- at a crisp level, its space is ʃ of the level (definitionally at numerals)
  ʃSp-level : (@♭ m : ℕ) → typ (lvl (con m)) ≡ ʃ (typ (space E m))
  ʃSp-level m = refl
