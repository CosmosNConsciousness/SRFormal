{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P1 §4.1: ΩS¹ ≃ ℤ by encode–decode through the universal cover, in the paper's reading.

  • the universal cover is the ℤ-fibred family `helix : S¹ → Type` (the library's model of the
    cover; the real line ℝ → U(1) of the paper is not available in Cubical Agda);
  • decode n is the n-fold loop loopⁿ (`intLoop`: loop composed n times, or sym loop |n| times);
  • encode transports along the cover and reads off the winding (`winding = encode base`);
  • encode ∘ decode = id is P1 Thm "Analysis retracts Synthesis" (A ∘ S_h = id) at U(1):
    Synthesis builds the winding-n loop, Analysis reads the winding back.
-}
module SRFormal.Circle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc ; _+_ ; sucℤ ; predℤ ; sucPred ; predSuc ; isSetℤ)
open import Cubical.HITs.S1

-- the universal cover: a family of types over S¹ with fibre ℤ, the loop acting by successor
cover : S¹ → Type
cover = helix

cover-fibre : cover base ≡ ℤ
cover-fibre = refl

cover-loop : (n : ℤ) → transport (cong cover loop) n ≡ sucℤ n
cover-loop n = uaβ (sucℤ , isoToIsEquiv (iso sucℤ predℤ sucPred predSuc)) n

-- decode: n ↦ loopⁿ
decode-ℤ : ℤ → ΩS¹
decode-ℤ = intLoop

decode-zero : decode-ℤ (pos zero) ≡ refl
decode-zero = refl

decode-pos : (n : ℕ) → decode-ℤ (pos (suc n)) ≡ decode-ℤ (pos n) ∙ loop
decode-pos n = refl

decode-neg : (n : ℕ) → decode-ℤ (negsuc (suc n)) ≡ decode-ℤ (negsuc n) ∙ sym loop
decode-neg n = refl

decode-negsuc-zero : decode-ℤ (negsuc zero) ≡ sym loop
decode-negsuc-zero = refl

-- encode: transport the base point of the fibre along the loop, i.e. read the winding
encode-ℤ : ΩS¹ → ℤ
encode-ℤ = winding

encode-is-transport : (p : ΩS¹) → encode-ℤ p ≡ transport (cong cover p) (pos zero)
encode-is-transport p = refl

-- encode ∘ decode = id  (P1 Thm unit, A ∘ S_h = id, at U(1))
encode-decode : (n : ℤ) → encode-ℤ (decode-ℤ n) ≡ n
encode-decode = windingℤLoop

-- decode ∘ encode = id
decode-encode : (p : ΩS¹) → decode-ℤ (encode-ℤ p) ≡ p
decode-encode = decodeEncode base

-- ΩS¹ ≃ ℤ
ΩS¹≃ℤ : ΩS¹ ≃ ℤ
ΩS¹≃ℤ = isoToEquiv (iso encode-ℤ decode-ℤ encode-decode decode-encode)

-- the identification is a group isomorphism: composition of loops is addition of windings
decode-hom : (a b : ℤ) → decode-ℤ a ∙ decode-ℤ b ≡ decode-ℤ (a + b)
decode-hom = intLoop-hom

encode-hom : (p q : ΩS¹) → encode-ℤ (p ∙ q) ≡ encode-ℤ p + encode-ℤ q
encode-hom = winding-hom

------------------------------------------------------------------------
-- The total space of the cover is contractible: the homotopy content of "ℝ → U(1) is the
-- universal cover". The contractible total space Σ S¹ helix stands in for ℝ.

isSetCover : (x : S¹) → isSet (cover x)
isSetCover = toPropElim (λ _ → isPropIsSet) isSetℤ

-- encode–decode over every point of S¹, not only at the base point
encodeDecode : (x : S¹) (y : cover x) → encode x (decode x y) ≡ y
encodeDecode = toPropElim (λ x → isPropΠ λ y → isSetCover x _ _) windingℤLoop

-- the fibrewise equivalence (base ≡ x) ≃ cover x
pathsFrom-base≃cover : (x : S¹) → (base ≡ x) ≃ cover x
pathsFrom-base≃cover x = isoToEquiv (iso (encode x) (decode x) (encodeDecode x) (decodeEncode x))

-- the total space Σ S¹ cover is contractible (it is equivalent to the singleton of base)
isContrTotalCover : isContr (Σ S¹ cover)
isContrTotalCover =
  isOfHLevelRespectEquiv 0 (Σ-cong-equiv-snd pathsFrom-base≃cover) (isContrSingl base)
