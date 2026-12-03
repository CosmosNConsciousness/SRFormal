{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 (text of 2 December): Φ(n) as the n-fold concatenation of the generating 2-loop; the k = 0
  case of Thm 4.6; and Lemma 3.1's "k ≥ 1 forces the group abelian".

  • Thm 4.9 / Thm 4.1: "which sends each charge value n ∈ ℤ to the n-fold concatenation of the
    generating 2-loop f₁, the degree-one pointed map S² → K(ℤ,2), a term whose class is that of
    the degree-n map; since Ω²K(ℤ,2) ≃ ℤ is discrete, the class determines the term:
    Φ(n) := f₁ⁿ". Here `f₁ = Φ-loop 1`, `f₁^ n` is the n-fold concatenation (inverse loops for
    n < 0), and `Φ-loop≡f₁^` : Φ-loop n ≡ f₁^ n. The class of f₁^ n is n (`f₁^-class`).
  • Thm 4.6 at k = 0: "Then Φ : E → π₁(K(E,1)) ≅ E is the identity of groups, and the composite of
    e with e⁻¹ is trivial", for any group E (`Φ₀`, `Φ₀-identity`, `Φ₀-cancel`).
  • Lemma 3.1: "The first delooping exists for any group, and further ones require it abelian, so
    k ≥ 1 forces the group abelian": a group isomorphic to π_{k+1} of a pointed type with k ≥ 1
    is abelian (Eckmann–Hilton; `deloop²→abelian`).
-}
module SRFormal.ChargeConcat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.EilenbergMacLane1
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base

open import SRFormal.Defect using (K₂ ; Id² ; isSetId²)
open import SRFormal.Delooping using (πK)
open import SRFormal.Witness using (module Witness)
open import SRFormal.DeloopingNonAbelian using (BE ; π₁BE)

------------------------------------------------------------------------
-- Φ(n) = f₁ⁿ at U(1)

private
  module W = Witness ℤGroup K₂ 1 (πK 1) isSetId²

-- the generating 2-loop, the degree-one pointed map S² → K(ℤ,2)
f₁ : Id²
f₁ = W.loopOf (pos 1)

-- the n-fold concatenation of f₁ (of its inverse for n < 0)
f₁^ : ℤ → Id²
f₁^ (pos zero) = refl
f₁^ (pos (suc n)) = f₁^ (pos n) ∙ f₁
f₁^ (negsuc zero) = sym f₁
f₁^ (negsuc (suc n)) = f₁^ (negsuc n) ∙ sym f₁

private
  loop0 : W.loopOf (pos 0) ≡ refl
  loop0 = lUnit l0 ∙ cong (_∙ l0) (sym (lCancel l0)) ∙ sym (assoc (sym l0) l0 l0)
        ∙ cong (sym l0 ∙_) (sym (W.loopOf-hom (pos 0) (pos 0))) ∙ lCancel l0
    where
    l0 = W.loopOf (pos 0)

-- **Φ(n) := f₁ⁿ**: the representing 2-loop of n is the n-fold concatenation of f₁
Φ-loop≡f₁^ : (n : ℤ) → W.loopOf n ≡ f₁^ n
Φ-loop≡f₁^ (pos zero) = loop0
Φ-loop≡f₁^ (pos (suc n)) = W.loopOf-hom (pos n) (pos 1) ∙ cong (_∙ f₁) (Φ-loop≡f₁^ (pos n))
Φ-loop≡f₁^ (negsuc zero) = W.loopOf-inv (pos 1)
Φ-loop≡f₁^ (negsuc (suc n)) =
  W.loopOf-hom (negsuc n) (negsuc 0) ∙ cong₂ _∙_ (Φ-loop≡f₁^ (negsuc n)) (W.loopOf-inv (pos 1))

-- the class of f₁ⁿ is n: "a term whose class is that of the degree-n map"
f₁^-class : (n : ℤ) → W.Ψf ∣ f₁^ n ∣₂ ≡ n
f₁^-class n = cong (λ p → W.Ψf ∣ p ∣₂) (sym (Φ-loop≡f₁^ n)) ∙ W.loopOf-has-class n

-- "the class determines the term": Ω²K(ℤ,2) is a set, so two 2-loops with the same class agree
class-determines-term : (p q : Id²) → W.Ψf ∣ p ∣₂ ≡ W.Ψf ∣ q ∣₂ → p ≡ q
class-determines-term p q h =
  cong (ST.rec isSetId² (λ x → x))
    (sym (Iso.leftInv (fst W.Ψ) ∣ p ∣₂) ∙ cong (Iso.inv (fst W.Ψ)) h ∙ Iso.leftInv (fst W.Ψ) ∣ q ∣₂)

------------------------------------------------------------------------
-- Thm 4.6 at k = 0, for any group E

module _ {ℓ : Level} (E : Group ℓ) where
  private
    module E = GroupStr (snd E)
    module W₀ = Witness E (BE E) 0 (π₁BE E) (emsquash _ _)

  -- Φ : E → π₁(K(E,1))
  Φ₀ : GroupIso E (πGr 0 (BE E))
  Φ₀ = π₁BE E

  -- composed with π₁(K(E,1)) ≅ E, Φ is the identity of groups
  Φ₀-identity : (e : fst E) → W₀.Ψf (W₀.Φf e) ≡ e
  Φ₀-identity e = Iso.leftInv (fst Φ₀) e

  -- the extracted datum is a based loop in K(E,1): emloop e
  Φ₀-loop : (e : fst E) → W₀.loopOf e ≡ emloop e
  Φ₀-loop e = refl

  -- the composite of e with e⁻¹ is trivial
  Φ₀-cancel : (e : fst E) → emloop e ∙ emloop (E.inv e) ≡ refl
  Φ₀-cancel e = W₀.loopOf-cancel e

------------------------------------------------------------------------
-- Lemma 3.1: k ≥ 1 forces the group abelian (Eckmann–Hilton)

deloop²→abelian : {ℓ : Level} (G : Group ℓ) (Y : Pointed ℓ) (k : ℕ)
  → GroupIso G (πGr (suc k) Y)
  → (g h : fst G) → GroupStr._·_ (snd G) g h ≡ GroupStr._·_ (snd G) h g
deloop²→abelian G Y k φ g h =
  sym (Iso.leftInv (fst φ) _)
  ∙ cong (Iso.inv (fst φ)) (IsGroupHom.pres· (snd φ) g h ∙ π-comm k (Iso.fun (fst φ) g) (Iso.fun (fst φ) h)
      ∙ sym (IsGroupHom.pres· (snd φ) h g))
  ∙ Iso.leftInv (fst φ) _
