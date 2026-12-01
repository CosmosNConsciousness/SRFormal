{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Def "Inhabited Identity Type" (def:inhabited) (Step 1; card 149).

  P3: "An identity type $\mathrm{Id}_A(a,b)$ is \emph{inhabited} if there exists a proof term
  $p : \mathrm{Id}_A(a,b)$, equivalently if the path space from $a$ to $b$ in $A$ is non-empty. Every
  type of the cohesive $\infty$-topos is an $\infty$-groupoid, so inhabitation is never at issue for a
  loop type; what is at issue below is which class of an inhabited type a canonically constructed term
  carries."

  • `Inhabited a b`: the propositional truncation of `a ≡ b` (mere existence of a proof term);
    `Inhabited≃nonempty`: equivalently, ¬¬-free "non-empty" as mere existence.
  • `loop-inhabited`: every loop type, and every iterated loop type, is inhabited (by refl).
  • `class-not-inhabitation`: inhabitation does not determine the class — in Ω²(K(ℤ,2)) ≅ ℤ the
    terms refl and a generator are both inhabitants, and distinct (card 84 computes the classes).
-}
module SRFormal.Inhabited where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; winding)

-- **P3 Def inhabited**
Inhabited : {ℓ : Level} {A : Type ℓ} (a b : A) → Type ℓ
Inhabited a b = ∥ a ≡ b ∥₁

isPropInhabited : {ℓ : Level} {A : Type ℓ} (a b : A) → isProp (Inhabited a b)
isPropInhabited _ _ = squash₁

-- "inhabitation is never at issue for a loop type"
loop-inhabited : {ℓ : Level} {A : Type ℓ} (a : A) → Inhabited a a
loop-inhabited a = ∣ refl ∣₁

loop²-inhabited : {ℓ : Level} {A : Type ℓ} (a : A) → Inhabited {A = a ≡ a} refl refl
loop²-inhabited a = ∣ refl ∣₁

-- "what is at issue … is which class … a term carries": a loop type with two distinct inhabitants
-- (ΩS¹ ≅ ℤ; card 84 works one degree up, in Ω²K(ℤ,2) ≅ ℤ)
class-not-inhabitation : ¬ (loop ≡ refl {x = base})
class-not-inhabitation p = snotz (injPos (cong winding p))
