{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Real projective 3-space is connected and not simply connected (Step 10a (a); card 176).

  agda/cubical's `RP n` (Buchholtz–Rijke, "The real projective spaces in homotopy type theory",
  LICS 2017) comes with its double cover cov⁻¹ n : RP n → 2-element types, whose total space is
  the sphere S n (`TotalCov≃Sn`).
  • `RP3-conn`: RP 3 is connected (the sphere S 3 is, and every fibre of the cover is inhabited).
  • **`RP3-π₁-nontrivial`**: for every x : RP 3, π₁(RP 3, x) is not trivial. The two points of the
    fibre over x are joined by a path in the total space S 3; its image is a loop at x whose
    transport in the cover swaps them, so it is not merely refl.
  This is the input for SO(3) ≅ ℝP³ (card 176): SO(3) is not simply connected.
-}
module SRFormal.RP3 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool ; true ; false ; true≢false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.NatMinusOne using (ℕ₋₁ ; ℕ→ℕ₋₁)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; PathIdTrunc₀Iso)
open import Cubical.HITs.Susp using (Susp ; north ; south ; merid)
open import Cubical.HITs.Sn using (S)
open import Cubical.HITs.RPn using (RP ; cov⁻¹ ; TotalCov≃Sn)

open import SRFormal.EMRecognition using (Conn)

-- a suspension of an inhabited type is connected
private
  toN : {X : Type} (x₀ : X) (y : Susp X) → ∥ north ≡ y ∥₁
  toN x₀ north = ∣ refl ∣₁
  toN x₀ south = ∣ merid x₀ ∣₁
  toN x₀ (merid a i) = isProp→PathP (λ i → squash₁ {A = north ≡ merid a i}) ∣ refl ∣₁ ∣ merid x₀ ∣₁ i

Susp-conn : {X : Type} → X → Conn (Susp X)
Susp-conn x₀ y z = PT.rec2 squash₁ (λ p q → ∣ sym p ∙ q ∣₁) (toN x₀ y) (toN x₀ z)

private
  n3 : ℕ₋₁
  n3 = ℕ→ℕ₋₁ 3

  Fib : RP n3 → Type
  Fib x = fst (cov⁻¹ n3 x)

  Tot : Type
  Tot = Σ (RP n3) Fib

  S3-conn : Conn (S n3)
  S3-conn = Susp-conn north

  Tot-conn : Conn Tot
  Tot-conn a b = PT.map (λ p → sym (retEq e a) ∙∙ cong (invEq e) p ∙∙ retEq e b)
    (S3-conn (equivFun e a) (equivFun e b))
    where
    e : Tot ≃ S n3
    e = TotalCov≃Sn n3

  -- every fibre of the double cover is merely inhabited
  fib-inh : (x : RP n3) → ∥ Fib x ∥₁
  fib-inh x = PT.map (λ e → invEq e true) (snd (cov⁻¹ n3 x))

-- **RP 3 is connected**
RP3-conn : Conn (RP n3)
RP3-conn x y = PT.rec2 squash₁ (λ a b → PT.map (cong fst) (Tot-conn (x , a) (y , b)))
  (fib-inh x) (fib-inh y)

-- **π₁(RP 3) is not trivial, at every base point**
RP3-π₁-nontrivial : (x : RP n3) → ¬ isContr ∥ x ≡ x ∥₂
RP3-π₁-nontrivial x c = PT.rec ⊥.isProp⊥ go (snd (cov⁻¹ n3 x))
  where
  go : Fib x ≃ Bool → ⊥
  go e = PT.rec ⊥.isProp⊥ step (Tot-conn (x , a) (x , a'))
    where
    a a' : Fib x
    a = invEq e true
    a' = invEq e false

    step : (x , a) ≡ (x , a') → ⊥
    step q = PT.rec ⊥.isProp⊥ (λ r → true≢false (sym (secEq e true) ∙ cong (equivFun e) (aa' r) ∙ secEq e false))
      (Iso.fun PathIdTrunc₀Iso (isContr→isProp c ∣ ℓ ∣₂ ∣ refl ∣₂))
      where
      ℓ : x ≡ x
      ℓ = cong fst q

      tr : subst Fib ℓ a ≡ a'
      tr = fromPathP (cong snd q)

      aa' : ℓ ≡ refl → a ≡ a'
      aa' r = sym (substRefl {B = Fib} {x = x} a) ∙ cong (λ m → subst Fib m a) (sym r) ∙ tr
