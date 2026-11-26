{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Cor "The computed return path" at U(1) (Stage 17; card 127).

  P3: "Let n ∈ Spec(Ê_ω) be the charge extracted at a pass and Φ the semantic function. Then the
  class Φ(−n) = −Φ(n) ∈ π₂(ΠÊ_ω) is the return 2-cell of Theorem [Bidirectional Stability],
  computed rather than posited, and it satisfies Φ(n)+Φ(−n)=0 in π₂."

  Card 85 builds the obstruction 2-loop η̄ and the extracted 2-loop σ from a gauge
  transformation g, and proves the class equation [σ] = [η]_O (Step 2) and η̄ · σ⁻¹ = refl
  (Step 3). Card 86 gives Φ = πK 1 : ℤ ≅ π₂(K(ℤ,2)). Here the two are joined:
  • `return-path`  : the class of the return 2-cell σ⁻¹ is Φ(−n), n the charge of g;
  • `extracted-path` : the class of σ is Φ(n); by card 85's class equation it is the class of η̄;
  • `return-cancels` : Φ(n) · Φ(−n) = 1, as the composite of the two 2-cells of card 85.
-}
module SRFormal.ReturnPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; -_)
open import Cubical.Algebra.Group
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base

open import SRFormal.Suspension using (χ₂)
open import SRFormal.Bidirectional using ([σ] ; [η]O ; class-equation ; σ ; η̄ ; σ-class ; σ⁻¹-class ; bidirectional ; module Steps ; θ∙ ; class-θ)
open import SRFormal.ChargeWitness using (Φf)

module _ (g : S₊∙ 1 →∙ coHomK-ptd 1) where

  -- the charge extracted from g: the class of [σ] = [η]_O in H²(S²) ≅ ℤ
  charge : ℤ
  charge = Iso.fun (fst χ₂) ([σ] g)

  -- **the return 2-cell σ⁻¹ has class Φ(−n)**
  return-path : ∣ sym (σ g) ∣₂ ≡ Φf (- charge)
  return-path = sym (Iso.leftInv (fst Steps.Ψ) ∣ sym (σ g) ∣₂) ∙ cong Steps.Φf (σ⁻¹-class g)

  -- the extracted 2-cell σ has class Φ(n)
  extracted-path : ∣ σ g ∣₂ ≡ Φf charge
  extracted-path = sym (Iso.leftInv (fst Steps.Ψ) ∣ σ g ∣₂) ∙ cong Steps.Φf (σ-class g)

  -- **Φ(n) · Φ(−n) = 1, realized by the composite η̄ · σ⁻¹ = refl of card 85**
  return-cancels : ·π 1 ∣ η̄ g ∣₂ ∣ sym (σ g) ∣₂ ≡ 1π 2
  return-cancels = cong ∣_∣₂ (bidirectional g)

------------------------------------------------------------------------
-- P3 Cor "Resolution of the Witness Claim" at U(1) (card 131)

-- for the winding-n gauge transformation θ⁽ⁿ⁾: the extracted charge is n, its witness Φ(−n) is the
-- class of the return 2-cell, and it cancels the obstruction
witness : (n : ℤ)
  → (charge (θ∙ n) ≡ n)
  × (∣ sym (σ (θ∙ n)) ∣₂ ≡ Φf (- n))
  × (·π 1 ∣ η̄ (θ∙ n) ∣₂ ∣ sym (σ (θ∙ n)) ∣₂ ≡ 1π 2)
witness n = ch , return-path (θ∙ n) ∙ cong (λ m → Φf (- m)) ch , return-cancels (θ∙ n)
  where
  ch : charge (θ∙ n) ≡ n
  ch = cong (Iso.fun (fst χ₂)) (class-equation (θ∙ n)) ∙ class-θ n
