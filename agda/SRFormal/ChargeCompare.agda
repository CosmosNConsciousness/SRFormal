{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Thm 4.6's Φ (card 207, through the Postnikov map) against card 100's Φ_G (card 213).

  Card 100's Φ_G takes any group iso e : πₖG ≅ E. Card 203's Postnikov stage is built from the
  same e (`halting`), and card 207's Φ reads the charge through the Postnikov map, χ. For a
  connected H-space G, (k−1)-connected, k = n + 1:
  • `u`: the automorphism χ ∘ (π′ₖ ≅ πₖ)⁻¹ ∘ e⁻¹ of E;
  • `Φ-twist`: Φ = πEM ∘ u ∘ e ∘ (π′ₖ ≅ πₖ); `Φ-G-based`: Φ_G = πEM ∘ e ∘ (π′ₖ ≅ πₖ) on a
    based charge;
  • `agree→u≡id`, `u≡id→agree`: Φ and Φ_G agree on every charge exactly when u = id;
  • `u-sign`: at E = ℤ, u = id or u = −id.
  Whether u = id is the comparison of two identifications πₖK(E,k) ≅ E (the library's
  Hᵏ(Sᵏ;E) ≅ E by suspension, used by χ; the iterated loop identification inside `halting`).
  It is not decided here.
-}
module SRFormal.ChargeCompare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; suc ; +-comm ; _+_)
import Cubical.Data.Sum
open Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Int using (ℤ) renaming (-_ to -ℤ_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (characℤ≅ℤ)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base

open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)
open import SRFormal.Delooping using (πEM)
open import SRFormal.ChargeWitnessHSpace using (free≅based ; Φ-G)
open import SRFormal.ChargeGeneralHom using (module PostnikovHom)
open import SRFormal.ChargeGeneral using (module Postnikov)

module _ (G : Pointed ℓ-zero) (hG : HSpace G) (E : AbGroup ℓ-zero) (n : ℕ)
  (conn : isConnected (2 + n) (typ G)) (e : GroupIso (πGr n G) (AbGroup→Group E)) where

  open PostnikovHom E n G conn e using (χ-GroupIso ; Φ-general)
  open Postnikov E n G conn e using (χ)

  private
    conn2 : isConnected 2 (typ G)
    conn2 = isConnectedSubtr 2 n (subst (λ m → isConnected m (typ G)) (+-comm 2 n) conn)

    conn' : (x : typ G) → ∥ pt G ≡ x ∥₁
    conn' = isConnected→Conn 0 conn2 (pt G)

    module E = AbGroupStr (snd E)

    πEMf : fst E → π (suc (suc n)) (EM∙ E (suc (suc n)))
    πEMf = Iso.fun (fst (πEM E (suc n)))

    π'≅π : Iso (π' (suc n) G) (π (suc n) G)
    π'≅π = fst (π'Gr≅πGr n G)

  -- **the twist**: the automorphism of E by which Thm 4.6's Φ (through the Postnikov map) differs
  -- from card 100's Φ_G with the same e
  u : GroupIso (AbGroup→Group E) (AbGroup→Group E)
  u = compGroupIso (invGroupIso e) (compGroupIso (invGroupIso (π'Gr≅πGr n G)) χ-GroupIso)

  -- card 100's Φ_G on (the free class of) a based charge g
  Φ-G-based : (g : S₊∙ (suc n) →∙ G)
    → Iso.fun (Φ-G G hG conn' E n e) ∣ fst g ∣₂ ≡ πEMf (Iso.fun (fst e) (Iso.fun π'≅π ∣ g ∣₂))
  Φ-G-based g = cong (λ c → πEMf (Iso.fun (fst e) (Iso.fun π'≅π c)))
    (Iso.leftInv (free≅based G hG conn' (S₊∙ (suc n))) ∣ g ∣₂)

  private
    uf : fst E → fst E
    uf = Iso.fun (fst u)

    uf≡ : (x : fst E) → uf x ≡ χ (Iso.inv π'≅π (Iso.inv (fst e) x))
    uf≡ x = refl

    Φf≡ : (c : π' (suc n) G) → Iso.fun (fst Φ-general) c ≡ πEMf (χ c)
    Φf≡ c = refl

    back : (c : π' (suc n) G) → χ (Iso.inv π'≅π (Iso.inv (fst e) (Iso.fun (fst e) (Iso.fun π'≅π c)))) ≡ χ c
    back c = cong (λ y → χ (Iso.inv π'≅π y)) (Iso.leftInv (fst e) (Iso.fun π'≅π c))
           ∙ cong χ (Iso.leftInv π'≅π c)

  -- **Thm 4.6's Φ is card 100's Φ_G followed by the twist u**
  Φ-twist : (c : π' (suc n) G)
    → Iso.fun (fst Φ-general) c ≡ πEMf (Iso.fun (fst u) (Iso.fun (fst e) (Iso.fun π'≅π c)))
  Φ-twist c = Φf≡ c ∙ cong πEMf (sym (back c))

  private
    inj : {a b : fst E} → πEMf a ≡ πEMf b → a ≡ b
    inj {a} {b} p = sym (Iso.leftInv (fst (πEM E (suc n))) a) ∙ cong (Iso.inv (fst (πEM E (suc n)))) p
                  ∙ Iso.leftInv (fst (πEM E (suc n))) b

    on-π' : ((g : S₊∙ (suc n) →∙ G) → Iso.fun (fst Φ-general) ∣ g ∣₂ ≡ Iso.fun (Φ-G G hG conn' E n e) ∣ fst g ∣₂)
      → (c : π' (suc n) G) → uf (Iso.fun (fst e) (Iso.fun π'≅π c)) ≡ Iso.fun (fst e) (Iso.fun π'≅π c)
    on-π' h = ST.elim (λ _ → isProp→isSet (E.is-set _ _))
      (λ g → inj (sym (Φ-twist ∣ g ∣₂) ∙ h g ∙ Φ-G-based g))

  -- **χ is card 100's Φ exactly when the twist u is the identity**
  agree→u≡id : ((g : S₊∙ (suc n) →∙ G) → Iso.fun (fst Φ-general) ∣ g ∣₂ ≡ Iso.fun (Φ-G G hG conn' E n e) ∣ fst g ∣₂)
    → (x : fst E) → uf x ≡ x
  agree→u≡id h x = subst (λ y → uf y ≡ y) r (on-π' h (Iso.inv π'≅π (Iso.inv (fst e) x)))
    where
    r : Iso.fun (fst e) (Iso.fun π'≅π (Iso.inv π'≅π (Iso.inv (fst e) x))) ≡ x
    r = cong (Iso.fun (fst e)) (Iso.rightInv π'≅π (Iso.inv (fst e) x)) ∙ Iso.rightInv (fst e) x

  u≡id→agree : ((x : fst E) → uf x ≡ x)
    → (g : S₊∙ (suc n) →∙ G) → Iso.fun (fst Φ-general) ∣ g ∣₂ ≡ Iso.fun (Φ-G G hG conn' E n e) ∣ fst g ∣₂
  u≡id→agree p g = Φ-twist ∣ g ∣₂ ∙ cong πEMf (p _) ∙ sym (Φ-G-based g)

-- **at E = ℤ the twist is ±1**: χ is card 100's Φ, or its negative
module _ (G : Pointed ℓ-zero) (hG : HSpace G) (n : ℕ)
  (conn : isConnected (2 + n) (typ G)) (e : GroupIso (πGr n G) (AbGroup→Group ℤAbGroup)) where

  private
    U : GroupEquiv ℤGroup ℤGroup
    U = GroupIso→GroupEquiv (u G hG ℤAbGroup n conn e)

  u-sign : ((x : ℤ) → Iso.fun (fst (u G hG ℤAbGroup n conn e)) x ≡ x)
         ⊎ ((x : ℤ) → Iso.fun (fst (u G hG ℤAbGroup n conn e)) x ≡ -ℤ x)
  u-sign = Cubical.Data.Sum.map (λ p x → cong (λ f → fst (fst f) x) p) (λ p x → cong (λ f → fst (fst f) x) p)
             (characℤ≅ℤ U)
