{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Thm 4.6 in every degree k ≥ 1: [η]_O is the charge, through the Postnikov map
  (round of 9 December; card 203).

  P3 Thm 4.6: "Let [η]_O be the tautological class of K(E,k+1) evaluated on the state; by the
  naturality argument of Step 2 of Theorem 3.5, applied to the k-fold suspension and to the map
  G → K(E,k) that the Postnikov stage supplies, its class is that of the extracted charge."

  Data: E abelian, k = n + 1 ≥ 1, G pointed and (k−1)-connected, e : πₖG ≅ E.
  • `τ`: the Postnikov stage τ_{≤k}G ≃∙ K(E,k) (P1's halting form, card 99);
  • `pmap`: the Postnikov map G →∙ K(E,k), x ↦ τ⁻¹|x|;
  • the state of a charge g : Sᵏ →∙ G is σ ∘ Σ(pmap ∘ g) : Sᵏ⁺¹ = ΣSᵏ → ΣK(E,k) → K(E,k+1), and
    `ηO g` is its class in H^{k+1}(S^{k+1}; E) (the tautological class of K(E,k+1) pulled back
    along the state);
  • `χ`: the charge read through the Postnikov map, πₖG → Hᵏ(Sᵏ;E) ≅ E, g ↦ [pmap ∘ g];
    **`χ` is a bijection** (`χ≃`): postcomposition with |−| : G → τ_{≤k}G is a bijection on πₖ
    (|−| is (k+2)-connected), and with τ⁻¹ an equivalence. (Not compared here: the sphere group
    structure of πₖ with the pointwise one of Hᵏ, so χ is stated as a bijection, not a group map;
    card 93 gives the group structure of the charge);
  • **`ηO-is-charge`**: under H^{k+1}(S^{k+1};E) ≅ E (agda/cubical's `Hⁿ[Sⁿ,G]≅G`, itself built
    from the suspension isomorphism f ↦ σ ∘ Σf), [η]_O(g) is χ(g). This is the naturality step of
    Thm 3.5 Step 2 in degree k: the class of σ ∘ Σf is the class of f.
  For k = 1 and E = ℤ this is card 85's [η]_O with the Postnikov stage of S¹ ≃ K(ℤ,1).
-}
module SRFormal.ChargeGeneral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; _∸_)
open import Cubical.Data.Nat.Properties using (+∸)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂ ; isSetPathImplicit)
open import Cubical.HITs.Truncation.Properties using (setTruncTrunc2Iso)
open import Cubical.HITs.Truncation as Trunc using (hLevelTrunc ; hLevelTrunc∙ ; ∣_∣ₕ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω^→)
open import Cubical.Homotopy.Group.Base
  using (π' ; π'Gr ; πGr ; πHom ; π'∘∙fun ; π'∘∙Hom ; π'∘∙Hom' ; π'∘∙Hom'≡π'∘∙fun
       ; GroupHomπ≅π'PathP ; π'eqFun ; π'eqFunIsEquiv)
open import Cubical.Foundations.Pointed.Properties using (∘∙-assoc)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom ; coHomGr ; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
  using (HⁿSⁿ↑ ; Hⁿ[Sⁿ,G]≅G ; Hⁿ[Sⁿ,G]≅Hⁿ⁺¹[Sⁿ⁺¹,G])

open import SRFormal.EMCorollaries using (halting)

------------------------------------------------------------------------
-- Generic: the truncation map is connected, and a 2-connected map is a bijection on π₀

private
  ∣∣-conn : {A : Type} (m : ℕ) → isConnectedFun (suc m) (∣_∣ₕ {A = A} {n = suc m})
  ∣∣-conn {A} m = elim.isConnectedPrecompose (∣_∣ₕ {A = A} {n = suc m}) (suc m)
    λ P → (λ t → Trunc.elim (λ x → snd (P x)) t) , λ t → refl

  sMap-equiv : {A B : Type} (f : A → B) → isConnectedFun 2 f → isEquiv (ST.map f)
  sMap-equiv {A} {B} f c = subst isEquiv (funExt (ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)))
    (isoToIsEquiv (compIso setTruncTrunc2Iso (compIso (connectedTruncIso 2 f c) (invIso setTruncTrunc2Iso))))

-- (named, so that concrete instances are made by module application; see `EMMapsAll.Delooped`)
module Postnikov (E : AbGroup ℓ-zero) (n : ℕ) (G : Pointed ℓ-zero) (conn : isConnected (2 + n) (typ G))
         (e : GroupIso (πGr n G) (AbGroup→Group E)) where

  -- the Postnikov stage: τ_{≤k}G ≃∙ K(E,k), k = n + 1
  τ : EM∙ E (suc n) ≃∙ hLevelTrunc∙ (3 + n) G
  τ = halting E n G conn e

  ∣∣∙ : G →∙ hLevelTrunc∙ (3 + n) G
  ∣∣∙ = (λ x → ∣ x ∣ₕ) , refl

  -- **the Postnikov map G → K(E,k)**
  pmap : G →∙ EM∙ E (suc n)
  pmap = ≃∙map (invEquiv∙ τ) ∘∙ ∣∣∙

  ----------------------------------------------------------------------
  -- the charge read through the Postnikov map

  private
    Hk≃E : coHom (suc n) E (S₊ (suc n)) ≃ fst E
    Hk≃E = fst (Hⁿ[Sⁿ,G]≅G E n)

    forget : ∥ S₊∙ (suc n) →∙ EM∙ E (suc n) ∥₂ ≃ coHom (suc n) E (S₊ (suc n))
    forget = invEquiv (fst (coHom≅coHomRed n E (S₊∙ (suc n))))

  -- χ(g) = the class of pmap ∘ g in Hᵏ(Sᵏ;E) ≅ E
  χ : π' (suc n) G → fst E
  χ c = equivFun Hk≃E (equivFun forget (π'∘∙fun n pmap c))

  private
    -- postcomposition with |−| is a bijection on πₖ
    ∣∣-π : isEquiv (π'∘∙fun n ∣∣∙)
    ∣∣-π = subst isEquiv (π'∘∙Hom'≡π'∘∙fun n ∣∣∙)
      (snd (transport (λ i → Σ[ h ∈ GroupHomπ≅π'PathP G (hLevelTrunc∙ (3 + n) G) n i ] isEquiv (fst h))
        (πHom n ∣∣∙ , sMap-equiv _ Ωconn)))
      where
      Ωconn : isConnectedFun 2 (fst (Ω^→ (suc n) ∣∣∙))
      Ωconn = subst (λ m → isConnectedFun m (fst (Ω^→ (suc n) ∣∣∙))) (+∸ 2 n)
        (isConnectedΩ^→ (2 + n) (suc n) ∣∣∙ (∣∣-conn (2 + n)))

    split : π'∘∙fun n pmap ≡ π'eqFun n (invEquiv∙ τ) ∘ π'∘∙fun n ∣∣∙
    split = funExt (ST.elim (λ _ → isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc _ _ g))

    pmap-π : isEquiv (π'∘∙fun n pmap)
    pmap-π = subst isEquiv (sym split) (snd (compEquiv (_ , ∣∣-π) (_ , π'eqFunIsEquiv n (invEquiv∙ τ))))

  -- **χ is a bijection πₖG ≃ E**
  χ≃ : π' (suc n) G ≃ fst E
  χ≃ = compEquiv (_ , pmap-π) (compEquiv forget Hk≃E)

  χ≃-is-χ : equivFun χ≃ ≡ χ
  χ≃-is-χ = refl

  ----------------------------------------------------------------------
  -- [η]_O on the state of a charge

  -- the class of σ ∘ Σ(pmap ∘ g) : S^{k+1} → K(E,k+1)
  ηO : (S₊∙ (suc n) →∙ G) → coHom (suc (suc n)) E (S₊ (suc (suc n)))
  ηO g = HⁿSⁿ↑ E n ∣ fst pmap ∘ fst g ∣₂

  -- **Thm 4.6: the class of [η]_O is the extracted charge, read through the Postnikov map**
  ηO-is-charge : (g : S₊∙ (suc n) →∙ G)
    → equivFun (fst (Hⁿ[Sⁿ,G]≅G E (suc n))) (ηO g) ≡ χ ∣ g ∣₂
  ηO-is-charge g = cong (equivFun Hk≃E) (retEq (fst (Hⁿ[Sⁿ,G]≅Hⁿ⁺¹[Sⁿ⁺¹,G] E n)) ∣ fst pmap ∘ fst g ∣₂)

open Postnikov public
