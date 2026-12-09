{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Thm 4.6 in every degree k ≥ 1: the charge identification is an isomorphism of groups
  (item 2 of the round after the paper pass of 9 December; card 207).

  P3 Thm 4.6: "Φ : Charge ≃ π_k(G) ≃ E → π_{k+1}(K(E,k+1)) ≃ E … and it is an isomorphism of
  groups"; proof: "both are isomorphisms of groups, as is the identification of the charge with
  π_k(G), so Φ is one too."

  Card 203 proved χ : πₖG → E (the charge read through the Postnikov map, g ↦ [pmap ∘ g] ∈
  Hᵏ(Sᵏ;E) ≅ E) a bijection. Here it is a group homomorphism for the sphere group structure on
  πₖG, hence a group isomorphism:
  • `EM-HSpace`, `EM-conn`: K(E,k) is a connected H-space under +ₖ;
  • `forget`: based classes Sᵏ →∙ K(E,k) → free classes Hᵏ(Sᵏ;E) is card 100's χ⁻¹ after
    π'ₖ ≅ πₖ (`forget≡`), so it is a group hom from the sphere group law to the pointwise sum
    (Eckmann–Hilton, card 100);
  • `χ-hom`, `χ-GroupIso`: χ = Hᵏ(Sᵏ;E) ≅ E ∘ forget ∘ π'ₖ(pmap) is a composite of group homs;
  • `Φ-general`: Thm 4.6's Φ, Charge = πₖG ≅ E ≅ π_{k+1}K(E,k+1), a group iso, and its value
    on a charge is the class of [η]_O's E-value delooped (`Φ-general-ηO`).
-}
module SRFormal.ChargeGeneralHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂ ; isSetPathImplicit)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ ; EM→Prop)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_ ; lUnitₖ ; rUnitₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom ; coHomGr)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)

open import SRFormal.ChargeGeneral using (module Postnikov)
import SRFormal.ChargeGroupAll as CG
open import SRFormal.Delooping using (πEM)

------------------------------------------------------------------------
-- K(E,k) is a connected H-space under +ₖ

module _ (E : AbGroup ℓ-zero) where

  EM-HSpace : (n : ℕ) → HSpace (EM∙ E (suc n))
  HSpace.μ (EM-HSpace n) = _+ₖ_ {G = E} {n = suc n}
  HSpace.μₗ (EM-HSpace n) = lUnitₖ {G = E} (suc n)
  HSpace.μᵣ (EM-HSpace n) = rUnitₖ {G = E} (suc n)
  HSpace.μₗᵣ (EM-HSpace zero) = refl
  HSpace.μₗᵣ (EM-HSpace (suc n)) = refl

  EM-conn : (n : ℕ) (x : EM E (suc n)) → ∥ 0ₖ (suc n) ≡ x ∥₁
  EM-conn n = EM→Prop E n (λ _ → squash₁) ∣ refl ∣₁

  -- card 100's χ for K(E,k): free classes Hᵏ(Sᵏ;E) with +ₕ ≅ πₖ K(E,k), a group iso
  χK : (n : ℕ) → GroupIso (AbGroup→Group (coHomGr (suc n) E (S₊ (suc n)))) (πGr n (EM∙ E (suc n)))
  fst (χK n) = CG.χ (EM∙ E (suc n)) (EM-HSpace n) (EM-conn n) n
  snd (χK n) = makeIsGroupHom (CG.χ-hom (EM∙ E (suc n)) (EM-HSpace n) (EM-conn n) n)

  -- forgetting the base point, from the sphere group law to the pointwise sum
  forgetHom : (n : ℕ) → GroupHom (π'Gr n (EM∙ E (suc n))) (AbGroup→Group (coHomGr (suc n) E (S₊ (suc n))))
  forgetHom n = compGroupHom (GroupIso→GroupHom (π'Gr≅πGr n (EM∙ E (suc n))))
                             (GroupIso→GroupHom (invGroupIso (χK n)))

  forget≡ : (n : ℕ) (x : π' (suc n) (EM∙ E (suc n))) → fst (forgetHom n) x ≡ ST.map fst x
  forget≡ n = ST.elim (λ _ → isSetPathImplicit) λ F →
      cong (Iso.inv (fst (χK n))) (sym (CG.χ-based (EM∙ E (suc n)) (EM-HSpace n) (EM-conn n) n F))
    ∙ Iso.leftInv (fst (χK n)) ∣ fst F ∣₂

------------------------------------------------------------------------
-- χ is a group homomorphism, for every k = n + 1 ≥ 1

module PostnikovHom (E : AbGroup ℓ-zero) (n : ℕ) (G : Pointed ℓ-zero) (conn : isConnected (2 + n) (typ G))
         (e : GroupIso (πGr n G) (AbGroup→Group E)) where

  open Postnikov E n G conn e

  -- χ as a composite of group homomorphisms
  χHom : GroupHom (π'Gr n G) (AbGroup→Group E)
  χHom = compGroupHom (π'∘∙Hom n pmap)
           (compGroupHom (forgetHom E n) (GroupEquiv→GroupHom (Hⁿ[Sⁿ,G]≅G E n)))

  χHom≡χ : (c : π' (suc n) G) → fst χHom c ≡ χ c
  χHom≡χ c = cong (equivFun (fst (Hⁿ[Sⁿ,G]≅G E n))) (forget≡ E n (π'∘∙fun n pmap c))

  -- **χ is a group homomorphism** (sphere group law on πₖG, the group law of E)
  χ-hom : (a b : π' (suc n) G) → χ (·π' n a b) ≡ AbGroupStr._+_ (snd E) (χ a) (χ b)
  χ-hom a b = sym (χHom≡χ (·π' n a b)) ∙ IsGroupHom.pres· (snd χHom) a b
            ∙ cong₂ (AbGroupStr._+_ (snd E)) (χHom≡χ a) (χHom≡χ b)

  -- **the charge identification πₖG ≅ E is an isomorphism of groups**
  χ-GroupIso : GroupIso (π'Gr n G) (AbGroup→Group E)
  fst χ-GroupIso = equivToIso χ≃
  snd χ-GroupIso = makeIsGroupHom χ-hom

  ----------------------------------------------------------------------
  -- Thm 4.6's Φ : Charge ≃ πₖG ≃ E → π_{k+1}(K(E,k+1)) ≃ E, a group isomorphism

  Φ-general : GroupIso (π'Gr n G) (πGr (suc n) (EM∙ E (suc (suc n))))
  Φ-general = compGroupIso χ-GroupIso (πEM E (suc n))

  -- on a charge g, Φ is the E-value of [η]_O (card 203's `ηO-is-charge`) delooped k + 1 times
  Φ-general-ηO : (g : S₊∙ (suc n) →∙ G)
    → Iso.fun (fst Φ-general) ∣ g ∣₂
    ≡ Iso.fun (fst (πEM E (suc n))) (equivFun (fst (Hⁿ[Sⁿ,G]≅G E (suc n))) (ηO g))
  Φ-general-ηO g = cong (Iso.fun (fst (πEM E (suc n)))) (sym (ηO-is-charge g))

  -- the bidirectionality composite is trivial: Φ(c) · Φ(c⁻¹) = 1
  Φ-general-cancel : (c : π' (suc n) G)
    → GroupStr._·_ (snd (πGr (suc n) (EM∙ E (suc (suc n)))))
        (Iso.fun (fst Φ-general) c) (Iso.fun (fst Φ-general) (GroupStr.inv (snd (π'Gr n G)) c))
    ≡ GroupStr.1g (snd (πGr (suc n) (EM∙ E (suc (suc n)))))
  Φ-general-cancel c =
      sym (IsGroupHom.pres· (snd Φ-general) c (GroupStr.inv (snd (π'Gr n G)) c))
    ∙ cong (Iso.fun (fst Φ-general)) (GroupStr.·InvR (snd (π'Gr n G)) c)
    ∙ IsGroupHom.pres1 (snd Φ-general)
