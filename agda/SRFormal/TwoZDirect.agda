{-# OPTIONS --cubical --safe --guardedness #-}
{-
  H²(S²; ℤ) ≅ π₂(K(ℤ,2)) directly, not through ℤ (round of 9 December, item 5; card 206).

  Suspension.agda (card 81, P1 Lem two-Z) identifies H²(S²) with π₂(K₂) through ℤ:
  `H²S²≅π₂K₂ = χ₂ ⨾ π₂K₂⁻¹`. Here the identification is direct: K₂ = K(ℤ,2) is a connected
  H-space under +ₖ, and card 100's χ (free classes [S², K₂] with the pointwise product ≅ π₂ with
  its group law, by Eckmann–Hilton) is a group iso H²(S²) ≅ π₂(K₂), since +ₕ is the pointwise
  product. On a based map it is the 2-loop the map traces (`direct-based`).
  • `direct-vs-ℤ`: the two isos agree or differ by −ₕ (every automorphism of ℤ is ±1);
  • `direct-gen`, `ℤroute-gen`: on the generator ∣_∣ₕ : S² → K₂ the direct iso gives the inverse
    of the 2-loop Q₀ = c⁻¹ ∙∙ σ(loop) ∙∙ c and the route through ℤ gives Q₀ itself (the direct
    iso reads the merid coordinate as the outer loop, the delooping as the inner one; the two
    differ by flipSquare, which is sym on 2-loops);
  • `direct≡ℤroute∘-`: **the direct iso is the route through ℤ composed with −ₕ.**
-}
module SRFormal.TwoZDirect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties

open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1 ; Kn→ΩKn+10ₖ ; ΩKn+1→Kn ; Iso-Kn-ΩKn+1)
open import Cubical.Foundations.Path using (sym≡flipSquare ; flipSquare)
open import Cubical.Data.Int using (pos ; negsuc ; posNotnegsuc)
open import Cubical.HITs.S1 using (S¹ ; base ; loop)
open import Cubical.HITs.Susp using (north ; south ; merid)
open import Cubical.HITs.Truncation as TR using (∣_∣ₕ)
open import Cubical.ZCohomology.Groups.Sn using (HⁿSⁿ-gen ; Hⁿ-Sⁿ≅ℤ)
open import Cubical.Data.Empty using (⊥) renaming (rec to ⊥-rec)
open import SRFormal.Delooping using (πK)
open import SRFormal.ChargeGroupAll using (χ ; χ-hom ; χ-based)

K₂∙ : Pointed₀
K₂∙ = coHomK-ptd 2

K₂-HSpace : HSpace K₂∙
K₂-HSpace = HSp (_+ₖ_ {n = 2}) (lUnitₖ 2) (rUnitₖ 2) (lUnitₖ≡rUnitₖ 2)

K₂-conn : (x : coHomK 2) → ∥ 0ₖ 2 ≡ x ∥₁
K₂-conn = coHomK-elim 1 (λ _ → isProp→isSet squash₁) ∣ refl ∣₁

opaque
  H²S²≅π₂K₂-direct : GroupIso (coHomGr 2 (S₊ 2)) (πGr 1 K₂∙)
  fst H²S²≅π₂K₂-direct = χ K₂∙ K₂-HSpace K₂-conn 1
  snd H²S²≅π₂K₂-direct = makeIsGroupHom (χ-hom K₂∙ K₂-HSpace K₂-conn 1)

  direct-based : (F : S₊∙ 2 →∙ K₂∙)
    → Iso.fun (fst H²S²≅π₂K₂-direct) ∣ fst F ∣₂ ≡ ∣ SphereMap→Ω 2 F ∣₂
  direct-based = χ-based K₂∙ K₂-HSpace K₂-conn 1

------------------------------------------------------------------------
-- Comparison with the route through ℤ (Suspension.agda): equal, or equal after −ₕ

open import Cubical.Data.Sum using (_⊎_ ; inl ; inr) renaming (rec to ⊎-rec)
open import Cubical.Data.Int using (ℤ ; -_)
import Cubical.Data.Int
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup ; negEquivℤ)
open import Cubical.Algebra.Group.ZAction using (characℤ≅ℤ)
open import SRFormal.Suspension using (χ₂ ; π₂K₂ ; H²S²≅π₂K₂)

private
  D : coHom 2 (S₊ 2) → π 2 K₂∙
  D = Iso.fun (fst H²S²≅π₂K₂-direct)

  opaque
    -- the automorphism of ℤ that compares the two routes
    cmp : GroupEquiv ℤGroup ℤGroup
    cmp = GroupIso→GroupEquiv (compGroupIso (invGroupIso χ₂) (compGroupIso H²S²≅π₂K₂-direct π₂K₂))

    cmp-β : (n : ℤ) → fst (fst cmp) n ≡ Iso.fun (fst π₂K₂) (D (Iso.inv (fst χ₂) n))
    cmp-β n = refl

  back : (x : coHom 2 (S₊ 2)) (n : ℤ) → Iso.fun (fst π₂K₂) (D x) ≡ n
       → D x ≡ Iso.inv (fst π₂K₂) n
  back x n p = sym (Iso.leftInv (fst π₂K₂) (D x)) ∙ cong (Iso.inv (fst π₂K₂)) p

  cmp-at : (x : coHom 2 (S₊ 2)) → Iso.fun (fst π₂K₂) (D x) ≡ fst (fst cmp) (Iso.fun (fst χ₂) x)
  cmp-at x = cong (λ y → Iso.fun (fst π₂K₂) (D y)) (sym (Iso.leftInv (fst χ₂) x))
           ∙ sym (cmp-β (Iso.fun (fst χ₂) x))

  case-id : cmp ≡ idGroupEquiv → (x : coHom 2 (S₊ 2)) → D x ≡ Iso.fun (fst H²S²≅π₂K₂) x
  case-id p x = back x _ (cmp-at x ∙ cong (λ e → fst (fst e) (Iso.fun (fst χ₂) x)) p)

  case-neg : cmp ≡ negEquivℤ → (x : coHom 2 (S₊ 2)) → D x ≡ Iso.fun (fst H²S²≅π₂K₂) (-ₕ x)
  case-neg p x = back x _ (cmp-at x ∙ cong (λ e → fst (fst e) (Iso.fun (fst χ₂) x)) p
                           ∙ sym (IsGroupHom.presinv (snd χ₂) x))

-- **the direct iso is the route through ℤ, or that route composed with −ₕ**
direct-vs-ℤ :
    ((x : coHom 2 (S₊ 2)) → Iso.fun (fst H²S²≅π₂K₂-direct) x ≡ Iso.fun (fst H²S²≅π₂K₂) x)
  ⊎ ((x : coHom 2 (S₊ 2)) → Iso.fun (fst H²S²≅π₂K₂-direct) x ≡ Iso.fun (fst H²S²≅π₂K₂) (-ₕ x))
direct-vs-ℤ = ⊎-rec (λ p → inl (case-id p)) (λ p → inr (case-neg p)) (characℤ≅ℤ cmp)

------------------------------------------------------------------------
-- The sign: the two routes differ by −ₕ

private
  s : S¹ → typ (Ω K₂∙)
  s a = Kn→ΩKn+1 1 ∣ a ∣ₕ

  c : s base ≡ refl
  c = Kn→ΩKn+10ₖ 1

  Q₀ : typ ((Ω^ 2) K₂∙)
  Q₀ = sym c ∙∙ cong s loop ∙∙ c

  R : typ ((Ω^ 2) K₂∙)
  R = flipSquare Q₀

  M : S₊ 2 → coHomK 2
  M = fst (Ω→SphereMap 2 R)

  Tfun : (a : S¹) → (λ i → M (merid a i)) ≡ s a
  Tfun base = sym (doubleCompPath-filler refl refl refl) ∙ sym c
  Tfun (loop k) = sym (doubleCompPath-filler refl (Q₀ k) refl)
                ∙ (λ j → doubleCompPath-filler (sym c) (cong s loop) c (~ j) k)

  core : (x : S₊ 2) → M x ≡ ∣ x ∣ₕ
  core north = refl
  core south = cong ∣_∣ₕ (merid base)
  core (merid a i) j =
    hcomp (λ t → λ { (i = i0) → ∣ north ∣ₕ
                   ; (i = i1) → ∣ merid base (t ∧ j) ∣ₕ
                   ; (j = i0) → M (merid a i)
                   ; (j = i1) → ∣ compPath-filler (merid a) (sym (merid base)) (~ t) i ∣ₕ })
          (Tfun a j i)

  ℓ≡ : Kn→ΩKn+1 0 (pos 1) ≡ cong ∣_∣ₕ loop
  ℓ≡ = cong (Kn→ΩKn+1 0) (sym w) ∙ Iso.rightInv (Iso-Kn-ΩKn+1 0) (cong ∣_∣ₕ loop)
    where
    w : ΩKn+1→Kn 0 (cong ∣_∣ₕ loop) ≡ pos 1
    w = refl

  opaque
    unfolding πK
    L1 : Iso.fun (fst (πK 1)) (pos 1) ≡ ∣ Q₀ ∣₂
    L1 = cong ∣_∣₂ (transportRefl _ ∙ cong (λ q → sym c ∙∙ cong (Kn→ΩKn+1 1) q ∙∙ c) ℓ≡)

  opaque
    unfolding χ₂
    χ₂-gen : Iso.fun (fst χ₂) ∣ ∣_∣ₕ ∣₂ ≡ pos 1
    χ₂-gen = HⁿSⁿ-gen 1

-- the direct iso sends the generator ∣_∣ₕ to the inverse of the 2-loop Q₀ …
direct-gen : Iso.fun (fst H²S²≅π₂K₂-direct) ∣ ∣_∣ₕ ∣₂ ≡ ∣ sym Q₀ ∣₂
direct-gen = cong (Iso.fun (fst H²S²≅π₂K₂-direct)) (cong ∣_∣₂ (sym (funExt core)))
           ∙ direct-based (Ω→SphereMap 2 R)
           ∙ cong ∣_∣₂ (Iso.leftInv (IsoΩSphereMap 2) R ∙ sym (sym≡flipSquare Q₀))

-- … and the route through ℤ sends it to Q₀ itself
ℤroute-gen : Iso.fun (fst H²S²≅π₂K₂) ∣ ∣_∣ₕ ∣₂ ≡ ∣ Q₀ ∣₂
ℤroute-gen = cong (Iso.inv (fst π₂K₂)) χ₂-gen ∙ L1

-- **the direct iso is the route through ℤ composed with −ₕ**
direct≡ℤroute∘- : (x : coHom 2 (S₊ 2)) → Iso.fun (fst H²S²≅π₂K₂-direct) x ≡ Iso.fun (fst H²S²≅π₂K₂) (-ₕ x)
direct≡ℤroute∘- = ⊎-rec (λ h → ⊥-rec (contra (h ∣ ∣_∣ₕ ∣₂))) (λ h → h) direct-vs-ℤ
  where
  e : π 2 K₂∙ → ℤ
  e = Iso.fun (fst π₂K₂)
  eQ : e ∣ Q₀ ∣₂ ≡ pos 1
  eQ = cong e (sym L1) ∙ Iso.rightInv (fst π₂K₂) (pos 1)
  contra : Iso.fun (fst H²S²≅π₂K₂-direct) ∣ ∣_∣ₕ ∣₂ ≡ Iso.fun (fst H²S²≅π₂K₂) ∣ ∣_∣ₕ ∣₂ → ⊥
  contra h = posNotnegsuc 1 0
    (sym eQ ∙ cong e (sym (sym direct-gen ∙ h ∙ ℤroute-gen))
     ∙ IsGroupHom.presinv (snd π₂K₂) ∣ Q₀ ∣₂ ∙ cong Cubical.Data.Int.-_ eQ)

------------------------------------------------------------------------
-- P1 Lem two-Z by the paper's own chain (re-sync of 9 December, card 206):
--   H̃¹(S¹) →Σ H̃²(S²) ≅ [S², K(ℤ,2)]_* ≅ π₂ K(ℤ,2),
-- the right-hand identification being the direct one above (no route through ℤ).

open import SRFormal.Suspension using (Σ-GroupIso ; two-Z ; two-Z-def ; two-Z-charge ; χ₁)

two-Z-direct : GroupIso (coHomGr 1 (S₊ 1)) (πGr 1 K₂∙)
two-Z-direct = compGroupIso Σ-GroupIso H²S²≅π₂K₂-direct

-- card 81's route through ℤ is two-Z-direct after −ₕ
two-Z-direct≡two-Z∘- : (c : coHom 1 (S₊ 1))
  → Iso.fun (fst two-Z-direct) c ≡ Iso.fun (fst two-Z) (-ₕ c)
two-Z-direct≡two-Z∘- c =
    direct≡ℤroute∘- (Iso.fun (fst Σ-GroupIso) c)
  ∙ cong (Iso.fun (fst H²S²≅π₂K₂)) (sym (IsGroupHom.presinv (snd Σ-GroupIso) c))

-- the charge: under card 81's ℤ-coordinate on π₂K₂ the direct chain sends charge n to −n
two-Z-direct-charge : (c : coHom 1 (S₊ 1))
  → Iso.fun (fst π₂K₂) (Iso.fun (fst two-Z-direct) c) ≡ - (Iso.fun (fst χ₁) c)
two-Z-direct-charge c =
    cong (Iso.fun (fst π₂K₂)) (two-Z-direct≡two-Z∘- c)
  ∙ two-Z-charge (-ₕ c)
  ∙ IsGroupHom.presinv (snd χ₁) c
