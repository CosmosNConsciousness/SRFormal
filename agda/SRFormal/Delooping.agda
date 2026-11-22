{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The iterated-delooping isomorphism (P3 Lem 3.1, and the Eilenberg–MacLane part of P3 Thm 4.6).

  A sequence of pointed types K 0, K 1, … with pointed equivalences K n ≃∙ Ω(K(n+1)) (a loop
  spectrum, here Eilenberg–MacLane spaces) has
    • π_{k+1}(K(k+1)) ≅ π₁(K 1) as groups, for every k  (`πDeloop`), and
    • Ω^{k+1}(K(k+1)) ≃ K 0 as types                    (`ΩDeloop`).
  This is the canonical iso of P3 Lem 3.1: iterate πₙ(X) ≅ πₙ(Ω B X) = π_{n+1}(B X).

  Instances:
    • `EM E n` (Cubical.Homotopy.EilenbergMacLane) for any abelian group E:  E ≅ π_{k+1}(K(E,k+1));
    • `coHomK n` (Cubical.ZCohomology) for E = ℤ: ℤ ≅ π_{k+1}(K(ℤ,k+1)), in the model of
      K(ℤ,n) that the library's ℤ-cohomology uses.
-}
module SRFormal.Delooping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; isSetℤ)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; isSetSetTrunc)
open import Cubical.HITs.Truncation using (isOfHLevelTrunc)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties

private
  variable
    ℓ : Level

------------------------------------------------------------------------
-- The generic statement for a loop spectrum

module _ (K : ℕ → Pointed ℓ) (e : (n : ℕ) → K n ≃∙ Ω (K (suc n))) where

  -- π_{k+1}(K(k+1)) ≅ π₁(K 1), by iterating π_k(Ω A) ≅ π_{k+1}(A) and π_k of a pointed equivalence
  πDeloop : (k : ℕ) → GroupIso (πGr 0 (K 1)) (πGr k (K (suc k)))
  πDeloop zero = idGroupIso
  πDeloop (suc k) =
    compGroupIso (πDeloop k)
      (compGroupIso (GroupEquiv→GroupIso (πIso (e (suc k)) k)) (GrIso-πΩ-π k))

  -- Ω^{k+1}(K(k+1)) ≃ K 0, by Ω^{k+2} A ≃ Ω^{k+1}(Ω A) and Ω^{k+1} of a pointed equivalence
  ΩDeloop : (k : ℕ) → typ ((Ω^ (suc k)) (K (suc k))) ≃ typ (K 0)
  ΩDeloop zero = invEquiv (fst (e 0))
  ΩDeloop (suc k) =
    compEquiv (isoToEquiv (flipΩIso (suc k)))
      (compEquiv (fst (Ω^≃∙ (suc k) (invEquiv∙ (e (suc k))))) (ΩDeloop k))

------------------------------------------------------------------------
-- Eilenberg–MacLane spaces K(E, n) for an abelian group E

module _ (E : AbGroup ℓ) where

  -- the pointed loop equivalence K(E,n) ≃∙ Ω K(E,n+1)
  EM≃∙ΩEM+1 : (n : ℕ) → EM∙ E n ≃∙ Ω (EM∙ E (suc n))
  EM≃∙ΩEM+1 n = EM≃ΩEM+1 {G = E} n , EM→ΩEM+1-0ₖ {G = E} n

  private
    isSetΩEM₁ : isSet (typ (Ω (EM∙ E 1)))
    isSetΩEM₁ = hLevelEM E 1 _ _

  -- the bottom case: E ≅ π₁(K(E,1))
  π₁EM : GroupIso (AbGroup→Group E) (πGr 0 (EM∙ E 1))
  Iso.fun (fst π₁EM) x = ∣ EM→ΩEM+1 {G = E} 0 x ∣₂
  Iso.inv (fst π₁EM) = ST.rec (AbGroupStr.is-set (snd E)) (ΩEM+1→EM {G = E} 0)
  Iso.rightInv (fst π₁EM) =
    ST.elim (λ _ → isOfHLevelPath 2 isSetSetTrunc _ _)
      λ p → cong ∣_∣₂ (Iso.rightInv (Iso-EM-ΩEM+1 {G = E} 0) p)
  Iso.leftInv (fst π₁EM) x = Iso.leftInv (Iso-EM-ΩEM+1 {G = E} 0) x
  snd π₁EM = makeIsGroupHom λ x y → cong ∣_∣₂ (EM→ΩEM+1-hom {G = E} 0 x y)

  -- P3 Lem 3.1 for abelian E, every k:  E ≅ π_{k+1}(K(E, k+1))
  opaque
    πEM : (k : ℕ) → GroupIso (AbGroup→Group E) (πGr k (EM∙ E (suc k)))
    πEM k = compGroupIso π₁EM (πDeloop (EM∙ E) EM≃∙ΩEM+1 k)

  -- Ω^{k+1} K(E, k+1) ≃ E
  opaque
    ΩEM : (k : ℕ) → typ ((Ω^ (suc k)) (EM∙ E (suc k))) ≃ fst E
    ΩEM k = ΩDeloop (EM∙ E) EM≃∙ΩEM+1 k

------------------------------------------------------------------------
-- K(ℤ, n) as the library's coHomK n

Kn≃∙ΩKn+1 : (n : ℕ) → coHomK-ptd n ≃∙ Ω (coHomK-ptd (suc n))
Kn≃∙ΩKn+1 n = Kn≃ΩKn+1 , Kn→ΩKn+10ₖ n

private
  isSetΩK₁ : isSet (typ (Ω (coHomK-ptd 1)))
  isSetΩK₁ = isOfHLevelTrunc 3 _ _

-- ℤ ≅ π₁(K(ℤ,1))
π₁K : GroupIso ℤGroup (πGr 0 (coHomK-ptd 1))
Iso.fun (fst π₁K) x = ∣ Kn→ΩKn+1 0 x ∣₂
Iso.inv (fst π₁K) = ST.rec isSetℤ (ΩKn+1→Kn 0)
Iso.rightInv (fst π₁K) =
  ST.elim (λ _ → isOfHLevelPath 2 isSetSetTrunc _ _)
    λ p → cong ∣_∣₂ (Iso.rightInv (Iso-Kn-ΩKn+1 0) p)
Iso.leftInv (fst π₁K) x = Iso.leftInv (Iso-Kn-ΩKn+1 0) x
snd π₁K = makeIsGroupHom λ x y → cong ∣_∣₂ (Kn→ΩKn+1-hom 0 x y)

-- ℤ ≅ π_{k+1}(K(ℤ, k+1)), and in particular π₂(K(ℤ,2)) ≅ ℤ.
-- The isomorphisms are opaque: no statement needs to compute them, and keeping them opaque stops
-- Agda's conversion checker from evaluating them on concrete loops.
opaque
  πK : (k : ℕ) → GroupIso ℤGroup (πGr k (coHomK-ptd (suc k)))
  πK k = compGroupIso π₁K (πDeloop coHomK-ptd Kn≃∙ΩKn+1 k)

π₂K₂≅ℤ : GroupIso (πGr 1 (coHomK-ptd 2)) ℤGroup
π₂K₂≅ℤ = invGroupIso (πK 1)

-- Ω^{k+1} K(ℤ, k+1) ≃ ℤ, and in particular Ω²K(ℤ,2) ≃ ℤ
opaque
  ΩK : (k : ℕ) → typ ((Ω^ (suc k)) (coHomK-ptd (suc k))) ≃ ℤ
  ΩK k = ΩDeloop coHomK-ptd Kn≃∙ΩKn+1 k
