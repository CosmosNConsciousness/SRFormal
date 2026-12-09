{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Defect, ReturnPath and ChargeConcat re-based on ʃBU(1)_conn (round of 9 December; card 204).

  Cards 127, 131 (ReturnPath), 84 (Defect) and 186 (ChargeConcat) state P3's computed return
  path, witness, identity-type defect and Φ(n) = f₁ⁿ on the coHomK model K(ℤ,2). P3's shape
  corner is ΠÊ_ω for Ê_ω = BU(1)_conn, the classifying object of U(1)-connections (card 111:
  ʃBU(1)_conn ≃∙ K(ℤ,2), given the form classifiers). Here the three files are restated on
  ʃBU(1)_conn, along the pointed equivalence e : K(ℤ,2) ≃∙ ʃBU(1)_conn:
  • Defect (`Id²conn`, `Id²conn≃ℤ`, `classConn`, `refl-has-class-0`, `cancelling-class`,
    `twoPath`, `twoPath-class`, `twoPath-inv`): the second-order identity type of ʃBU(1)_conn is
    ℤ, refl_refl has class 0, the class that cancels n is −n;
  • ChargeConcat (`f₁c`, `f₁c^`, `Φ-loop≡f₁c^`, `f₁c^-class`, `class-determines-termc`):
    Φ(n) = f₁ⁿ in Ω²ʃBU(1)_conn;
  • ReturnPath (`η̄c`, `σc`, `σc-class`, `return-pathc`, `extracted-pathc`, `return-cancelsc`,
    `witnessc`): for a gauge transformation g : S¹ →∙ ʃU(1), the obstruction and extracted
    2-loops in ʃBU(1)_conn, the return 2-cell of class Φ(−n), its cancellation, and the witness
    of Cor 4.9 for θ⁽ⁿ⁾.
  The classes are computed through e: `class-transport` says the class of the image of a 2-loop
  is the class of the 2-loop.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit ; lCancel ; assoc)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc ; -_ ; isSetℤ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base using (coHomK ; coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isOfHLevel↑∙)

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Witness using (module Witness)
open import SRFormal.Delooping using (πK)
open import SRFormal.Defect using (isSetId² ; Id²≃ℤ)
open import SRFormal.Suspension using (χ₂ ; π₂K₂)
open import SRFormal.Bidirectional
  using ([σ] ; [η]O ; class-equation ; class-is-charge ; σ ; η̄ ; σ-class ; σ⁻¹-class ; bidirectional
       ; module Steps)
open import SRFormal.EMCorollaries using (K₂-models)

module SRFormal.Cohesion.RebaseConn
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (ʃBU1conn∙ ; ʃBU1conn≃∙K₂)
open import SRFormal.Cohesion.Rebase J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃU1∙ ; ʃU1≃∙S¹ ; gK ; charge-gK ; π₀Map-S¹-ʃU1≅ℤ ; θʃ ; charge-θʃ)

------------------------------------------------------------------------
-- The corner

-- K(ℤ,2) ≃∙ ʃBU(1)_conn (card 111, through the EM model)
-- (opaque, as `Φc` below: conversion checks that unfold them do not finish)
opaque
  e : coHomK-ptd 2 ≃∙ ʃBU1conn∙
  e = compEquiv∙ (invEquiv∙ K₂-models) ʃBU1conn≃∙K₂

-- the second-order identity type of ʃBU(1)_conn
Id²conn : Type
Id²conn = typ ((Ω^ 2) ʃBU1conn∙)

private
  πe : GroupIso (πGr 1 (coHomK-ptd 2)) (πGr 1 ʃBU1conn∙)
  πe = GroupEquiv→GroupIso (πIso e 1)

  Ω²e : typ ((Ω^ 2) (coHomK-ptd 2)) → Id²conn
  Ω²e = fst (Ω^→ 2 (≃∙map e))

  Ω²e-equiv : isEquiv Ω²e
  Ω²e-equiv = isEquivΩ^→ 2 (≃∙map e) (snd (fst e))

-- **Ω²ʃBU(1)_conn ≃ Ω²K(ℤ,2) ≃ ℤ**
Id²conn≃ℤ : Id²conn ≃ ℤ
Id²conn≃ℤ = compEquiv (invEquiv (Ω²e , Ω²e-equiv)) Id²≃ℤ

isSetId²conn : isSet Id²conn
isSetId²conn = isOfHLevelRespectEquiv 2 (invEquiv Id²conn≃ℤ) isSetℤ

------------------------------------------------------------------------
-- Defect (card 84) on ʃBU(1)_conn

-- Φ = πK 1 : ℤ ≅ π₂(K(ℤ,2)), carried to π₂(ʃBU(1)_conn)
opaque
  Φc : GroupIso ℤGroup (πGr 1 ʃBU1conn∙)
  Φc = compGroupIso (πK 1) πe

module Wc = Witness ℤGroup ʃBU1conn∙ 1 Φc isSetId²conn

open Wc public
  using ()
  renaming ( Ψ to classConn ; Ψf to class-ofConn ; Φf to ofClassConn
           ; refl-class to refl-has-class-0
           ; cancels-iff to cancelling-class
           ; loopOf to twoPath ; loopOf-has-class to twoPath-class
           ; loopOf-inv to twoPath-inv )

------------------------------------------------------------------------
-- ChargeConcat (card 186) on ʃBU(1)_conn: Φ(n) = f₁ⁿ

-- the generating 2-loop
f₁c : Id²conn
f₁c = Wc.loopOf (pos 1)

-- its n-fold concatenation
f₁c^ : ℤ → Id²conn
f₁c^ (pos zero) = refl
f₁c^ (pos (suc n)) = f₁c^ (pos n) ∙ f₁c
f₁c^ (negsuc zero) = sym f₁c
f₁c^ (negsuc (suc n)) = f₁c^ (negsuc n) ∙ sym f₁c

private
  loop0 : Wc.loopOf (pos 0) ≡ refl
  loop0 = lUnit l0 ∙ cong (_∙ l0) (sym (lCancel l0)) ∙ sym (assoc (sym l0) l0 l0)
        ∙ cong (sym l0 ∙_) (sym (Wc.loopOf-hom (pos 0) (pos 0))) ∙ lCancel l0
    where
    l0 = Wc.loopOf (pos 0)

-- **Φ(n) := f₁ⁿ in Ω²ʃBU(1)_conn**
Φ-loop≡f₁c^ : (n : ℤ) → Wc.loopOf n ≡ f₁c^ n
Φ-loop≡f₁c^ (pos zero) = loop0
Φ-loop≡f₁c^ (pos (suc n)) = Wc.loopOf-hom (pos n) (pos 1) ∙ cong (_∙ f₁c) (Φ-loop≡f₁c^ (pos n))
Φ-loop≡f₁c^ (negsuc zero) = Wc.loopOf-inv (pos 1)
Φ-loop≡f₁c^ (negsuc (suc n)) =
  Wc.loopOf-hom (negsuc n) (negsuc 0) ∙ cong₂ _∙_ (Φ-loop≡f₁c^ (negsuc n)) (Wc.loopOf-inv (pos 1))

f₁c^-class : (n : ℤ) → Wc.Ψf ∣ f₁c^ n ∣₂ ≡ n
f₁c^-class n = cong (λ p → Wc.Ψf ∣ p ∣₂) (sym (Φ-loop≡f₁c^ n)) ∙ Wc.loopOf-has-class n

class-determines-termc : (p q : Id²conn) → Wc.Ψf ∣ p ∣₂ ≡ Wc.Ψf ∣ q ∣₂ → p ≡ q
class-determines-termc p q h =
  cong (ST.rec isSetId²conn (λ x → x))
    (sym (Iso.leftInv (fst Wc.Ψ) ∣ p ∣₂) ∙ cong (Iso.inv (fst Wc.Ψ)) h ∙ Iso.leftInv (fst Wc.Ψ) ∣ q ∣₂)

------------------------------------------------------------------------
-- ReturnPath (cards 127, 131) on ʃBU(1)_conn

-- card 85's class map (Steps, Φ = π₂K₂⁻¹), carried to ʃBU(1)_conn
module Sc = Witness ℤGroup ʃBU1conn∙ 1 (compGroupIso (invGroupIso π₂K₂) πe) isSetId²conn

-- **the class of the image of a 2-loop is the class of the 2-loop**
class-transport : (x : typ ((Ω^ 2) (coHomK-ptd 2))) → Sc.Ψf ∣ Ω²e x ∣₂ ≡ Steps.Ψf ∣ x ∣₂
class-transport x = cong (Iso.fun (fst π₂K₂)) (Iso.leftInv (fst πe) ∣ x ∣₂)

module _ (g : S₊∙ 1 →∙ ʃU1∙) where

  -- the charge of g in π₀(S¹ → ʃU(1)) ≅ ℤ
  charge : ℤ
  charge = Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂

  private
    charge≡ : Iso.fun (fst χ₂) ([σ] (gK g)) ≡ charge
    charge≡ = cong (Iso.fun (fst χ₂)) (class-equation (gK g)) ∙ class-is-charge (gK g) ∙ charge-gK g

  -- the obstruction and extracted 2-loops in ʃBU(1)_conn
  η̄c σc : Id²conn
  η̄c = Ω²e (η̄ (gK g))
  σc = Ω²e (σ (gK g))

  -- **the extracted 2-loop has class n, the return 2-cell class −n**
  σc-class : Sc.Ψf ∣ σc ∣₂ ≡ charge
  σc-class = class-transport (σ (gK g)) ∙ σ-class (gK g) ∙ charge≡

  σc⁻¹-class : Sc.Ψf ∣ Ω²e (sym (σ (gK g))) ∣₂ ≡ - charge
  σc⁻¹-class = class-transport (sym (σ (gK g))) ∙ σ⁻¹-class (gK g) ∙ cong -_ charge≡

  -- **the return 2-cell has class Φ(−n)** (Sc's Φ)
  return-pathc : ∣ Ω²e (sym (σ (gK g))) ∣₂ ≡ Sc.Φf (- charge)
  return-pathc = sym (Iso.leftInv (fst Sc.Ψ) _) ∙ cong Sc.Φf σc⁻¹-class

  extracted-pathc : ∣ σc ∣₂ ≡ Sc.Φf charge
  extracted-pathc = sym (Iso.leftInv (fst Sc.Ψ) _) ∙ cong Sc.Φf σc-class

  -- **Φ(n) · Φ(−n) = 1, realized by the image of card 85's η̄ · σ⁻¹ = refl**
  return-cancelsc : ·π 1 ∣ η̄c ∣₂ ∣ Ω²e (sym (σ (gK g))) ∣₂ ≡ 1π 2
  return-cancelsc =
      sym (IsGroupHom.pres· (snd (πHom 1 (≃∙map e))) ∣ η̄ (gK g) ∣₂ ∣ sym (σ (gK g)) ∣₂)
    ∙ cong (fst (πHom 1 (≃∙map e))) (cong ∣_∣₂ (bidirectional (gK g)))
    ∙ IsGroupHom.pres1 (snd (πHom 1 (≃∙map e)))

-- **P3 Cor 4.9 on ʃBU(1)_conn**: for θ⁽ⁿ⁾ the charge is n, the return 2-cell has class Φ(−n),
-- and it cancels the obstruction
θc : ℤ → S₊∙ 1 →∙ ʃU1∙
θc n = θʃ n , cong (invEq (fst ʃU1≃∙S¹)) (sym (snd ʃU1≃∙S¹)) ∙ retEq (fst ʃU1≃∙S¹) (pt ʃU1∙)

witnessc : (n : ℤ)
  → (charge (θc n) ≡ n)
  × (∣ Ω²e (sym (σ (gK (θc n)))) ∣₂ ≡ Sc.Φf (- n))
  × (·π 1 ∣ η̄c (θc n) ∣₂ ∣ Ω²e (sym (σ (gK (θc n)))) ∣₂ ≡ 1π 2)
witnessc n = charge-θʃ n
  , return-pathc (θc n) ∙ cong (λ m → Sc.Φf (- m)) (charge-θʃ n)
  , return-cancelsc (θc n)
