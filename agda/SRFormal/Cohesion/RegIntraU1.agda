{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  reg^intra at U(1) and its effect on π₂, without Myers' form classifiers (item 3 after the review
  of #55–#58; cards 128, 129, 172).

  These results were stated in CoefficientTruncated.agda, a module that takes the cited
  `FormResolution` as a parameter, so the ledger counted them as depending on it. They do not use
  it: they hold for every form data D, the resolution included.
  • `ΓÊ∙` = ♭BU(1)_conn, pointed;  `reg∙` = σε : ♭BU(1)_conn → ʃBU(1)_conn (card 110's bottom map)
  • `isGroupoid-ΓÊ`: ♭BU(1)_conn is 1-truncated, because BU(1)_conn = fib(Bd) is a groupoid and ♭
    preserves h-levels (card 128 derived it from ΓÊ ≃ K(♭U(1),1), which does use ♭Λ¹ = ∗)
  • `π-vanish`, `reg-π₂-zero`: π_{k+2}(ΓÊ) = 0, so reg^intra is zero on π₂
  • `Φʃ`: ℤ ≅ π₂(ʃBU(1)_conn) (card 108)
  • `no-factorization`: Φ does not factor through reg^intra on π₂ (P3 Cor phi-vs-reg)
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; znots)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emsquash)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (π ; πGr ; πHom ; πIso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Delooping using (πEM)

module SRFormal.Cohesion.RegIntraU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭-isGroupoid)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (BU1conn ; ʃBU1conn∙ ; ʃBU1conn≃∙K₂)

-- BU(1)_conn = fib(Bd : BU → BΛ¹) is a groupoid
isGroupoid-BU1conn : isGroupoid BU1conn
isGroupoid-BU1conn = isOfHLevelΣ 3 emsquash (λ _ → isOfHLevelPath 3 emsquash _ _)

ΓÊ∙ : Pointed ℓ-zero
ΓÊ∙ = ♭ BU1conn , con (embase , refl)

-- **the coefficient object is 1-truncated** (♭ preserves h-levels)
isGroupoid-ΓÊ : isGroupoid (♭ BU1conn)
isGroupoid-ΓÊ = ♭-isGroupoid isGroupoid-BU1conn

------------------------------------------------------------------------
-- π_k(ΓÊ) = 0 for k ≥ 2

private
  Ω-contr : (k : ℕ) → isContr (typ ((Ω^ (2 + k)) ΓÊ∙))
  Ω-contr zero = refl , λ q → isGroupoid-ΓÊ _ _ _ _ refl q
  Ω-contr (suc k) = isContr→isContrPath (Ω-contr k) _ _

π-vanish : (k : ℕ) → isContr (π (2 + k) ΓÊ∙)
π-vanish k = ∣ fst (Ω-contr k) ∣₂ ,
  ST.elim (λ _ → isProp→isSet (squash₂ _ _)) (λ x → cong ∣_∣₂ (snd (Ω-contr k) x))

------------------------------------------------------------------------
-- reg^intra = σε : ♭Ê → ʃÊ, and its effect on π₂

reg∙ : ΓÊ∙ →∙ ʃBU1conn∙
reg∙ = (λ u → ∣ ε u ∣) , refl

-- **the map π₂(ΓÊ) → π₂(ΠÊ) induced by reg^intra is zero**
reg-π₂-zero : (x : π 2 ΓÊ∙) → fst (πHom 1 reg∙) x ≡ GroupStr.1g (snd (πGr 1 ʃBU1conn∙))
reg-π₂-zero x = cong (fst (πHom 1 reg∙)) (isContr→isProp (π-vanish 0) x (GroupStr.1g (snd (πGr 1 ΓÊ∙))))
  ∙ IsGroupHom.pres1 (snd (πHom 1 reg∙))

------------------------------------------------------------------------
-- Φ : ℤ ≅ π₂(ΠÊ): the target is not trivial

opaque
  Φʃ : GroupIso (AbGroup→Group ℤAbGroup) (πGr 1 ʃBU1conn∙)
  Φʃ = compGroupIso (πEM ℤAbGroup 1) (GroupEquiv→GroupIso (πIso ʃBU1conn≃∙K₂ 1))

-- **P3: Φ and reg^intra close the pass on different data**: Φ does not factor through reg on π₂
no-factorization : ¬ (Σ[ h ∈ (ℤ → π 2 ΓÊ∙) ] ((n : ℤ) → fst (πHom 1 reg∙) (h n) ≡ Iso.fun (fst Φʃ) n))
no-factorization (h , p) = znots (injPos (sym one≡zero))
  where
  Φ1≡Φ0 : Iso.fun (fst Φʃ) (pos 1) ≡ Iso.fun (fst Φʃ) (pos 0)
  Φ1≡Φ0 = sym (p (pos 1)) ∙ reg-π₂-zero (h (pos 1)) ∙ sym (IsGroupHom.pres1 (snd Φʃ))
  one≡zero : pos 1 ≡ pos 0
  one≡zero = sym (Iso.leftInv (fst Φʃ) (pos 1)) ∙ cong (Iso.inv (fst Φʃ)) Φ1≡Φ0 ∙ Iso.leftInv (fst Φʃ) (pos 0)
