{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P3 Rem compactification-halting, its claim (Step 1; card 150).

  P3 Rem "Computational Interpretation of Compactification": "Without it there is no invariant to
  report: $D\cong\mathbb{R}^2$ is contractible, so $\mathrm{Map}(D,K(\mathbb{Z},2))\simeq K(\mathbb{Z},2)$,
  whose set of components is a point."

  Synthetically D = R × R, the plane on the line; "contractible" is ʃ-contractible (ʃR = 1, the
  standing axioms). Proved:
  • `plane-maps`: for every discrete (ʃ-null) Z, Map(R × R, Z) ≃ Z by the constant maps;
  • `K₂-null`: K(ℤ,2) is discrete, transported along card 108's ʃBU(1) ≃∙ K(ℤ,2);
  • **`diamond-maps`**: Map(R × R, K(ℤ,2)) ≃ K(ℤ,2), and **`diamond-classes`**: its set of components
    is contractible (a point).
  Non-vacuity: `K₂-not-contr`, `diamond-maps-not-contr` — the mapping space itself is not
  trivial (it is K(ℤ,2), whose π₂ is ℤ); only its set of components is a point. Compactifying D to
  S² is what makes the components non-trivial (card 86, H²(S²) ≅ ℤ).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.PathSplit using (toIsEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Functions.FunExtEquiv using (curryEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT using ()
open import Cubical.HITs.SetTruncation.Properties using (setTruncIso)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Nullification
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM ; EM≃ΩEM+1)
open import Cubical.Homotopy.Connected using (isConnected)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)

module SRFormal.Cohesion.DiamondClasses
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃBU≃∙K₂)

private
  R : Type
  R = fst Rring

-- maps from the line into a discrete type are constant
line-maps : {Z : Type} → isNull S Z → (R → Z) ≃ Z
line-maps nZ = invEquiv ((λ z _ → z) , toIsEquiv _ (nZ tt))

-- **Map(R × R, Z) ≃ Z for discrete Z**
plane-maps : {Z : Type} → isNull S Z → (R × R → Z) ≃ Z
plane-maps nZ = compEquiv curryEquiv (compEquiv (equivΠCod (λ _ → line-maps nZ)) (line-maps nZ))

plane-maps-const : {Z : Type} (nZ : isNull S Z) (z : Z) → invEq (plane-maps nZ) z ≡ (λ _ → z)
plane-maps-const nZ z = funExt λ _ → refl

-- K(ℤ,2) is discrete
K₂-null : isNull S (EM ℤAbGroup 2)
K₂-null = equivPreservesIsNull (invEquiv (fst ʃBU≃∙K₂)) (isNull-Null S)

-- **P3 Rem compactification-halting**: Map(D, K(ℤ,2)) ≃ K(ℤ,2) for D = R × R …
diamond-maps : (R × R → EM ℤAbGroup 2) ≃ EM ℤAbGroup 2
diamond-maps = plane-maps K₂-null

-- … whose set of components is a point
K₂-conn : Conn (EM ℤAbGroup 2)
K₂-conn = isConnected→Conn 1 (isConnectedEM {G' = ℤAbGroup} 2)

diamond-classes : isContr ∥ (R × R → EM ℤAbGroup 2) ∥₂
diamond-classes = isOfHLevelRespectEquiv 0 (isoToEquiv (invIso (setTruncIso (equivToIso diamond-maps))))
  (∣ 0ₖ {G = ℤAbGroup} 2 ∣₂ , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    λ z → PT.rec (ST.squash₂ _ _) (λ p → cong ∣_∣₂ p) (K₂-conn (0ₖ {G = ℤAbGroup} 2) z))

------------------------------------------------------------------------
-- Non-vacuity: the mapping space is not trivial, only its components are

K₂-not-contr : ¬ isContr (EM ℤAbGroup 2)
K₂-not-contr c = snotz (injPos (isContr→isProp cℤ (pos 1) (pos 0)))
  where
  c₁ : isContr (EM ℤAbGroup 1)
  c₁ = isOfHLevelRespectEquiv 0 (invEquiv (EM≃ΩEM+1 {G = ℤAbGroup} 1)) (isContr→isContrPath c _ _)
  cℤ : isContr ℤ
  cℤ = isOfHLevelRespectEquiv 0 (invEquiv (EM≃ΩEM+1 {G = ℤAbGroup} 0)) (isContr→isContrPath c₁ _ _)

diamond-maps-not-contr : ¬ isContr (R × R → EM ℤAbGroup 2)
diamond-maps-not-contr c = K₂-not-contr (isOfHLevelRespectEquiv 0 diamond-maps c)
