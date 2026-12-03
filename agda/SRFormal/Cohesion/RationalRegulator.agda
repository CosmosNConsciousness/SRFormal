{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P2 Main Theorem (iii), the regulator after rationalization, at U(1): stated (Step 8; card 172).

  P2 Thm main (iii): "At the U(1) level the composite of reg^intra with the rationalization
  K(ℤ,2) → K(ℚ,2) of its target is null-homotopic, in agreement with [P1, Lem. 3.9]: the charge
  lattice ker(Hol) ≅ ℤ is not transported by reg^intra".

  reg^intra at U(1) is card 128's `reg∙ : Γ(♭Ê) →∙ ʃBU(1)_conn`, Γ(♭Ê) = ♭BU(1)_conn; ʃBU(1)_conn ≃∙
  K(ℤ,2) (card 108). The rationalization is K(r, 2) : K(ℤ,2) → K(Q,2) for a homomorphism r : ℤ → Q
  (P2: Q = ℚ, r the inclusion), by functoriality of EM spaces.
  • `rationalized-reg`: the composite, pointed;
  • **`MainThm-iii`**: P2's claim, as a type: the composite is pointed null-homotopic;
  • `rationalized-reg-π`: the part that holds for every map of this shape: on every homotopy group
    the composite is zero (its source has π_{≥2} = 0 by card 128, its target π₁ = 0);
  • the null-homotopy on finitely generated groups is `MainThm-iii-fg` in
    RationalRegulatorProof.agda: for Q = ℚ, every r, every finite direct sum of cyclic groups A' and
    every ψ : A' → ♭U(1), the composite restricted along K(ψ,1) is null, by explicit division in ℚ.
    `MainThm-iii` itself (A' = ♭U(1), not finitely generated) needs Baer's theorem and is not a
    target.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.Truncation as T using (∥_∥_)
open import Cubical.Homotopy.Group.Base using (π)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM ; inducedFun-EM0ₖ ; isConnectedEM)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited

module SRFormal.Cohesion.RationalRegulator
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  (@♭ res : FormClassifiers.FormResolution Rring char0 D)
  where

open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (BU1conn ; ʃBU1conn∙ ; ʃBU1conn≃∙K₂)
open import SRFormal.Cohesion.CoefficientTruncated J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (ΓÊ∙ ; reg∙ ; π-vanish)

module _ (Q : AbGroup ℓ-zero) (r : AbGroupHom ℤAbGroup Q) where

  -- the rationalization K(ℤ,2) → K(Q,2)
  ratK : EM∙ ℤAbGroup 2 →∙ EM∙ Q 2
  ratK = inducedFun-EM {G' = ℤAbGroup} {H' = Q} r 2 , inducedFun-EM0ₖ {G' = ℤAbGroup} {H' = Q} {ϕ = r} 2

  -- **reg^intra followed by the rationalization of its target**
  rationalized-reg : ΓÊ∙ →∙ EM∙ Q 2
  rationalized-reg = ratK ∘∙ (≃∙map (invEquiv∙ ʃBU1conn≃∙K₂) ∘∙ reg∙)

  -- **P2 Main Theorem (iii) at U(1)**, as a type: the composite is (pointed) null-homotopic
  MainThm-iii : Type
  MainThm-iii = rationalized-reg ≡ const∙ ΓÊ∙ (EM∙ Q 2)

  -- what holds for every map of this shape: zero on every homotopy group
  -- (π_{k+2} of the source vanishes, card 128; π₁ of the target vanishes)
  rationalized-reg-π₁-target : isContr (π 1 (EM∙ Q 2))
  rationalized-reg-π₁-target = isOfHLevelRespectEquiv 0 (invEquiv (isoToEquiv T.setTruncTrunc2Iso))
    (isConnectedPath 2 (isConnectedEM {G' = Q} 2) _ _)

  rationalized-reg-π-source : (k : ℕ) → isContr (π (2 + k) ΓÊ∙)
  rationalized-reg-π-source = π-vanish
