{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Phase (d), items 3 and 5 at U(1): the intrinsic cell and the extracted invariant E (Stage 16;
  card 124).

  P1 §2.3.1: the intrinsic cell "is an equivalence precisely when c_ω is, that is, precisely when
  π₁(G)=0. The worked U(1) computation of §… is this cell, with c_ω the exponential covering."
  P1 §2.4.4: "The LES returns the topological invariant of the obstruction as a discrete group E";
  "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is the universal
  obstruction to lifting a G-bundle along ρ".

  At U(1): the cover is Bπ : BR → BU(1) (card 107) and the test object is the discrete
  K = ʃBU(1) ≃ K(ℤ,2) (card 108), as a constant family. The cell is restriction of maps along Bπ.
  • `cell-not-invertible`: it is not invertible (π₁U(1) = ℤ ≠ 0), because the shape unit BU(1) → K
    restricts to a constant map on BR (ʃBR = ∗), while it is not itself constant.
  • `E-nontrivial`: the extracted E := π₀ fib(cell) over the constant map has two distinct
    elements, the trivial one and the class of the shape unit (P1's id_{π₁G}).
  E ≅ ℤ itself is not formalized: it needs π₀(K(ℤ,2) →∙ K(ℤ,2)) ≅ Hom(ℤ, ℤ), which is not in
  agda/cubical v0.9 (card 124).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.Nat using (znots)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso)
open import Cubical.HITs.Nullification
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1 ; ΩEM₁Iso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.TowerContexts using (Fam ; res)
open import SRFormal.Cohesion.TowerCells using (cell ; invertibleAt)

module SRFormal.Cohesion.ExtractE
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU ; Bπ)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃ ; y₀ ; ʃBU≃∙K₂ ; ʃBR-isContr)

private
  S = Line Rring

-- the test object: K = ʃBU(1) ≃ K(ℤ,2), discrete, as a constant family over BU(1)
K : Type
K = ʃ BU

Kfam : Fam BU
Kfam _ = K

-- the shape unit
σ : BU → K
σ = ∣_∣

------------------------------------------------------------------------
-- K(ℤ,2) is not contractible

private
  ℤ-not-contr : ¬ isContr ℤ
  ℤ-not-contr c = znots (injPos (isContr→isProp c (pos 0) (pos 1)))

K-not-contr : ¬ isContr K
K-not-contr c = ℤ-not-contr cℤ
  where
  cEM : isContr (EM ℤAbGroup 2)
  cEM = isOfHLevelRespectEquiv 0 (invEquiv (fst ʃBU≃∙K₂)) c
  cEM1 : isContr (EM ℤAbGroup 1)
  cEM1 = isOfHLevelRespectEquiv 0 (invEquiv (EM≃ΩEM+1 {G = ℤAbGroup} 1))
    (isProp→isContrPath (isContr→isProp cEM) _ _)
  cℤ : isContr ℤ
  cℤ = isOfHLevelRespectEquiv 0 (isoToEquiv (ΩEM₁Iso (AbGroup→Group ℤAbGroup)))
    (isProp→isContrPath (isContr→isProp cEM1) embase embase)

------------------------------------------------------------------------
-- The shape unit restricts to a constant map on BR

private
  ʃBπ : ʃ BR → K
  ʃBπ = rec (isNull-Null S) (λ y → ∣ Bπ y ∣)

res-σ : res Bπ Kfam σ ≡ (λ _ → y₀)
res-σ = funExt λ y → cong ʃBπ (isContr→isProp ʃBR-isContr ∣ y ∣ ∣ embase ∣)

-- if the shape unit were constant, K would be contractible
private
  σ-const→contr : σ ≡ (λ _ → y₀) → isContr K
  σ-const→contr p = y₀ , λ z → sym (all z)
    where
    all : (z : K) → z ≡ y₀
    all = elim (λ _ → isNull≡ (isNull-Null S)) (λ x → funExt⁻ p x)

-- **the intrinsic cell at U(1) is not invertible** (π₁U(1) = ℤ ≠ 0)
cell-not-invertible : ¬ invertibleAt Bπ Kfam
cell-not-invertible h = K-not-contr (σ-const→contr σ≡)
  where
  E : (BU → K) ≃ (BR → K)
  E = cell Bπ Kfam , h
  σ≡ : σ ≡ (λ _ → y₀)
  σ≡ = sym (retEq E σ) ∙ cong (invEq E) res-σ ∙ retEq E (λ _ → y₀)

------------------------------------------------------------------------
-- The extracted invariant E = π₀ fib(cell) over the constant map

E : Type
E = ∥ fiber (cell Bπ Kfam) (λ _ → y₀) ∥₂

e₀ e₁ : E
e₀ = ∣ (λ _ → y₀) , refl ∣₂
e₁ = ∣ σ , res-σ ∣₂            -- the class of the shape unit: P1's id_{π₁G}

-- **E is non-trivial**
E-nontrivial : ¬ (e₁ ≡ e₀)
E-nontrivial p = PT.rec ⊥.isProp⊥ (λ q → K-not-contr (σ-const→contr (cong fst q)))
  (Iso.fun PathIdTrunc₀Iso p)
