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
  • `E≃ℤ`, `e₁↦1`: E ≃ ℤ, with the class of the shape unit going to 1. The fibre over the constant
    map is the type of pointed maps ʃBU(1) →∙ ʃBU(1) (maps BU(1) → K factor through ʃ, and on BR
    they are determined by one value, ʃBR = ∗), hence of pointed maps K(ℤ,2) →∙ K(ℤ,2), which
    SRFormal.EMMaps classifies by ℤ (≅ Hom(π₁U(1), π₁U(1)), identity ↦ 1).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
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
open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso ; setTruncIdempotent≃)
open import Cubical.HITs.Nullification.Properties using (NullRecEquiv)
open import Cubical.HITs.Nullification
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1 ; ΩEM₁Iso ; isHomogeneousEM)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.TowerContexts using (Fam ; res)
open import SRFormal.Cohesion.TowerCells using (cell ; invertibleAt)
open import SRFormal.EMMaps using (K₂→∙K₂≅ℤ ; isSetK₂→∙K₂ ; id↦1 ; conj ; conj-id)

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
  using (ʃ ; y₀ ; ʃBU∙ ; ʃBU≃∙K₂ ; ʃBR-isContr)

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

------------------------------------------------------------------------
-- E ≃ ℤ

private
  -- maps BR → K are determined by their value at the base point (ʃBR = ∗)
  evEquiv : (BR → K) ≃ K
  evEquiv = isoToEquiv (iso (λ h → h embase) (λ k _ → k) (λ _ → refl)
    λ h → funExt λ y → cong (rec (isNull-Null S) h) (isContr→isProp ʃBR-isContr ∣ embase ∣ ∣ y ∣))

  -- maps BU → K are maps ʃBU → K
  NR : (ʃ BU → K) ≃ (BU → K)
  NR = NullRecEquiv {S = S} {X = BU} (isNull-Null S)

  ΣNR : (ʃBU∙ →∙ ʃBU∙) ≃ (Σ[ f ∈ (BU → K) ] f embase ≡ y₀)
  ΣNR = Σ-cong-equiv-fst {B = λ f → f embase ≡ y₀} NR

  K₂ : Pointed ℓ-zero
  K₂ = EM∙ ℤAbGroup 2

-- ʃBU(1) ≃∙ K(ℤ,2) (card 108), kept opaque so that it is not unfolded
opaque
  eK : K₂ ≃∙ ʃBU∙
  eK = ʃBU≃∙K₂

-- the fibre over the constant map is the type of pointed self-maps of ʃBU(1); under this, the
-- shape unit is the identity
opaque
  fib≃ : fiber (cell Bπ Kfam) (λ _ → y₀) ≃ (ʃBU∙ →∙ ʃBU∙)
  fib≃ = compEquiv (Σ-cong-equiv-snd λ f → congEquiv evEquiv) (invEquiv ΣNR)

  fib≃-σ : fst (equivFun fib≃ (σ , res-σ)) ≡ (λ x → x)
  fib≃-σ = cong fst (retEq ΣNR ((λ x → x) , cong (λ h → h embase) res-σ))

  -- the trivial element (the constant map) is the constant pointed map (round of 9 December)
  fib≃-const : fst (equivFun fib≃ ((λ _ → y₀) , refl)) ≡ (λ _ → y₀)
  fib≃-const = cong fst (retEq ΣNR ((λ _ → y₀) , refl))

-- the fibre of the cell over the constant map is a set (Stage 19: exported)
isSetFib : isSet (fiber (cell Bπ Kfam) (λ _ → y₀))
isSetFib = isOfHLevelRespectEquiv 2 (invEquiv (compEquiv fib≃ (isoToEquiv (conj {A = K₂} {B = ʃBU∙} eK)))) isSetK₂→∙K₂

-- **E ≃ ℤ**
E≃ℤ : E ≃ ℤ
E≃ℤ = compEquiv (setTruncIdempotent≃ isSetFib)
  (compEquiv fib≃ (compEquiv (isoToEquiv (conj {A = K₂} {B = ʃBU∙} eK)) (isoToEquiv K₂→∙K₂≅ℤ)))

-- **the class of the shape unit (P1's id_{π₁G}) goes to 1**
e₁↦1 : equivFun E≃ℤ e₁ ≡ pos 1
e₁↦1 = cong (Iso.fun K₂→∙K₂≅ℤ)
    (conj-id {A = K₂} {B = ʃBU∙} eK (isHomogeneousEM {G = ℤAbGroup} 2) (equivFun fib≃ (σ , res-σ)) fib≃-σ)
  ∙ id↦1

-- the fibre itself is ℤ, and the shape unit goes to 1 (Stage 19: used by card 134)
fibℤ : fiber (cell Bπ Kfam) (λ _ → y₀) ≃ ℤ
fibℤ = compEquiv fib≃ (compEquiv (isoToEquiv (conj {A = K₂} {B = ʃBU∙} eK)) (isoToEquiv K₂→∙K₂≅ℤ))

fibℤ-σ : equivFun fibℤ (σ , res-σ) ≡ pos 1
fibℤ-σ = e₁↦1

------------------------------------------------------------------------
-- Step 2 of 3 December (card 188): the general extraction of `ExtractEGeneral` at U(1)

module _ where
  open import Cubical.Algebra.AbGroup using (AbGroupHom)
  open import Cubical.Algebra.Group.Morphisms using (GroupIso)
  open import Cubical.Homotopy.Connected using (isConnected ; isConnectedRetractFromIso)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.Homotopy.Group.Base using (πGr)
  open import Cubical.HITs.Truncation as Tr using (∣_∣ₕ)
  open import Cubical.HITs.Nullification.Properties using (equivPreservesIsNull)
  open import SRFormal.EMCorollaries using (πAb)
  import SRFormal.ExtractEGeneral as G

  private
    ʃBR-conn4 : isConnected 4 (ʃ BR)
    ʃBR-conn4 = ∣ fst ʃBR-isContr ∣ₕ
      , Tr.elim (λ _ → isOfHLevelPath 4 (Tr.isOfHLevelTrunc 4) _ _) (λ y → cong ∣_∣ₕ (snd ʃBR-isContr y))

    ʃBU-conn3 : isConnected 3 (ʃ BU)
    ʃBU-conn3 = isConnectedRetractFromIso 3 (equivToIso (invEquiv (fst ʃBU≃∙K₂))) (isConnectedEM {G' = ℤAbGroup} 2)

    K₂-null : isNull S (EM ℤAbGroup 2)
    K₂-null = equivPreservesIsNull (invEquiv (fst ʃBU≃∙K₂)) (isNull-Null S)

  -- the new E at U(1): π₁ of the fibre of ʃBR → ʃBU(1) is π₂ʃBU(1) (≅ ℤ, card 108)
  U1-E≅π₂ : GroupIso (πGr 1 (G.ʃBG∙ S BR BU Bπ embase ʃBR-conn4 ʃBU-conn3))
                     (πGr 0 (G.fibʃq S BR BU Bπ embase ʃBR-conn4 ʃBU-conn3))
  U1-E≅π₂ = G.E≅π₂ S BR BU Bπ embase ʃBR-conn4 ʃBU-conn3

  -- π₀ hofib of the cell at the test object K(ℤ,2) ≅ Hom(π₂ʃBU(1), ℤ)
  U1-π₀hofib≅Hom : Iso (G.π₀hofib S BR BU Bπ embase ʃBR-conn4 ʃBU-conn3 ℤAbGroup K₂-null)
                       (AbGroupHom (πAb (G.ʃBG∙ S BR BU Bπ embase ʃBR-conn4 ʃBU-conn3) 0) ℤAbGroup)
  U1-π₀hofib≅Hom = G.π₀hofib≅Hom S BR BU Bπ embase ʃBR-conn4 ʃBU-conn3 ℤAbGroup K₂-null
