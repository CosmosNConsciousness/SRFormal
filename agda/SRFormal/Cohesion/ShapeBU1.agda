{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The shape of BU(1) is K(ℤ,2) (Stage 13, target (a2); card 108).

  U(1) = R/ℤ is the quotient group of the line (card 107), and BU(1) = EM₁ U(1). [My] = Myers,
  arXiv:2106.15390v2, states ʃBU(1) ≃ B²ℤ as a known fact about smooth stacks (§1.5, p. 16) and
  does not prove it synthetically. The proof here is synthetic, from the axioms, and avoids
  Myers' "good fibrations" paper (docs/CohesivePlan.md §3, (a2)):
  1. BR is ʃ-connected: the inclusion of its base point has fibres merely R, and ʃR = 1.
  2. The fibres of Bπ : BR → BU(1) are merely F₀ ≃ Bℤ (card 107), which is discrete.
  3. BAut F₀ is discrete: it is crisp and connected, and its loops F₀ ≃ F₀ are discrete
     (card 105, `conn-discrete`). So the fibre family descends along σ : BU(1) → ʃBU(1).
  4. Descent (card 107, NullLemmas) gives Σ (y : ʃBU(1)) G y ≃ ʃBR ≃ 1. So the loops of
     ʃBU(1) are F₀ ≃ Bℤ (fundamental theorem of identity types).
  5. EM recognition (card 96): ʃBU(1) is 1-connected and 2-truncated with π₂ ≅ ℤ, so it is
     K(ℤ,2).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Equiv.PathSplit using (fromIsEquiv)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base ; isGroupoidS¹)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop)
open import Cubical.HITs.Nullification
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅ℤ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.NullLemmas
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn ; EM₁-recognition ; EM-recognition)
open import SRFormal.DeloopingNonAbelian using (π₁BE)

module SRFormal.Cohesion.ShapeBU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.Discrete J♭crisp S¹crisp using (isEquiv-εS¹)
open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (conn-discrete)
open import SRFormal.Cohesion.U1Group Rring char0 using (R ; G ; U1)
open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU ; Bπ ; F₀ ; F₀∙ ; Bℤ≃∙F₀)

private
  S : Unit → Type
  S = Line Rring

  0R : R
  0R = CommRingStr.0r (snd Rring)

-- the shape modality
ʃ : {ℓ : Level} → Type ℓ → Type ℓ
ʃ X = Null S X

------------------------------------------------------------------------
-- Discreteness facts

private
  -- propositions are discrete (R is inhabited)
  isNullProp : {ℓ : Level} {P : Type ℓ} → isProp P → isNull S P
  isNullProp pP _ = fromIsEquiv _ (isoToIsEquiv (iso _ (λ f → f 0R) (λ f → funExt λ r → pP _ _) (λ _ → refl)))

  -- S¹ is discrete (card 105 and R♭)
  S¹-null : isNull S S¹
  S¹-null = r♭→ S¹ isEquiv-εS¹

  -- Bℤ ≃ S¹ (card 95)
  Bℤ≃S¹ : EM₁ ℤGroup ≃ S¹
  Bℤ≃S¹ = fst (EM₁-recognition ℤGroup (S₊∙ 1) (sphereConnected 1) isGroupoidS¹ (πₙSⁿ≅ℤ 0))

  F₀≃S¹ : F₀ ≃ S¹
  F₀≃S¹ = compEquiv (invEquiv (fst Bℤ≃∙F₀)) Bℤ≃S¹

  F₀-null : isNull S F₀
  F₀-null = equivPreservesIsNull (invEquiv F₀≃S¹) S¹-null

------------------------------------------------------------------------
-- BAut F₀ is discrete

BAut : Type₁
BAut = Σ[ X ∈ Type ] ∥ X ≃ F₀ ∥₁

private
  b₀ : BAut
  b₀ = F₀ , ∣ idEquiv F₀ ∣₁

  BAut-path : (X Y : BAut) → (fst X ≡ fst Y) ≃ (X ≡ Y)
  BAut-path X Y = Σ≡PropEquiv (λ _ → PT.squash₁)

  BAut-Conn : Conn BAut
  BAut-Conn X Y =
    PT.map2 (λ e f → equivFun (BAut-path X Y) (ua (compEquiv e (invEquiv f)))) (snd X) (snd Y)

  Ωb₀≃ : (b₀ ≡ b₀) ≃ (F₀ ≃ F₀)
  Ωb₀≃ = compEquiv (invEquiv (BAut-path b₀ b₀)) univalence

  Ωb₀-null : isNull S (b₀ ≡ b₀)
  Ωb₀-null = equivPreservesIsNull (invEquiv Ωb₀≃) (isNullEquiv F₀-null F₀-null)

BAut-null : isNull S BAut
BAut-null = r♭→ BAut (conn-discrete b₀ BAut-Conn (r♭← (b₀ ≡ b₀) Ωb₀-null))

------------------------------------------------------------------------
-- The fibre family of Bπ and its descent to ʃBU(1)

private
  ConnBU : Conn BU
  ConnBU = isConnected→Conn 0 (isConnectedEM₁ U1)

  fib-mere : (x : BU) → ∥ fiber Bπ x ≃ F₀ ∥₁
  fib-mere = EM₁.elimProp U1 (λ _ → PT.squash₁) ∣ idEquiv F₀ ∣₁

  Fam : BU → BAut
  Fam x = fiber Bπ x , fib-mere x

  Ĝ : ʃ BU → BAut
  Ĝ = rec BAut-null Fam

  𝒢 : ʃ BU → Type
  𝒢 y = fst (Ĝ y)

  𝒢-mere : (y : ʃ BU) → ∥ 𝒢 y ≃ F₀ ∥₁
  𝒢-mere y = snd (Ĝ y)

  𝒢-null : (y : ʃ BU) → isNull S (𝒢 y)
  𝒢-null y = PT.rec isPropIsNull (λ e → equivPreservesIsNull (invEquiv e) F₀-null) (𝒢-mere y)

  -- the total space of the fibres is BR
  totalBR-iso : Iso (Σ BU (fiber Bπ)) BR
  Iso.fun totalBR-iso p = fst (snd p)
  Iso.inv totalBR-iso y = Bπ y , y , refl
  Iso.rightInv totalBR-iso y = refl
  Iso.leftInv totalBR-iso (x , y , p) = ΣPathP (p , ΣPathP (refl , λ i j → p (i ∧ j)))

  totalBR : Σ BU (fiber Bπ) ≃ BR
  totalBR = isoToEquiv totalBR-iso

  -- BR is ʃ-connected: its base point has fibres merely R
  ΩBR≃R : (Path BR embase embase) ≃ R
  ΩBR≃R = isoToEquiv (ΩEM₁Iso G)

  pt-fib-conn : (x : BR) → isNullConn S (fiber (λ (_ : Unit) → embase) x)
  pt-fib-conn = EM₁.elimProp G (λ _ → isPropIsContr)
    (isOfHLevelRespectEquiv 0 (nullPreservesEquiv S (compEquiv fibEq ΩBR≃R ⁻¹ᵉ'))
      (generatorsConnected S tt))
    where
    _⁻¹ᵉ' : {A B : Type} → A ≃ B → B ≃ A
    e ⁻¹ᵉ' = invEquiv e
    fibEq : fiber (λ (_ : Unit) → embase) embase ≃ Path BR embase embase
    fibEq = isoToEquiv (iso snd (λ p → tt , p) (λ _ → refl) (λ _ → refl))

  ʃBR-contr : isContr (ʃ BR)
  ʃBR-contr = isOfHLevelRespectEquiv 0 (_ , null-equiv S (λ (_ : Unit) → embase) pt-fib-conn)
                (NullPreservesContr isContrUnit)

  -- Σ (y : ʃBU(1)) 𝒢 y is contractible
  total-contr : isContr (Σ (ʃ BU) 𝒢)
  total-contr = isOfHLevelRespectEquiv 0
    (compEquiv (invEquiv (nullPreservesEquiv S totalBR)) (descent S 𝒢 𝒢-null)) ʃBR-contr

------------------------------------------------------------------------
-- The loops of ʃBU(1)

y₀ : ʃ BU
y₀ = ∣ embase ∣

ʃBU∙ : Pointed ℓ-zero
ʃBU∙ = ʃ BU , y₀

private
  g₀ : 𝒢 y₀
  g₀ = embase , refl

  path≃𝒢 : (y : ʃ BU) → (y₀ ≡ y) ≃ 𝒢 y
  path≃𝒢 = recognizeId 𝒢 g₀ total-contr

  -- (Ω ʃBU(1), refl) ≃∙ F₀∙
  ΩʃBU≃∙F₀ : Ω ʃBU∙ ≃∙ F₀∙
  ΩʃBU≃∙F₀ = path≃𝒢 y₀ , transportRefl g₀

  path-mere : (y : ʃ BU) → ∥ (y₀ ≡ y) ≃ F₀ ∥₁
  path-mere y = PT.map (compEquiv (path≃𝒢 y)) (𝒢-mere y)

  F₀-conn : isConnected 2 F₀
  F₀-conn = isConnectedRetractFromIso 2 (equivToIso (invEquiv (fst Bℤ≃∙F₀))) (isConnectedEM₁ ℤGroup)

  F₀-gpd : isGroupoid F₀
  F₀-gpd = isOfHLevelRespectEquiv 3 (invEquiv F₀≃S¹) isGroupoidS¹

  ʃBU-conn : isConnected 3 (ʃ BU)
  ʃBU-conn = isConnectedPoint2 2 y₀ λ y →
    PT.rec (isPropIsContr)
      (λ e → isConnectedRetractFromIso 2
               (compIso (iso snd (λ p → tt , p) (λ _ → refl) (λ _ → refl)) (equivToIso e)) F₀-conn)
      (path-mere y)

  -- every point is merely joined to y₀
  conn₀ : (x : ʃ BU) → ∥ y₀ ≡ x ∥₁
  conn₀ x = PT.map (λ e → invEq e (embase , refl)) (path-mere x)

  lvl₀ : (y : ʃ BU) → isOfHLevel 3 (y₀ ≡ y)
  lvl₀ y = PT.rec (isPropIsOfHLevel 3) (λ e → isOfHLevelRespectEquiv 3 (invEquiv e) F₀-gpd) (path-mere y)

  lvl : (x y : ʃ BU) → y₀ ≡ x → isOfHLevel 3 (x ≡ y)
  lvl x y p = J (λ x _ → isOfHLevel 3 (x ≡ y)) (lvl₀ y) p

  ʃBU-lvl : isOfHLevel 4 (ʃ BU)
  ʃBU-lvl x y = PT.rec (isPropIsOfHLevel 3) (lvl x y) (conn₀ x)

  -- π₂(ʃBU(1)) ≅ ℤ
  π₂ʃBU : GroupIso (πGr 1 ʃBU∙) (AbGroup→Group ℤAbGroup)
  π₂ʃBU =
    compGroupIso (invGroupIso (GrIso-πΩ-π 0))
    (compGroupIso (GroupEquiv→GroupIso (πIso ΩʃBU≃∙F₀ 0))
    (compGroupIso (GroupEquiv→GroupIso (πIso (invEquiv∙ Bℤ≃∙F₀) 0))
                  (invGroupIso (π₁BE ℤGroup))))

-- **ʃBU(1) ≃∙ K(ℤ,2)**
ʃBU≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU∙
ʃBU≃∙K₂ = EM-recognition ℤAbGroup 1 ʃBU∙ ʃBU-conn ʃBU-lvl π₂ʃBU

------------------------------------------------------------------------
-- Exported for Stage 16 (card 118)

F₀-isNull : isNull S F₀
F₀-isNull = F₀-null

ʃBR-isContr : isContr (ʃ BR)
ʃBR-isContr = ʃBR-contr

-- the hypotheses of card 97's halting form for ʃBU(1) (Stage 16, card 125)
ʃBU-isConnected : isConnected 3 (ʃ BU)
ʃBU-isConnected = ʃBU-conn

π₂ʃBU≅ℤ : GroupIso (πGr 1 ʃBU∙) (AbGroup→Group ℤAbGroup)
π₂ʃBU≅ℤ = π₂ʃBU
