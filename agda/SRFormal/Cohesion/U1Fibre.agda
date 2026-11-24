{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The fibre of BR → BU(1) is Bℤ (Stage 13; card 107).

  BR := EM₁ R (the additive group of the line) and BU(1) := EM₁ U(1), with U(1) = R/ℤ (card 107,
  U1Group). Bπ : BR → BU(1) is induced by the quotient π. Its fibre over the base point is
  pointed-equivalent to Bℤ = EM₁ ℤ, by the map z ↦ (Bι z, h z). The proof uses card 95's
  `connected-ΩEquiv→Equiv`: both sides are connected, and on loops the map is ℤ ≅ ker π.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.SetQuotients as SQ using ([_] ; squash/)
open import Cubical.HITs.SetQuotients.Properties using ([]surjective)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash ; emloop-comp ; emloop-1g)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Axioms using (fromℤ)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn ; connected-ΩEquiv→Equiv)

module SRFormal.Cohesion.U1Fibre
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  where

open import SRFormal.Cohesion.U1Group Rring char0

private
  ι : ℤ → R
  ι = fst ιhom

-- the deloopings
BR BU : Type
BR = EM₁ G
BU = EM₁ U1

Bπ : BR → BU
Bπ = EM₁.rec' G emsquash embase (λ r → emloop (π r)) (λ g h → emloop-comp U1 (π g) (π h))

Bι : EM₁ ℤGroup → BR
Bι = EM₁.rec' ℤGroup emsquash embase (λ n → emloop (ι n))
  (λ a b → cong emloop (IsGroupHom.pres· (snd ιhom) a b) ∙ emloop-comp G (ι a) (ι b))

-- the fibre of Bπ over the base point
F₀ : Type
F₀ = fiber Bπ embase

F₀∙ : Pointed ℓ-zero
F₀∙ = F₀ , (embase , refl)

private
  -- π ∘ ι = 0
  πι : (n : ℤ) → π (ι n) ≡ π (GroupStr.1g (snd G))
  πι n = snd (Iso.fun ker≅ℤ n)

  emloop-πι : (n : ℤ) → emloop (π (ι n)) ≡ refl
  emloop-πι n = cong emloop (πι n) ∙ emloop-1g U1

  h : (z : EM₁ ℤGroup) → Bπ (Bι z) ≡ embase
  h = EM₁.elimSet ℤGroup (λ _ → emsquash _ _) refl (λ n i j → emloop-πι n j i)

-- the map Bℤ → F₀
Φ : EM₁ ℤGroup → F₀
Φ z = Bι z , h z

------------------------------------------------------------------------
-- Loops in F₀ are ker π

-- the decoding ΩBR → R, kept opaque so that conversion checking never unfolds it
opaque
  dec : Path BR embase embase → R
  dec = Iso.fun (ΩEM₁Iso G)

  dec-emloop : (r : R) → dec (emloop r) ≡ r
  dec-emloop = Iso.rightInv (ΩEM₁Iso G)

  emloop-dec : (l : Path BR embase embase) → emloop (dec l) ≡ l
  emloop-dec = Iso.leftInv (ΩEM₁Iso G)

  decℤ : Path (EM₁ ℤGroup) embase embase → ℤ
  decℤ = Iso.fun (ΩEM₁Iso ℤGroup)

  decℤ-isEquiv : isEquiv decℤ
  decℤ-isEquiv = isoToIsEquiv (ΩEM₁Iso ℤGroup)

  emloop-decℤ : (q : Path (EM₁ ℤGroup) embase embase) → emloop (decℤ q) ≡ q
  emloop-decℤ = Iso.leftInv (ΩEM₁Iso ℤGroup)

  decU : Path BU embase embase → fst U1
  decU = Iso.fun (ΩEM₁Iso U1)

  emloop-decU : (s : Path BU embase embase) → emloop (decU s) ≡ s
  emloop-decU = Iso.leftInv (ΩEM₁Iso U1)

private
  -- step a: paths in the fibre
  stepA : Iso (Path F₀ (embase , refl) (embase , refl))
              (Σ[ l ∈ Path BR embase embase ] PathP (λ i → Bπ (l i) ≡ embase) refl refl)
  stepA = invIso ΣPathIsoPathΣ

  -- step b: a square with refl sides is a path to refl
  stepB : (l : Path BR embase embase)
    → Iso (PathP (λ i → Bπ (l i) ≡ embase) refl refl) (cong Bπ l ≡ refl)
  stepB l = iso (λ s j i → s i j) (λ t i j → t j i) (λ _ → refl) (λ _ → refl)

  -- step c: loops in BR are elements of R (ΩEM₁Iso)
  -- the fibres are propositions (BU is a groupoid), so the round trips are first-component paths
  isPropB : (l : Path BR embase embase) → isProp (cong Bπ l ≡ refl)
  isPropB l = emsquash _ _ _ _

  stepC : Iso (Σ[ l ∈ Path BR embase embase ] (cong Bπ l ≡ refl)) (Σ[ r ∈ R ] (emloop (π r) ≡ refl))
  Iso.fun stepC (l , b) = dec l , subst (λ l → cong Bπ l ≡ refl) (sym (emloop-dec l)) b
  Iso.inv stepC (r , b) = emloop r , b
  Iso.rightInv stepC (r , b) = Σ≡Prop (λ r → isPropB (emloop r)) (dec-emloop r)
  Iso.leftInv stepC (l , b) = Σ≡Prop isPropB (emloop-dec l)

  -- step d: emloop u ≡ refl iff u ≡ 0
  stepD : (r : R) → Iso (emloop (π r) ≡ refl) (π r ≡ π (GroupStr.1g (snd G)))
  stepD r = equivToIso (compEquiv (compPathrEquiv (sym (emloop-1g U1)))
                                  (invEquiv (congEquiv (isoToEquiv (invIso (ΩEM₁Iso U1))))))

  opaque
    ΩF₀≅ker : Iso (Path F₀ (embase , refl) (embase , refl)) ker
    ΩF₀≅ker = compIso stepA (compIso (Σ-cong-iso-snd stepB) (compIso stepC (Σ-cong-iso-snd stepD)))

    -- its first component is the class of the loop's projection to BR
    ΩF₀≅ker-fst : (p : Path F₀ (embase , refl) (embase , refl))
      → fst (Iso.fun ΩF₀≅ker p) ≡ dec (cong fst p)
    ΩF₀≅ker-fst p = refl

  -- on loops, Φ is ℤ ≅ ker π
  Φ-loop : (n : ℤ) → Iso.fun ΩF₀≅ker (cong Φ (emloop n)) ≡ Iso.fun ker≅ℤ n
  Φ-loop n = Σ≡Prop (λ _ → squash/ _ _) (ΩF₀≅ker-fst (cong Φ (emloop n)) ∙ dec-emloop (ι n))

  congΦ-isEquiv : isEquiv {A = Path (EM₁ ℤGroup) embase embase} (cong Φ)
  congΦ-isEquiv = subst isEquiv (sym (funExt λ q → cong (cong Φ) (sym (emloop-decℤ q)))) composite
    where
    k : ℤ → Path F₀ (embase , refl) (embase , refl)
    k n = cong Φ (emloop n)
    k≡ : (n : ℤ) → Iso.inv ΩF₀≅ker (Iso.fun ker≅ℤ n) ≡ k n
    k≡ n = cong (Iso.inv ΩF₀≅ker) (sym (Φ-loop n)) ∙ Iso.leftInv ΩF₀≅ker (k n)
    k-isEquiv : isEquiv k
    k-isEquiv = subst isEquiv (funExt k≡) (isoToIsEquiv (compIso ker≅ℤ (invIso ΩF₀≅ker)))
    composite : isEquiv (λ q → k (decℤ q))
    composite = snd (compEquiv (decℤ , decℤ-isEquiv) (k , k-isEquiv))

------------------------------------------------------------------------
-- F₀ is connected

private
  ConnBR : Conn BR
  ConnBR = isConnected→Conn 0 (isConnectedEM₁ G)

  pair : Bπ embase ≡ embase → F₀
  pair s = embase , s

  path-r : (r : R) → Path F₀ (embase , refl) (embase , emloop (π r))
  path-r r = ΣPathP (sym (emloop r) , λ i j → emloop (π r) (j ∨ ~ i))

  base-case : (s : Bπ embase ≡ embase) → ∥ Path F₀ (embase , refl) (embase , s) ∥₁
  base-case s = PT.map (λ { (r , e) → path-r r ∙ cong pair (cong emloop e ∙ emloop-decU s) }) (π-surj (decU s))

  to-base : (p : F₀) → ∥ (embase , refl) ≡ p ∥₁
  to-base (y , s) = EM₁.elimProp G {B = λ y → (s : Bπ y ≡ embase) → ∥ Path F₀ (embase , refl) (y , s) ∥₁}
    (λ _ → isPropΠ λ _ → PT.squash₁) base-case y s

  ConnF₀ : Conn F₀
  ConnF₀ p q = PT.map2 (λ a b → sym a ∙ b) (to-base p) (to-base q)

-- **the fibre of BR → BU(1) is Bℤ**
Bℤ≃∙F₀ : (EM₁ ℤGroup , embase) ≃∙ F₀∙
Bℤ≃∙F₀ = (Φ , connected-ΩEquiv→Equiv Φ embase (isConnected→Conn 0 (isConnectedEM₁ ℤGroup)) ConnF₀ congΦ-isEquiv)
         , refl
