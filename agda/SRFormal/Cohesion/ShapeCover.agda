{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  π₁ of ʃU(1) through the cover R → U(1) (Stage 13 (b); card 80, re-based).

  P1 §4.1: π₁(U(1)) ≅ ℤ through the cover ℝ → U(1): decode n to the n-fold loop, encode reads
  the winding off the cover, encode ∘ decode = id.

  Here U(1) = R/ℤ is the quotient group of card 107, and π₁(U(1)) is π₁ of its shape ʃU(1)
  (card 106). The cover is the quotient map π : R → U(1) itself:
  • its fibres are ker π ≃ ℤ-torsors, which are discrete, so the fibre family descends along
    σ : U(1) → ʃU(1) to a family 𝒢 (as in card 108, one level down);
  • the total space of 𝒢 is ʃR, which is contractible, so (y₀ ≡ y) ≃ 𝒢 y;
  • encode p is the end point of the lift of p starting at 0, i.e. transport in 𝒢 ("reads the
    winding off the cover"), and it is a group isomorphism Ω ʃU(1) ≅ ℤ;
  • decode n is the n-fold loop of the generator decode 1, whose lift from 0 ends at 1.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.GroupoidLaws using (rCancel ; assoc ; rUnit ; lUnit)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; _+_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; ΩS¹Isoℤ)
open import Cubical.HITs.SetQuotients as SQ using (squash/)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.NullLemmas using (descent)
open import SRFormal.EMRecognition using (Conn)

module SRFormal.Cohesion.ShapeCover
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
open import SRFormal.Cohesion.U1Group Rring char0 using (R ; G ; ιhom ; U1 ; π ; ker ; ker≅ℤ ; π-surj)

open CommRingStr (snd Rring) using (0r ; 1r ; -_ ; +Assoc ; +Comm ; +IdL ; +IdR ; +InvL ; +InvR)
  renaming (_+_ to _+R_)
open GroupStr (snd U1) using () renaming (_·_ to _·U_ ; ·IdR to ·IdRU)

private
  S : Unit → Type
  S = Line Rring

  ι : ℤ → R
  ι = fst ιhom

  U : Type
  U = fst U1

ʃ : Type → Type
ʃ X = Null S X

------------------------------------------------------------------------
-- The fibres of π are discrete ℤ-torsors

private
  S¹-null : isNull S S¹
  S¹-null = r♭→ S¹ isEquiv-εS¹

  ℤ-null : isNull S ℤ
  ℤ-null = equivPreservesIsNull (isoToEquiv ΩS¹Isoℤ) (isNull≡ S¹-null)

  ker-null : isNull S ker
  ker-null = equivPreservesIsNull (isoToEquiv ker≅ℤ) ℤ-null

  -- π (s + ι k) ≡ π s
  π-shift : (k : ℤ) (s : R) → π (s +R ι k) ≡ π s
  π-shift k s = cong (π s ·U_) (snd (Iso.fun ker≅ℤ k)) ∙ ·IdRU (π s)

  -- the fibre over π r is ker, by translation by r
  translate : (r : R) → fiber π (π r) ≃ ker
  translate r = isoToEquiv (iso
    (λ (s , h) → s +R (- r) , cong (_·U π (- r)) h ∙ cong π (+InvR r))
    (λ (t , k) → t +R r , cong (_·U π r) k ∙ cong π (+IdL r))
    (λ (t , k) → Σ≡Prop (λ _ → squash/ _ _) (sym (+Assoc t r (- r)) ∙ cong (t +R_) (+InvR r) ∙ +IdR t))
    (λ (s , h) → Σ≡Prop (λ _ → squash/ _ _) (sym (+Assoc s (- r) r) ∙ cong (s +R_) (+InvL r) ∙ +IdR s)))

  fib-mere : (u : U) → ∥ fiber π u ≃ ker ∥₁
  fib-mere u = PT.map (λ (r , p) → subst (λ u → fiber π u ≃ ker) p (translate r)) (π-surj u)

------------------------------------------------------------------------
-- BAut ker is discrete

BAut : Type₁
BAut = Σ[ X ∈ Type ] ∥ X ≃ ker ∥₁

private
  b₀ : BAut
  b₀ = ker , ∣ idEquiv ker ∣₁

  BAut-path : (X Y : BAut) → (fst X ≡ fst Y) ≃ (X ≡ Y)
  BAut-path X Y = Σ≡PropEquiv (λ _ → PT.squash₁)

  BAut-Conn : Conn BAut
  BAut-Conn X Y =
    PT.map2 (λ e f → equivFun (BAut-path X Y) (ua (compEquiv e (invEquiv f)))) (snd X) (snd Y)

  Ωb₀≃ : (b₀ ≡ b₀) ≃ (ker ≃ ker)
  Ωb₀≃ = compEquiv (invEquiv (BAut-path b₀ b₀)) univalence

  Ωb₀-null : isNull S (b₀ ≡ b₀)
  Ωb₀-null = equivPreservesIsNull (invEquiv Ωb₀≃) (isNullEquiv ker-null ker-null)

BAut-null : isNull S BAut
BAut-null = r♭→ BAut (conn-discrete b₀ BAut-Conn (r♭← (b₀ ≡ b₀) Ωb₀-null))

------------------------------------------------------------------------
-- The cover, descended to ʃU(1)

private
  Fam : U → BAut
  Fam u = fiber π u , fib-mere u

  Ĝ : ʃ U → BAut
  Ĝ = rec BAut-null Fam

-- the descended cover: 𝒢 ∣ u ∣ is the fibre of π over u
𝒢 : ʃ U → Type
𝒢 y = fst (Ĝ y)

private
  𝒢-null : (y : ʃ U) → isNull S (𝒢 y)
  𝒢-null y = PT.rec isPropIsNull (λ e → equivPreservesIsNull (invEquiv e) ker-null) (snd (Ĝ y))

  -- the total space of the fibres of π is R
  totalR : Σ U (fiber π) ≃ R
  totalR = isoToEquiv (iso (λ p → fst (snd p)) (λ r → π r , r , refl) (λ _ → refl)
    (λ (u , s , p) → ΣPathP (p , ΣPathP (refl , λ i j → p (i ∧ j)))))

-- **the total space of the cover is ʃR, which is contractible**
total≃ʃR : Σ (ʃ U) 𝒢 ≃ ʃ R
total≃ʃR = compEquiv (invEquiv (descent S 𝒢 𝒢-null)) (nullPreservesEquiv S totalR)

isContrTotal : isContr (Σ (ʃ U) 𝒢)
isContrTotal = isOfHLevelRespectEquiv 0 (invEquiv total≃ʃR) (generatorsConnected S tt)

------------------------------------------------------------------------
-- encode and decode

-- the base point: the class of 0, and the lift 0 over it
y₀ : ʃ U
y₀ = ∣ π 0r ∣

ʃU1∙ : Pointed ℓ-zero
ʃU1∙ = ʃ U , y₀

g₀ : 𝒢 y₀
g₀ = 0r , refl

-- the lift of a path starting at 0
liftP : {y : ʃ U} → y₀ ≡ y → 𝒢 y
liftP p = subst 𝒢 p g₀

private
  liftP≡ : (y : ʃ U) (p : y₀ ≡ y) → fst (recognizeId 𝒢 g₀ isContrTotal y) p ≡ liftP p
  liftP≡ y p = J {x = y₀} (λ y p → fst (recognizeId 𝒢 g₀ isContrTotal y) p ≡ liftP p)
    (JRefl {x = y₀} (λ x _ → 𝒢 x) g₀ ∙ sym (transportRefl {A = 𝒢 y₀} g₀)) p

  liftP-isEquiv : (y : ʃ U) → isEquiv (liftP {y})
  liftP-isEquiv y = subst isEquiv (funExt (liftP≡ y)) (snd (recognizeId 𝒢 g₀ isContrTotal y))

-- the coordinate of a point of the fibre over y₀, which is ker π ≅ ℤ; opaque, so that conversion
-- checking never unfolds ker≅ℤ
opaque
  coord : 𝒢 y₀ → ℤ
  coord = Iso.inv ker≅ℤ

  coord-isEquiv : isEquiv coord
  coord-isEquiv = isoToIsEquiv (invIso ker≅ℤ)

  -- the point is ι of its coordinate
  fst-coord : (g : 𝒢 y₀) → fst g ≡ ι (coord g)
  fst-coord g = cong fst (sym (Iso.rightInv ker≅ℤ g))

  -- a point over ι n has coordinate n
  coord-fst : (g : 𝒢 y₀) (n : ℤ) → fst g ≡ ι n → coord g ≡ n
  coord-fst g n e = cong (Iso.inv ker≅ℤ) (Σ≡Prop (λ _ → squash/ _ _) {u = g} {v = Iso.fun ker≅ℤ n} e) ∙ Iso.leftInv ker≅ℤ n

-- **encode reads the winding off the cover**: the coordinate of the lift
encode : y₀ ≡ y₀ → ℤ
encode p = coord (liftP p)

-- the lift is transport in the cover
liftP-is-transport : {y : ʃ U} (p : y₀ ≡ y) → liftP p ≡ transport (cong 𝒢 p) g₀
liftP-is-transport p = refl

-- kept opaque: comparing its inverse would otherwise evaluate the proof of equivalence
opaque
  Ωʃ≃ℤ : (y₀ ≡ y₀) ≃ ℤ
  Ωʃ≃ℤ = compEquiv (liftP , liftP-isEquiv y₀) (coord , coord-isEquiv)

  Ωʃ≃ℤ-fun : (p : y₀ ≡ y₀) → equivFun Ωʃ≃ℤ p ≡ encode p
  Ωʃ≃ℤ-fun p = refl

decode : ℤ → y₀ ≡ y₀
decode = invEq Ωʃ≃ℤ

encode-decode : (n : ℤ) → encode (decode n) ≡ n
encode-decode n = sym (Ωʃ≃ℤ-fun (decode n)) ∙ secEq Ωʃ≃ℤ n

decode-encode : (p : y₀ ≡ y₀) → decode (encode p) ≡ p
decode-encode p = cong decode (sym (Ωʃ≃ℤ-fun p)) ∙ retEq Ωʃ≃ℤ p

-- the lift of decode n from 0 ends at n
lift-decode : (n : ℤ) → fst (liftP (decode n)) ≡ ι n
lift-decode n = fst-coord (liftP (decode n)) ∙ cong ι (encode-decode n)

------------------------------------------------------------------------
-- encode is a group homomorphism: the deck action of ℤ

private
  -- ℤ acts on every fibre of 𝒢 by translation
  act : ℤ → (y : ʃ U) → 𝒢 y → 𝒢 y
  act k = elim (λ y → isNullΠ (λ _ → 𝒢-null y))
    (λ u (s , h) → s +R ι k , π-shift k s ∙ h)

  -- lifting commutes with the action
  lift-act : (k : ℤ) {y : ʃ U} (p : y₀ ≡ y) (g : 𝒢 y₀) → subst 𝒢 p (act k y₀ g) ≡ act k y (subst 𝒢 p g)
  lift-act k p g = J (λ y p → subst 𝒢 p (act k y₀ g) ≡ act k y (subst 𝒢 p g))
    (transportRefl _ ∙ cong (act k y₀) (sym (transportRefl {A = 𝒢 y₀} g))) p

  -- the fibre over y₀ is a ℤ-torsor: g = coord g · g₀
  torsor : (g : 𝒢 y₀) → g ≡ act (coord g) y₀ g₀
  torsor g = Σ≡Prop (λ _ → squash/ _ _) (fst-coord g ∙ sym (+IdL (ι (coord g))))

  ι-hom : (a b : ℤ) → ι (a + b) ≡ ι a +R ι b
  ι-hom = IsGroupHom.pres· (snd ιhom)

encode-hom : (p q : y₀ ≡ y₀) → encode (p ∙ q) ≡ encode p + encode q
encode-hom p q =
  coord-fst (liftP (p ∙ q)) (encode q + encode p) step ∙ ℤ.+Comm (encode q) (encode p)
  where
  path : liftP (p ∙ q) ≡ act (encode p) y₀ (act (encode q) y₀ g₀)
  path = substComposite 𝒢 p q g₀
       ∙ cong (subst 𝒢 q) (torsor (liftP p))
       ∙ lift-act (encode p) q g₀
       ∙ cong (act (encode p) y₀) (torsor (liftP q))
  step : fst (liftP (p ∙ q)) ≡ ι (encode q + encode p)
  step = cong fst path ∙ cong (_+R ι (encode p)) (+IdL _) ∙ sym (ι-hom (encode q) (encode p))

decode-hom : (a b : ℤ) → decode a ∙ decode b ≡ decode (a + b)
decode-hom a b = sym (decode-encode _)
  ∙ cong decode (encode-hom (decode a) (decode b) ∙ cong₂ _+_ (encode-decode a) (encode-decode b))

-- the generator, and decode n is its n-fold loop
gen : y₀ ≡ y₀
gen = decode (pos 1)

lift-gen : fst (liftP gen) ≡ ι (pos 1)
lift-gen = lift-decode (pos 1)

decode-zero : decode (pos zero) ≡ refl
decode-zero = cong decode (sym encode-refl) ∙ decode-encode refl
  where
  encode-refl : encode refl ≡ pos zero
  encode-refl = coord-fst (liftP refl) (pos zero) (cong fst (transportRefl {A = 𝒢 y₀} g₀))

decode-pos : (n : ℕ) → decode (pos (suc n)) ≡ decode (pos n) ∙ gen
decode-pos n = sym (decode-hom (pos n) (pos 1))

decode-neg : (n : ℕ) → decode (negsuc (suc n)) ≡ decode (negsuc n) ∙ decode (negsuc zero)
decode-neg n = sym (decode-hom (negsuc n) (negsuc zero))

decode-negsuc-zero : decode (negsuc zero) ≡ sym gen
decode-negsuc-zero =
  rUnit _ ∙ cong (decode (negsuc zero) ∙_) (sym (rCancel' gen))
  ∙ assoc _ _ _ ∙ cong (_∙ sym gen) (decode-hom (negsuc zero) (pos 1) ∙ decode-zero) ∙ sym (lUnit _)
  where
  rCancel' : (p : y₀ ≡ y₀) → p ∙ sym p ≡ refl
  rCancel' p = rCancel p
