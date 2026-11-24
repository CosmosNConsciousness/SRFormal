{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The shape of the circle R/ℤ is S¹ (Stage 13, target (a1); card 106).

  [Sh] Shulman, arXiv:1509.07584v3, Def 9.1: "The topological circle 𝕊¹ is the (homotopy)
  coequalizer of the pair of maps id, +1 : ℝ ⇉ ℝ … We might write this as 𝕊¹ :≡ ℝ/ℤ."
  [Sh] Thm {R♭} 9.17: "ʃ𝕊¹ = S¹." Here ℝ is the line R of the axioms: a commutative ring with
  Kock–Lawvere, not the Dedekind reals (docs/CohesivePlan.md, decision 1).

  ʃ is nullification at R (the library's `Null`). The proof is [Sh]'s:
  • ʃ is left adjoint to the inclusion of R-null types (`NullRecEquiv`; [Sh] Thm 9.14);
  • ʃR is contractible (`generatorsConnected`; [Sh] Cor 9.10/9.11);
  • S¹ is R-null: crisply discrete (card 105; [Sh] Thm 6.21) plus real cohesion (R♭).
  Maps out of R/ℤ into an R-null B are pairs (b, b ≡ b), which are maps out of S¹.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.PathSplit
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; IsoFunSpaceS¹)
open import Cubical.Foundations.Equiv.Properties using (isEquiv[equivFunA≃B∘f]→isEquiv[f] ; congEquiv)
open import Cubical.HITs.Nullification
  using (Null ; ∣_∣ ; isNull ; isNull≡ ; isNull-Null ; NullRecEquiv ; generatorsConnected ; rec)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.CoeqSet using (Coeq ; [_] ; shift)

module SRFormal.Cohesion.ShapeCircle
  (@♭ J♭crisp : J♭Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  where

open import SRFormal.Cohesion.Discrete J♭crisp S¹crisp using (isEquiv-εS¹)

private
  R : Type
  R = fst Rring
open CommRingStr (snd Rring) using (0r ; 1r ; _+_)

-- the shape modality: nullification at the line ([Sh] Def 9.6; [My] §1.5)
ʃ : Type → Type
ʃ X = Null (Line Rring) X

-- discrete = R-null ([Sh] Def 8.2, with the generator R)
isDiscrete : Type → Type
isDiscrete X = isNull (Line Rring) X

-- ʃR is contractible ([Sh] Cor 9.10, 9.11)
ʃR-contr : isContr (ʃ R)
ʃR-contr = generatorsConnected (Line Rring) tt

-- maps from R into a discrete type are constant
const-equiv : {B : Type} → isDiscrete B → isEquiv (λ (b : B) (_ : R) → b)
const-equiv nB = toIsEquiv _ (nB tt)

-- S¹ is discrete: crisply discrete (card 105) and real cohesion
S¹-discrete : isDiscrete S¹
S¹-discrete = r♭→ S¹ isEquiv-εS¹

------------------------------------------------------------------------
-- The circle R/ℤ: the coequalizer of id, (+1) : R ⇉ R  ([Sh] Def 9.1)

-- (the general coequalizer `Coeq` is in CoeqSet, which proves it a set: [Sh] Thm 9.2)
R/ℤ : Type
R/ℤ = Coeq (λ r → r + 1r)

-- the map to the homotopical circle
q : R/ℤ → S¹
q [ r ] = base
q (shift r i) = loop i

-- maps out of R/ℤ: pairs (g : R → B, g r ≡ g (r + 1))
module _ {B : Type} where

  coeqIso : Iso (R/ℤ → B) (Σ[ g ∈ (R → B) ] ((r : R) → g r ≡ g (r + 1r)))
  Iso.fun coeqIso f = (λ r → f [ r ]) , (λ r → cong f (shift r))
  Iso.inv coeqIso (g , h) [ r ] = g r
  Iso.inv coeqIso (g , h) (shift r i) = h r i
  Iso.rightInv coeqIso (g , h) = refl
  Iso.leftInv coeqIso f = funExt λ { [ r ] → refl ; (shift r i) → refl }

-- for discrete B, precomposition with q is an equivalence (S¹ → B) ≃ (R/ℤ → B)
module _ {B : Type} (nB : isDiscrete B) where

  private
    -- (b ≡ b) ≃ (R → b ≡ b), since b ≡ b is discrete
    loops : (b : B) → (b ≡ b) ≃ (R → b ≡ b)
    loops b = (λ l _ → l) , const-equiv (isNull≡ nB)

    chain : (S¹ → B) ≃ (R/ℤ → B)
    chain =
      compEquiv (isoToEquiv IsoFunSpaceS¹)
      (compEquiv (Σ-cong-equiv-snd loops)
      (compEquiv (Σ-cong-equiv ((λ b _ → b) , const-equiv nB) (λ b → idEquiv _))
                 (invEquiv (isoToEquiv coeqIso))))

    chain-is-precomp : (f : S¹ → B) → equivFun chain f ≡ f ∘ q
    chain-is-precomp f = funExt λ { [ r ] → refl ; (shift r i) → refl }

  precomp-q : isEquiv (λ (f : S¹ → B) → f ∘ q)
  precomp-q = subst isEquiv (funExt chain-is-precomp) (snd chain)

------------------------------------------------------------------------
-- A map between discrete types inducing equivalences on maps into every discrete type is an
-- equivalence (Yoneda in the subuniverse of discrete types)

module _ {X Y : Type} (f : X → Y) (nX : isDiscrete X) (nY : isDiscrete Y)
         (pre : (B : Type) → isDiscrete B → isEquiv (λ (h : Y → B) → h ∘ f)) where

  private
    eX : (Y → X) ≃ (X → X)
    eX = _ , pre X nX
    eY : (Y → Y) ≃ (X → Y)
    eY = _ , pre Y nY
    g : Y → X
    g = invEq eX (idfun X)
    gf : g ∘ f ≡ idfun X
    gf = secEq eX (idfun X)
    fg : f ∘ g ≡ idfun Y
    fg = invEq (congEquiv eY) (cong (f ∘_) gf)

  discrete-yoneda : isEquiv f
  discrete-yoneda = isoToIsEquiv (iso f g (funExt⁻ fg) (funExt⁻ gf))

------------------------------------------------------------------------
-- **ʃ(R/ℤ) ≃ S¹**  ([Sh] Thm {R♭} 9.17)

φ : ʃ R/ℤ → S¹
φ = rec S¹-discrete q

private
  precomp-φ : (B : Type) → isDiscrete B → isEquiv (λ (h : S¹ → B) → h ∘ φ)
  precomp-φ B nB =
    isEquiv[equivFunA≃B∘f]→isEquiv[f] (λ (h : S¹ → B) → h ∘ φ) (NullRecEquiv nB) (precomp-q nB)

ʃR/ℤ≃S¹ : ʃ R/ℤ ≃ S¹
ʃR/ℤ≃S¹ = φ , discrete-yoneda φ (isNull-Null (Line Rring)) S¹-discrete precomp-φ

-- pointed: the class of 0 goes to the base point
ʃR/ℤ≃S¹-pt : equivFun ʃR/ℤ≃S¹ ∣ [ 0r ] ∣ ≡ base
ʃR/ℤ≃S¹-pt = refl
