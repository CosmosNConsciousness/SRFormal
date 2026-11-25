{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The flat holonomy at U(1), first step (Stage 15, c5.3; card 117).

  P1 Rem. "The choice of section, and the flat holonomy": "For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the
  indexing of §…, J(X) = Hⁿ(X;ℝ)/Hⁿ(X;ℤ)."

  The synthetic route at n = 1 (card 117) starts from the loops of BU(1)_conn:
      Ω BU(1)_conn ≃ ker(d : U(1) → Λ¹) ≃ ♭U(1),
  the gauge transformations preserving a connection are the flat (locally constant) ones. The
  first equivalence is Ω commuting with fibres; the second is the exactness of (3.1.1) at U(1)
  (card 109, a cited hypothesis: ker d₀ = im (−)♭ and (−)♭ injective). The remaining steps are
  listed in card 117; they are not formalized.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emloop-1g)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.FibreGroups using (Ωfib≃)

module SRFormal.Cohesion.FlatHolonomyU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  (@♭ res : FormClassifiers.FormResolution Rring char0 D)
  where

open FormClassifiers Rring char0
open import SRFormal.Cohesion.U1Group Rring char0 using (U1)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (Λ¹ ; Bd ; BU1conn ; BU1conn∙)

private
  U : Type
  U = fst U1

  u₀ : U
  u₀ = GroupStr.1g (snd U1)

  d : U → L D 0
  d = d₀fun D

  d-1 : d u₀ ≡ 0L D 0
  d-1 = IsGroupHom.pres1 (snd (FormData.d₀ D))

  le = fst (snd res)

  ε-inj : (a b : ♭ U) → ε a ≡ ε b → a ≡ b
  ε-inj = fst le

  flat-in-ker : (a : ♭ U) → d (ε a) ≡ 0L D 0
  flat-in-ker = fst (snd le)

  ker-is-flat : (u : U) → d u ≡ 0L D 0 → ∥ fiber ε u ∥₁
  ker-is-flat = fst (snd (snd le))

  isSetU : isSet U
  isSetU = GroupStr.is-set (snd U1)

  fiberε-prop : (u : U) → isProp (fiber (ε {A = U}) u)
  fiberε-prop u (a , q) (b , r) = Σ≡Prop (λ _ → isSetU _ _) (ε-inj a b (q ∙ sym r))

-- **Ω BU(1)_conn ≃ ker d**: Ω commutes with the fibre of Bd
ΩBU1conn≃ker : fiber d (d u₀) ≃ Path BU1conn (embase , refl) (embase , refl)
ΩBU1conn≃ker = Ωfib≃ d Bd u₀ embase
  (invEquiv (isoToEquiv (ΩEM₁Iso U1)))
  (invEquiv (isoToEquiv (ΩEM₁Iso Λ¹)))
  (cong emloop d-1 ∙ emloop-1g Λ¹)
  (λ x → refl)

-- **ker d ≃ ♭U(1)**: (3.1.1) is exact at U(1)
ker≃♭U : fiber d (d u₀) ≃ ♭ U
ker≃♭U = isoToEquiv (iso from to sec ret)
  where
  to : ♭ U → fiber d (d u₀)
  to a = ε a , flat-in-ker a ∙ sym d-1

  pick : (w : fiber d (d u₀)) → fiber (ε {A = U}) (fst w)
  pick (u , p) = PT.rec (fiberε-prop u) (λ x → x) (ker-is-flat u (p ∙ d-1))

  from : fiber d (d u₀) → ♭ U
  from w = fst (pick w)

  sec : (a : ♭ U) → from (to a) ≡ a
  sec a = cong fst (fiberε-prop (ε a) (pick (to a)) (a , refl))

  ret : (w : fiber d (d u₀)) → to (from w) ≡ w
  ret w = Σ≡Prop (λ _ → GroupStr.is-set (snd Λ¹) _ _) (snd (pick w))

-- **Ω BU(1)_conn ≃ ♭U(1)**: the automorphisms of the trivial connection are the flat gauge
-- transformations
ΩBU1conn≃♭U : Path BU1conn (embase , refl) (embase , refl) ≃ ♭ U
ΩBU1conn≃♭U = compEquiv (invEquiv ΩBU1conn≃ker) ker≃♭U
