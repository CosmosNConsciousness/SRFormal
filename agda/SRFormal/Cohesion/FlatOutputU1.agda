{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P1 Rem "The flat output and the charge are different data", at U(1) (Step 1; card 151).

  P1 (rem:flat-vs-charge): "The \emph{flat output} of a pass is the point $\sigma^{\flat}\in
  \infty\mathrm{Grpd}(\Pi X,\Gamma\widehat{\mathbb{E}}_\omega)$ just extracted, a map into the
  coefficient object $\Gamma(\flat\widehat{\mathbb{E}}_\omega)\simeq\Gamma\widehat{\mathbb{E}}_\omega$;
  for $\Pi X\simeq S^{1}$ and $\Omega^\infty\widehat{\mathbb{E}}_\omega\simeq\mathbf{B}U(1)_{\mathrm{conn}}$
  its components form $\mathrm{Hom}(\pi_1(X),U(1))\cong U(1)$, the holonomy, a continuum. The
  \emph{charge} is the group $\pi_0(\Gau(P))\cong H^{1}(\Pi X;\mathbb{Z})$ … which is discrete."

  • `flat-output-classes`: ∥ S¹ → Γ(Ê) ∥₂ ≅ ♭U(1), with ΓÊ = ♭BU(1)_conn (Γ is ♭ on crisp data,
    card 128) ≃ K(♭U(1), 1) (card 128, `ΓÊ≃B♭U`), and ∥ S¹ → K(A,1) ∥₂ ≅ A (`EM1Classes`).
    ♭U(1) is U(1) with the discrete topology: P1's Hom(π₁X, U(1)) ≅ U(1).
  • The charge side, π₀(Gau(P)) ≅ H¹(ΠX; ℤ) ≅ ℤ, is cards 24, 82 (ʃU(1) ≃ S¹, π₀Map(S¹,ʃU(1)) ≅ ℤ).
  Non-vacuity: the two class sets are computed as different groups: the flat output's is ♭U(1)
  (here), the charge's is ℤ (cards 24, 82); and P1's "neither is a homotopy group of the other" is
  card 129 at π₂ (π₂(ΓÊ) = 0, π₂(ΠÊ) ≅ ℤ). That ♭U(1) has more than one element needs an element of
  the line outside ℤ, which the ring axioms do not provide; it is not claimed.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.EM1Classes using (S¹-classes-EM₁)

module SRFormal.Cohesion.FlatOutputU1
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

open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭Ab)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn)
open import SRFormal.Cohesion.FlatHolonomyJ J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (U1ab)
open import SRFormal.Cohesion.CoefficientTruncated J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (ΓÊ≃B♭U)

-- the flat discrete U(1)
♭U1 : Type
♭U1 = fst (♭Ab U1ab)

-- **the flat output's classes at ΠX ≃ S¹: Hom(π₁S¹, U(1)) ≅ U(1) (discrete)**
flat-output-classes : Iso ∥ (S¹ → ♭ BU1conn) ∥₂ ♭U1
flat-output-classes =
  compIso (setTruncIso (equivToIso (equivΠCod (λ _ → ΓÊ≃B♭U)))) (S¹-classes-EM₁ (♭Ab U1ab))
