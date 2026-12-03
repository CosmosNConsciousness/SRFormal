{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Def "The charge of a level" (def:spec) (item 4 after the review of #55–#58; card 195).

  P3: "Let $P\to X$ be the principal $G$-bundle underlying the synthesized state and
  $\Gau(P)=\Gamma(\mathrm{Ad}\,P)$ its smooth gauge group … The \emph{charge} of the level is
  $\mathrm{Spec}(\hat{\mathbb{E}}_\omega) := \pi_0\bigl(\Gau(P)\bigr)$ … When $G$ is abelian, or
  when $P$ is trivial, $\mathrm{Ad}\,P$ is trivial and $\Gau(P)=\mathrm{Map}(X,G)$, so that
  $\mathrm{Spec}(\hat{\mathbb{E}}_\omega)=[X,G]$ …"

  Internal reading: the group bundle Ad P is a type family over X, Γ(Ad P) its type of sections,
  and π₀ the set truncation.
  • `Spec Ad` = ∥ (x : X) → Ad x ∥₂.
  • `Spec-trivial`: for the constant family (Ad P trivial) Spec = [X, G] = ∥ X → G ∥₂ (by refl).
  • `Spec-is-H¹`: with G = K(ℤ,1), Spec is H¹(X; ℤ) by definition (cubical's coHom), at X = S¹.
  • `Spec-U1-S¹`: at the foundational U(1) level on X = S¹ (G ≃ K(ℤ,1) ≃ S¹), Spec ≅ ℤ, and as
    groups via H¹ (`Spec-U1-group`). These are card 82's results (P1 Lem large-gauge-charge),
    restated for this definition.
  Not formalized: smoothness of the gauge group, the principal bundle P itself, the group
  structure for a general Ad P.
-}
module SRFormal.ChargeOfLevel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.SetTruncation using (∥_∥₂)
open import Cubical.ZCohomology.Base using (coHom ; coHomK)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import SRFormal.LargeGauge using (π₀Map-S¹≅ℤ ; charge)

private variable ℓ ℓ' : Level

-- **P3 Def spec**: π₀ of the sections of the group bundle Ad P
Spec : {X : Type ℓ} (Ad : X → Type ℓ') → Type (ℓ-max ℓ ℓ')
Spec {X = X} Ad = ∥ ((x : X) → Ad x) ∥₂

-- "when P is trivial, Ad P is trivial and Gau(P) = Map(X,G), so that Spec = [X,G]"
Spec-trivial : (X : Type ℓ) (G : Type ℓ') → Spec {X = X} (λ _ → G) ≡ ∥ (X → G) ∥₂
Spec-trivial X G = refl

-- with G = K(ℤ,1) the charge is H¹(X; ℤ) by definition (X = S¹)
Spec-is-H¹ : coHom 1 (S₊ 1) ≡ Spec {X = S₊ 1} (λ _ → coHomK 1)
Spec-is-H¹ = refl

-- the foundational U(1) level on S¹ (U(1) modelled by its homotopy type S¹ ≃ K(ℤ,1); card 82)
Spec-U1-S¹ : Iso (Spec {X = S¹} (λ _ → S¹)) ℤ
Spec-U1-S¹ = π₀Map-S¹≅ℤ

Spec-U1-group : GroupIso (coHomGr 1 (S₊ 1)) ℤGroup
Spec-U1-group = charge
