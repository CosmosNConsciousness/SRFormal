{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Connected crisp types with discrete loops are discrete (Stage 13; card 105).
  [Sh] = Shulman, arXiv:1509.07584v3; [My] = Myers, arXiv:2106.15390v2.

  • ♭ preserves 0-connectedness of crisp types ([Sh] Cor 6.7 at n = 0, the case [My] Lemma 2.1.4
    uses: "‖♭BG‖₀ = ♭‖BG‖₀").
  • If X is crisp and 0-connected, and x₀ :: X has crisply discrete loops x₀ ≡ x₀, then X is
    crisply discrete. This follows the pattern of [My] Lemma 2.1.4 (♭BG deloops ♭G, and the
    counits correspond), and concludes with card 95's `connected-ΩEquiv→Equiv`.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Truncation as T using (hLevelTrunc ; ∣_∣ₕ ; isOfHLevelTrunc ; propTruncTrunc1Iso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn ; connected-ΩEquiv→Equiv)

module SRFormal.Cohesion.FlatConn (@♭ J♭crisp : J♭Crisp) (@♭ ∥∥crisp : ∥∥Crisp) where

open import SRFormal.Cohesion.FlatPath J♭crisp using (con≡ ; cong-ε-isEquiv)

module _ {@♭ ℓ : Level} {@♭ X : Type ℓ} where

  -- a crisp mere identification of crisp points gives one of their images in ♭X
  con-∥≡∥ : {@♭ u v : X} (@♭ c : ∥ u ≡ v ∥₁) → ∥ con u ≡ con v ∥₁
  con-∥≡∥ {u} {v} c =
    Iso.inv propTruncTrunc1Iso
      (fst (∥∥crisp 1 (λ _ → hLevelTrunc 1 (con u ≡ con v)) (λ _ → isOfHLevelTrunc 1)
                      (λ p → ∣ con≡ p ∣ₕ))
           (Iso.fun propTruncTrunc1Iso c))

  -- ♭ preserves 0-connectedness of crisp types ([Sh] Cor 6.7, n = 0)
  ♭-Conn : (@♭ connX : Conn X) → Conn (♭ X)
  ♭-Conn connX x y =
    ♭-ind (λ x → ∥ x ≡ y ∥₁)
      (λ u → ♭-ind (λ y → ∥ con u ≡ y ∥₁) (λ w → con-∥≡∥ (connX u w)) y) x

  -- **a crisp 0-connected type with crisply discrete loops is crisply discrete**
  conn-discrete : (@♭ x₀ : X) (@♭ connX : Conn X) → isEquiv (ε {A = x₀ ≡ x₀})
    → isEquiv (ε {A = X})
  conn-discrete x₀ connX dΩ =
    connected-ΩEquiv→Equiv ε (con x₀) (♭-Conn connX) connX (cong-ε-isEquiv x₀ x₀ dΩ)
