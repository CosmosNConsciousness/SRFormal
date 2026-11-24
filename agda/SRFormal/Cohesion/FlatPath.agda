{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Identifications in ♭ (Stage 13; card 105). [Sh] = Shulman, arXiv:1509.07584v3;
  [My] = Myers, arXiv:2106.15390v2.

  • con≡ : (@♭ p : u ≡ v) → con u ≡ con v, the map p ↦ p^{=♭} of [Sh] Cor 6.3, with
    (refl)^{=♭} = refl and ap_(−)♭ (p^{=♭}) = p.
  • [Sh] Thm 6.1: (con u ≡ con v) ≃ ♭(u ≡ v), by encode–decode.
  • [My] Lemma 2.1.3: under this equivalence, cong ε corresponds to the counit ε of ♭(u ≡ v).
    So ε is an equivalence on loops at con u exactly when u ≡ u is crisply discrete.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms

module SRFormal.Cohesion.FlatPath (@♭ J♭crisp : J♭Crisp) where

------------------------------------------------------------------------
-- p ↦ p^{=♭}  ([Sh] Cor 6.3)

con≡ : {@♭ ℓ : Level} {@♭ A : Type ℓ} {@♭ u v : A} (@♭ p : u ≡ v) → con u ≡ con v
con≡ {A = A} {u} {v} p = fst (J♭crisp (λ u v _ → con u ≡ con v) (λ _ → refl)) u v p

con≡-refl : {@♭ ℓ : Level} {@♭ A : Type ℓ} (@♭ u : A) → con≡ (refl {x = u}) ≡ refl
con≡-refl {A = A} u = snd (J♭crisp (λ u v _ → con u ≡ con v) (λ _ → refl)) u

-- ap_(−)♭ (p^{=♭}) = p  ([Sh] Cor 6.3)
ε-con≡ : {@♭ ℓ : Level} {@♭ A : Type ℓ} {@♭ u v : A} (@♭ p : u ≡ v) → cong ε (con≡ p) ≡ p
ε-con≡ {A = A} {u} {v} p =
  fst (J♭crisp (λ u v p → cong ε (con≡ p) ≡ p) (λ u → cong (cong ε) (con≡-refl u))) u v p

-- crisp transport is the identity on refl
tr♭-refl : {@♭ ℓ ℓ' : Level} {@♭ B : Type ℓ} (@♭ C : (@♭ z : B) → Type ℓ') (@♭ u : B) (c : C u)
  → tr♭ J♭crisp C (refl {x = u}) c ≡ c
tr♭-refl C u c i = snd (J♭crisp (λ u v _ → C u → C v) (λ _ c → c)) u i c

------------------------------------------------------------------------
-- (con u ≡ con v) ≃ ♭(u ≡ v)  ([Sh] Thm 6.1)

module _ {@♭ ℓ : Level} {@♭ A : Type ℓ} where

  code : (@♭ u : A) → ♭ A → Type ℓ
  code u = ♭-ind (λ _ → Type ℓ) (λ w → ♭ (u ≡ w))

  encode : (@♭ u : A) (x : ♭ A) → con u ≡ x → code u x
  encode u x p = subst (code u) p (con refl)

  decode : (@♭ u : A) (x : ♭ A) → code u x → con u ≡ x
  decode u = ♭-ind (λ x → code u x → con u ≡ x)
                   (λ w c → ♭-ind (λ _ → con u ≡ con w) (λ p → con≡ p) c)

  decode-encode : (@♭ u : A) (x : ♭ A) (p : con u ≡ x) → decode u x (encode u x p) ≡ p
  decode-encode u x p = J (λ x p → decode u x (encode u x p) ≡ p)
    (cong (decode u (con u)) (substRefl {B = code u} (con refl)) ∙ con≡-refl u) p

  encode-decode : (@♭ u : A) (x : ♭ A) (c : code u x) → encode u x (decode u x c) ≡ c
  encode-decode u = ♭-ind (λ x → (c : code u x) → encode u x (decode u x c) ≡ c)
    (λ w → ♭-ind (λ c → encode u (con w) (decode u (con w) c) ≡ c)
      (λ p → fst (J♭crisp (λ u w p → encode u (con w) (con≡ p) ≡ con p)
                          (λ u → cong (encode u (con u)) (con≡-refl u)
                               ∙ substRefl {B = code u} (con refl))) u w p))

  -- [Sh] Thm 6.1
  flat-path : (@♭ u v : A) → Iso (con u ≡ con v) (♭ (u ≡ v))
  Iso.fun (flat-path u v) = encode u (con v)
  Iso.inv (flat-path u v) = decode u (con v)
  Iso.rightInv (flat-path u v) = encode-decode u (con v)
  Iso.leftInv (flat-path u v) = decode-encode u (con v)

  -- [My] Lemma 2.1.3: cong ε is ε after the equivalence
  ε-decode : (@♭ u v : A) (c : ♭ (u ≡ v)) → cong ε (decode u (con v) c) ≡ ε c
  ε-decode u v = ♭-ind _ (λ p → ε-con≡ p)

  cong-ε-is-ε : (@♭ u v : A) (p : con u ≡ con v) → cong ε p ≡ ε (encode u (con v) p)
  cong-ε-is-ε u v p =
    cong (cong ε) (sym (decode-encode u (con v) p)) ∙ ε-decode u v (encode u (con v) p)

  -- ε is an equivalence on loops at con u iff it is one on ♭(u ≡ u)
  cong-ε-isEquiv : (@♭ u v : A) → isEquiv (ε {A = u ≡ v}) → isEquiv {A = con u ≡ con v} (cong ε)
  cong-ε-isEquiv u v h =
    subst isEquiv (funExt λ p → sym (cong-ε-is-ε u v p))
      (snd (compEquiv (isoToEquiv (flat-path u v)) (_ , h)))
