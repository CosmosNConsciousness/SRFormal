{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Discreteness and ♭ (Stage 13; card 105). [Sh] = Shulman, arXiv:1509.07584v3.

  • con≡ : (@♭ p : u ≡ v) → con u ≡ con v, the map p ↦ p^{=♭} of [Sh] Cor 6.3 (the decode of
    [Sh] Thm 6.1), with its computation rule and "ap_(−)♭ (p^{=♭}) = p".
  • ♭S¹ ≃ S¹: the counit ε : ♭S¹ → S¹ is an equivalence ([Sh] Cor 6.5), i.e. S¹ is crisply
    discrete ([Sh] Thm 6.21).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.S1 using (S¹ ; base ; loop)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms

module SRFormal.Cohesion.Discrete
  (@♭ J♭crisp : J♭Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  where

------------------------------------------------------------------------
-- p ↦ p^{=♭}  ([Sh] Thm 6.1, Cor 6.3)

con≡ : {@♭ ℓ : Level} {@♭ A : Type ℓ} {@♭ u v : A} (@♭ p : u ≡ v) → con u ≡ con v
con≡ {A = A} {u} {v} p = fst (J♭crisp (λ u v _ → con u ≡ con v) (λ _ → refl)) u v p

-- (refl_u)^{=♭} = refl_{u♭}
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
-- ♭S¹ ≃ S¹  ([Sh] Cor 6.5, Thm 6.21)

-- the inverse of ε : ♭S¹ → S¹
s : S¹ → ♭ S¹
s base = con base
s (loop i) = con≡ loop i

ε∘s : (x : S¹) → ε (s x) ≡ x
ε∘s base = refl
ε∘s (loop i) j = ε-con≡ loop j i

private
  -- crisp transport in the family u ↦ (s u ≡ con u)
  Fam : (@♭ u : S¹) → Type
  Fam u = s u ≡ con u

  tr-Fam : {@♭ u v : S¹} (@♭ p : u ≡ v) (q : Fam u)
    → tr♭ J♭crisp Fam p q ≡ sym (cong s p) ∙∙ q ∙∙ con≡ p
  tr-Fam {u} {v} p =
    fst (J♭crisp (λ u v p → (q : Fam u) → tr♭ J♭crisp Fam p q ≡ sym (cong s p) ∙∙ q ∙∙ con≡ p)
                 (λ u q → tr♭-refl Fam u q
                        ∙ rUnit q
                        ∙ cong (λ r → refl ∙∙ q ∙∙ r) (sym (con≡-refl u)))) u v p

  sym∙∙refl∙∙ : {ℓ : Level} {A : Type ℓ} {x y : A} (p : x ≡ y) → sym p ∙∙ refl ∙∙ p ≡ refl
  sym∙∙refl∙∙ p = J (λ y p → sym p ∙∙ refl ∙∙ p ≡ refl) (sym (rUnit refl)) p

  loop-datum : tr♭ J♭crisp Fam loop refl ≡ refl
  loop-datum = tr-Fam loop refl ∙ sym∙∙refl∙∙ (con≡ loop)

s∘ε : (x : ♭ S¹) → s (ε x) ≡ x
s∘ε = ♭-ind (λ x → s (ε x) ≡ x) (λ u → fst (S¹crisp Fam refl loop-datum) u)

-- **S¹ is crisply discrete**: ε : ♭S¹ → S¹ is an equivalence
♭S¹≅S¹ : Iso (♭ S¹) S¹
Iso.fun ♭S¹≅S¹ = ε
Iso.inv ♭S¹≅S¹ = s
Iso.rightInv ♭S¹≅S¹ = ε∘s
Iso.leftInv ♭S¹≅S¹ = s∘ε

isEquiv-εS¹ : isEquiv (ε {A = S¹})
isEquiv-εS¹ = isoToIsEquiv ♭S¹≅S¹
