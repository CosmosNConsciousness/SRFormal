{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  ♭ and fibres (Stage 14, c2; card 110). [Sh] = Shulman, arXiv:1509.07584v3; [My] = Myers,
  arXiv:2106.15390v2.

  • [My] Lemma 2.1.1: "The comodality ♭ preserves fiber sequences. Let f :: X → Y be a crisp map
    and y :: Y a crisp point. Then we have an equivalence ♭ fib_f(y) = fib_♭f(y♭) such that
    [the triangle with (−)♭ : ♭ fib_f(y) → fib_f(y) and δ : fib_♭f(y♭) → fib_f(y)] commutes."
  • [My] Lemma 2.1.2, the direction used: if fib_f(y) is crisply discrete for every crisp y, the
    ♭-naturality square of f is a pullback.
  • [Sh] Thm 6.18: for crisp A, ♭A is crisply discrete, (−)♭ : ♭♭A → ♭A is an equivalence. This
    uses crisp ♭-induction ([Sh] Lemma 5.1), a crisp module parameter (card 104).

  A square is a pullback when its canonical maps on fibres are equivalences; `δ u` below is that
  map for the ♭-naturality square over u : ♭Y.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms

module SRFormal.Cohesion.FlatFib
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  where

open import SRFormal.Cohesion.FlatPath J♭crisp

------------------------------------------------------------------------
-- [Sh] Thm 6.18: ♭A is crisply discrete

module _ {@♭ ℓ : Level} {@♭ A : Type ℓ} where

  private
    η♭ : ♭ A → ♭ (♭ A)
    η♭ = ♭-ind (λ _ → ♭ (♭ A)) (λ a → con (con a))

    -- η♭ w ≡ con w for crisp w : ♭A, by crisp ♭-induction
    conε : (@♭ w : ♭ A) → η♭ w ≡ con w
    conε = fst (♭crisp (λ w → Path (♭ (♭ A)) (η♭ w) (con w)) (λ a → refl))

  ♭♭-iso : Iso (♭ (♭ A)) (♭ A)
  Iso.fun ♭♭-iso = ε
  Iso.inv ♭♭-iso = η♭
  Iso.rightInv ♭♭-iso = ♭-ind (λ u → ε (η♭ u) ≡ u) (λ a → refl)
  Iso.leftInv ♭♭-iso = ♭-ind (λ v → η♭ (ε v) ≡ v) conε

  ♭-discrete : isEquiv (ε {A = ♭ A})
  ♭-discrete = isoToIsEquiv ♭♭-iso

------------------------------------------------------------------------
-- [My] Lemma 2.1.1: ♭ fib_f(y) ≃ fib_♭f(y♭)

module _ {@♭ ℓ ℓ' : Level} {@♭ X : Type ℓ} {@♭ Y : Type ℓ'} (@♭ f : X → Y) where

  -- the canonical map on fibres of the ♭-naturality square, over u : ♭Y
  δ : (u : ♭ Y) → fiber (♭-map f) u → fiber f (ε u)
  δ u (v , q) = ε v , sym (ε-natural f v) ∙ cong ε q

  module _ (@♭ y : Y) where

    private
      F : Type (ℓ-max ℓ ℓ')
      F = fiber (♭-map f) (con y)

      to : ♭ (fiber f y) → F
      to (con w) = con (fst w) , con≡ (snd w)

      -- over con x, the path part is ♭(f x ≡ y) ([Sh] Thm 6.1)
      from' : (u : ♭ X) → ♭-map f u ≡ con y → ♭ (fiber f y)
      from' = ♭-ind (λ u → ♭-map f u ≡ con y → ♭ (fiber f y))
        (λ x q → ♭-ind (λ _ → ♭ (fiber f y)) (λ p → con (x , p)) (encode (f x) (con y) q))

      from : F → ♭ (fiber f y)
      from (u , q) = from' u q

      -- encode (con≡ p) ≡ con p
      enc-con≡ : (@♭ x : X) (@♭ p : f x ≡ y) → encode (f x) (con y) (con≡ p) ≡ con p
      enc-con≡ x p = Iso.rightInv (flat-path (f x) y) (con p)

      from-to : (w : ♭ (fiber f y)) → from (to w) ≡ w
      from-to (con w) =
        cong (♭-ind (λ _ → ♭ (fiber f y)) (λ p → con (fst w , p))) (enc-con≡ (fst w) (snd w))

      to-from' : (@♭ x : X) (c : ♭ (f x ≡ y))
        → to (from (con x , decode (f x) (con y) c)) ≡ (con x , decode (f x) (con y) c)
      to-from' x = ♭-ind _ λ p →
        cong to (cong (♭-ind (λ _ → ♭ (fiber f y)) (λ p → con (x , p))) (enc-con≡ x p))

      to-from : (z : F) → to (from z) ≡ z
      to-from (u , q) = ♭-ind (λ u → (q : ♭-map f u ≡ con y) → to (from (u , q)) ≡ (u , q))
        (λ x q → subst (λ q → to (from (con x , q)) ≡ (con x , q))
                       (Iso.leftInv (flat-path (f x) y) q)
                       (to-from' x (encode (f x) (con y) q)))
        u q

    flat-fib : ♭ (fiber f y) ≃ F
    flat-fib = isoToEquiv (iso to from to-from from-to)

    -- the triangle: δ after the equivalence is the counit
    flat-fib-triangle : (w : ♭ (fiber f y)) → δ (con y) (equivFun flat-fib w) ≡ ε w
    flat-fib-triangle (con w) = ΣPathP (refl , sym (lUnit _) ∙ ε-con≡ (snd w))

    -- so δ over con y is an equivalence iff fib_f(y) is crisply discrete
    δ-isEquiv : isEquiv (ε {A = fiber f y}) → isEquiv (δ (con y))
    δ-isEquiv h = subst isEquiv (funExt δ≡) (snd (compEquiv (invEquiv flat-fib) (ε , h)))
      where
      δ≡ : (z : F) → ε (invEq flat-fib z) ≡ δ (con y) z
      δ≡ z = sym (flat-fib-triangle (invEq flat-fib z)) ∙ cong (δ (con y)) (secEq flat-fib z)

  -- [My] Lemma 2.1.2 (⇐): crisply discrete fibres make the ♭-naturality square a pullback
  flat-pullback : ((@♭ y : Y) → isEquiv (ε {A = fiber f y})) → (u : ♭ Y) → isEquiv (δ u)
  flat-pullback h = ♭-ind (λ u → isEquiv (δ u)) (λ y → δ-isEquiv y (h y))
