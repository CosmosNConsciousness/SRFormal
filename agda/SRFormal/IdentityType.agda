{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Def "Semantic Identity Type in DCCT" (def:identity-type) (item 4 after the review of
  #55–#58; card 194).

  P3: "For a type $A$ and terms $a, b : A$, the \emph{identity type} $\mathrm{Id}_A(a, b)$ has the
  semantic interpretation of the homotopy pullback $\{a\}\times^{h}_{A}\{b\}$, the fiber over $(a,b)$
  of a path object $A^{I}\to A\times A$ in $\mathcal{E}_{dSt}$ … For a type with non-trivial cohesion
  smooth paths do not compute $\mathrm{Id}_A$: a manifold is $0$-truncated, so its identity types are
  propositions …"

  Internal reading (the type theory, not the model):
  • `PathObj A` = Σ x y, x ≡ y, the free path space, with `endpoints : PathObj A → A × A`;
    `diag≃PathObj`: A ≃ PathObj A, so PathObj factors the diagonal (a path object).
  • `HPullback f g` = Σ x y, f x ≡ g y; `IdSem a b` = {a} ×^h_A {b}.
  • `IdSem≃Path`: {a} ×^h_A {b} ≃ (a ≡ b);  `fiber-endpoints≃Path`: the fiber of A^I → A × A over
    (a , b) is ≃ (a ≡ b).
  • `set-Id-isProp`: in a 0-truncated type the identity types are propositions.
  The clause for discrete A = Disc S (the topological path space of |S|) is about the model and is
  not formalized.
-}
module SRFormal.IdentityType where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

private variable ℓ ℓ' ℓ'' : Level

-- the path object A^I with its endpoint map
PathObj : Type ℓ → Type ℓ
PathObj A = Σ[ x ∈ A ] Σ[ y ∈ A ] (x ≡ y)

endpoints : {A : Type ℓ} → PathObj A → A × A
endpoints (x , y , _) = x , y

-- A → A^I → A × A factors the diagonal, and the first map is an equivalence
constPath : {A : Type ℓ} → A → PathObj A
constPath x = x , x , refl

diag-factors : {A : Type ℓ} (x : A) → endpoints (constPath x) ≡ (x , x)
diag-factors x = refl

diag≃PathObj : {A : Type ℓ} → A ≃ PathObj A
diag≃PathObj {A = A} = isoToEquiv (iso constPath fst (λ w → sec w) (λ _ → refl))
  where
  sec : (w : PathObj A) → constPath (fst w) ≡ w
  sec (x , y , p) i = x , p i , λ j → p (i ∧ j)

-- homotopy pullback, and the identity type as {a} ×^h_A {b}
HPullback : {X : Type ℓ} {Y : Type ℓ'} {A : Type ℓ''} → (X → A) → (Y → A) → Type (ℓ-max (ℓ-max ℓ ℓ') ℓ'')
HPullback {X = X} {Y = Y} f g = Σ[ x ∈ X ] Σ[ y ∈ Y ] (f x ≡ g y)

IdSem : {A : Type ℓ} (a b : A) → Type ℓ
IdSem a b = HPullback {X = Unit} {Y = Unit} (λ _ → a) (λ _ → b)

IdSem≃Path : {A : Type ℓ} (a b : A) → IdSem a b ≃ (a ≡ b)
IdSem≃Path a b = isoToEquiv (iso (λ w → snd (snd w)) (λ p → tt , tt , p) (λ _ → refl) (λ _ → refl))

-- the fiber of A^I → A × A over (a , b)
fiber-endpoints≃Path : {A : Type ℓ} (a b : A) → fiber (endpoints {A = A}) (a , b) ≃ (a ≡ b)
fiber-endpoints≃Path {A = A} a b = isoToEquiv (iso to from ri li)
  where
  to : fiber endpoints (a , b) → a ≡ b
  to ((x , y , p) , q) = sym (cong fst q) ∙∙ p ∙∙ cong snd q
  from : a ≡ b → fiber endpoints (a , b)
  from p = (a , b , p) , refl
  ri : (p : a ≡ b) → to (from p) ≡ p
  ri p = sym (doubleCompPath-filler refl p refl)
  li : (w : fiber endpoints (a , b)) → from (to w) ≡ w
  li ((x , y , p) , q) i =
    ( fst (q (~ i)) , snd (q (~ i))
    , λ j → doubleCompPath-filler (sym (cong fst q)) p (cong snd q) (~ i) j )
    , λ k → q (~ i ∨ k)

-- "a manifold is 0-truncated, so its identity types are propositions"
set-Id-isProp : {A : Type ℓ} → isSet A → (a b : A) → isProp (a ≡ b)
set-Id-isProp h a b = h a b
