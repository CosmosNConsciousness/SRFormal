{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The class sequences of the hexagon (Stage 14, c4; card 113).

  P1 §3.3 works with classes: for a test object X, Being = π₀(X → Ê), and the hexagon's maps act
  on π₀ of mapping objects. Stage 6 (Lean card 54, `Hexagon` in Classes/Basic.lean) takes the
  resulting exactness as hypotheses:
    exact_left  : θ O = 0 ∧ A O = 0 ↔ O ∈ im j
    square      : q (θ O) = ch (A O)
    exact_right : q f = ch b → ∃ O, θ O = f ∧ A O = b
    ker_q       : q f = 0 ↔ f ∈ im d
  Here they are derived for the hexagon of card 110, for every type X, with π₀ = set truncation
  ∥ X → − ∥₂ and 0 the class of the constant map at the base point. The dictionary: Be = G,
  Bc = ʃG (A = (−)ʃ), F = g (θ), P = ʃg (q = (−)ʃ, ch = ʃθ), L = ♭G∞ (j = π∞ ∘ (−)♭),
  D = G∞ (d = θ ∘ π∞).
  They hold as statements about pointed sets. Stage 6 needs abelian groups, which requires G to
  be deloopable twice (card 113).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_ ; const)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)

module SRFormal.Cohesion.ClassSequences
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ BG : Type)
  (@♭ pt : BG)
  (@♭ conn : Conn BG)
  where

open import SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← BG pt conn
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ ; φ)

module _ (X : Type) where

  -- π₀ of maps out of X
  [_,_] : Type → Type → Type
  [ X' , A ] = ∥ (X' → A) ∥₂

  map₂ : {A B : Type} → (A → B) → [ X , A ] → [ X , B ]
  map₂ f = ST.map (f ∘_)

  -- the base points
  0G : [ X , G ]
  0G = ∣ const refl ∣₂
  0g : [ X , g ]
  0g = ∣ const g₀ ∣₂
  0ʃG : [ X , ʃ G ]
  0ʃG = ∣ const ∣ refl ∣ ∣₂
  0ʃg : [ X , ʃ g ]
  0ʃg = ∣ const ∣ g₀ ∣ ∣₂

  -- the maps j and d
  j : ♭ G∞ → G
  j v = π∞ (ε v)

  d : G∞ → g
  d x = θ (π∞ x)

  private
    fromPath : {A : Type} {f f' : X → A} → ∣ f ∣₂ ≡ ∣ f' ∣₂ → ∥ ((x : X) → f x ≡ f' x) ∥₁
    fromPath p = PT.map funExt⁻ (Iso.fun PathIdTrunc₀Iso p)

    toPath : {A : Type} {f f' : X → A} → ((x : X) → f x ≡ f' x) → Path [ X , A ] ∣ f ∣₂ ∣ f' ∣₂
    toPath h = cong ∣_∣₂ (funExt h)

    -- θ ∘ (−)♭ is constant at g₀ ([My] Lemma 2.3.7: ♭G → G → g)
    θε : (u : ♭ G) → θ (ε u) ≡ g₀
    θε u = cong θ (sym (cong ε (secEq fibθ u)) ∙ sym (fibθ-ε w)) ∙ snd w
      where
      w = invEq fibθ u

  ------------------------------------------------------------------------
  -- square: q ∘ θ = ch ∘ A

  square : (O : [ X , G ]) → map₂ σg (map₂ θ O) ≡ map₂ ʃθ (map₂ σG O)
  square = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) (λ O → refl)

  ------------------------------------------------------------------------
  -- exact_right: the right square is a pullback, so classes agreeing in ʃg lift

  exact-right : (f : [ X , g ]) (b : [ X , ʃ G ]) → map₂ σg f ≡ map₂ ʃθ b
    → ∥ Σ[ O ∈ [ X , G ] ] (map₂ θ O ≡ f) × (map₂ σG O ≡ b) ∥₁
  exact-right = ST.elim2 (λ _ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) λ f b p → PT.map (go f b) (fromPath p)
    where
    go : (f : X → g) (b : X → ʃ G) → ((x : X) → σg (f x) ≡ ʃθ (b x))
      → Σ[ O ∈ [ X , G ] ] (map₂ θ O ≡ ∣ f ∣₂) × (map₂ σG O ≡ ∣ b ∣₂)
    go f b h = ∣ O ∣₂ , toPath (λ x → snd (lft x)) , toPath (λ x → cong fst (secEq (e x) (b x , sym (h x))))
      where
      e : (x : X) → fiber θ (f x) ≃ fiber ʃθ ∣ f x ∣
      e x = φ θ (f x) , right-square (f x)
      lft : (x : X) → fiber θ (f x)
      lft x = invEq (e x) (b x , sym (h x))
      O : X → G
      O x = fst (lft x)

  ------------------------------------------------------------------------
  -- ker_q: the top sequence D → F → P is exact at F

  ker-q→ : (f : [ X , g ]) → map₂ σg f ≡ 0ʃg → ∥ Σ[ δ ∈ [ X , G∞ ] ] map₂ d δ ≡ f ∥₁
  ker-q→ = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) λ f p → PT.map (go f) (fromPath p)
    where
    go : (f : X → g) → ((x : X) → σg (f x) ≡ ∣ g₀ ∣) → Σ[ δ ∈ [ X , G∞ ] ] map₂ d δ ≡ ∣ f ∣₂
    go f h = ∣ (λ x → invEq top-g (f x , h x)) ∣₂ , toPath (λ x → cong fst (secEq top-g (f x , h x)))

  ker-q← : (δ : [ X , G∞ ]) → map₂ σg (map₂ d δ) ≡ 0ʃg
  ker-q← = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ δ → toPath λ x → cong ʃθ (snd (δ x))

  ------------------------------------------------------------------------
  -- exact_left: the left corner L → Be is the kernel of (θ, A)

  exact-left→ : (O : [ X , G ]) → map₂ θ O ≡ 0g → map₂ σG O ≡ 0ʃG
    → ∥ Σ[ v ∈ [ X , ♭ G∞ ] ] map₂ j v ≡ O ∥₁
  exact-left→ = ST.elim (λ _ → isSetΠ2 λ _ _ → isProp→isSet PT.squash₁) λ O p₁ p₂ →
    PT.map2 (go O) (fromPath p₁) (fromPath p₂)
    where
    go : (O : X → G) → ((x : X) → θ (O x) ≡ g₀) → ((x : X) → σG (O x) ≡ ∣ refl ∣)
      → Σ[ v ∈ [ X , ♭ G∞ ] ] map₂ j v ≡ ∣ O ∣₂
    go O h₁ h₂ = ∣ (λ x → equivFun top (x̃ x , h₁ x)) ∣₂ , toPath (λ x → cong π∞ (top-ε (x̃ x , h₁ x)))
      where
      x̃ : X → G∞
      x̃ x = O x , h₂ x

  exact-left← : (v : [ X , ♭ G∞ ]) → (map₂ θ (map₂ j v) ≡ 0g) × (map₂ σG (map₂ j v) ≡ 0ʃG)
  exact-left← = ST.elim (λ _ → isSet× (isProp→isSet (squash₂ _ _)) (isProp→isSet (squash₂ _ _)))
    λ v → toPath (λ x → cong θ (sym (ε-natural π∞ (v x))) ∙ θε (♭π (v x)))
        , toPath (λ x → snd (ε (v x)))

  ------------------------------------------------------------------------
  -- J(X), the image of the left corner (P1 §3.3.1)

  -- O ∈ J(X)
  inJ : [ X , G ] → Type
  inJ O = ∥ Σ[ v ∈ [ X , ♭ G∞ ] ] map₂ j v ≡ O ∥₁

  -- P1 Thm unit (i): J(X) = ker θ_* ∩ ker A
  J-ker : (O : [ X , G ]) → inJ O → (map₂ θ O ≡ 0g) × (map₂ σG O ≡ 0ʃG)
  J-ker O = PT.rec (isProp× (squash₂ _ _) (squash₂ _ _))
    λ (v , p) → subst (λ O → (map₂ θ O ≡ 0g) × (map₂ σG O ≡ 0ʃG)) p (exact-left← v)

  ker-J : (O : [ X , G ]) → map₂ θ O ≡ 0g → map₂ σG O ≡ 0ʃG → inJ O
  ker-J = exact-left→

  -- "equivalently, by fib(reg^intra) ≃ LeftCorner, it is the image of the flat classes that the
  -- regulator sends to zero": the regulator is σε : ♭G → ʃG
  inFlatKer : [ X , G ] → Type
  inFlatKer O = ∥ Σ[ u ∈ [ X , ♭ G ] ] (map₂ σε u ≡ 0ʃG) × (map₂ ε u ≡ O) ∥₁

  J→flat : (O : [ X , G ]) → inJ O → inFlatKer O
  J→flat O = PT.map λ (v , p) → map₂ ♭π v , lem₁ v , lem₂ v ∙ p
    where
    lem₁ : (v : [ X , ♭ G∞ ]) → map₂ σε (map₂ ♭π v) ≡ 0ʃG
    lem₁ = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      λ v → toPath λ x → cong σG (ε-natural π∞ (v x)) ∙ snd (ε (v x))
    lem₂ : (v : [ X , ♭ G∞ ]) → map₂ ε (map₂ ♭π v) ≡ map₂ j v
    lem₂ = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ v → toPath λ x → ε-natural π∞ (v x)

  flat→J : (O : [ X , G ]) → inFlatKer O → inJ O
  flat→J O = PT.rec PT.squash₁ λ (u , p₀ , p) → PT.map (λ w → fst w , snd w ∙ p) (go₀ u p₀)
    where
    go₀ : (u : [ X , ♭ G ]) → map₂ σε u ≡ 0ʃG → inJ (map₂ ε u)
    go₀ = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) λ u p₀ → PT.map (go u) (fromPath p₀)
      where
      go : (u : X → ♭ G) → ((x : X) → σε (u x) ≡ ∣ refl ∣) → Σ[ v ∈ [ X , ♭ G∞ ] ] map₂ j v ≡ ∣ ε ∘ u ∣₂
      go u h = ∣ v ∣₂ , toPath λ x → sym (ε-natural π∞ (v x)) ∙ cong ε (b x)
        where
        v : X → ♭ G∞
        v x = invEq bottom-♭G (u x , h x)
        b : (x : X) → ♭π (v x) ≡ u x
        b x = sym (bottom-♭π (v x)) ∙ cong fst (secEq bottom-♭G (u x , h x))

  ------------------------------------------------------------------------
  -- Stage 6's `A_eq` (Lean card 62, P1 Rem "Why A is the shape unit"), Stage 16; card 120.
  -- On flat classes (θ = 0), A = reg ∘ (flat output), with reg = σε : ♭G → ʃG.

  -- ker θ ⊆ im (−)♭ on classes ([My] Lemma 2.3.7, `fibθ`)
  flat-lift : (O : [ X , G ]) → map₂ θ O ≡ 0g → ∥ Σ[ u ∈ [ X , ♭ G ] ] map₂ ε u ≡ O ∥₁
  flat-lift = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) λ O p → PT.map (go O) (fromPath p)
    where
    go : (O : X → G) → ((x : X) → θ (O x) ≡ g₀) → Σ[ u ∈ [ X , ♭ G ] ] map₂ ε u ≡ ∣ O ∣₂
    go O h = ∣ (λ x → equivFun fibθ (O x , h x)) ∣₂ , toPath λ x → sym (fibθ-ε (O x , h x))

  -- A ∘ (−)♭ = reg on flat classes, by definition
  A-flat : (u : [ X , ♭ G ]) → map₂ σG (map₂ ε u) ≡ map₂ σε u
  A-flat = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ _ → refl

  -- **A_eq**: if (−)♭ is injective on classes, the flat output of a flat class is well defined
  -- and A O = reg (flatOut O)
  module _ (ε-inj : (u u' : [ X , ♭ G ]) → map₂ ε u ≡ map₂ ε u' → u ≡ u') where

    private
      FLift : [ X , G ] → Type
      FLift O = Σ[ u ∈ [ X , ♭ G ] ] map₂ ε u ≡ O

      FLift-prop : (O : [ X , G ]) → isProp (FLift O)
      FLift-prop O (u , p) (u' , p') = Σ≡Prop (λ _ → squash₂ _ _) (ε-inj u u' (p ∙ sym p'))

    flatOut : (O : [ X , G ]) → map₂ θ O ≡ 0g → [ X , ♭ G ]
    flatOut O p = fst (PT.rec (FLift-prop O) (λ w → w) (flat-lift O p))

    flatOut-ε : (O : [ X , G ]) (p : map₂ θ O ≡ 0g) → map₂ ε (flatOut O p) ≡ O
    flatOut-ε O p = snd (PT.rec (FLift-prop O) (λ w → w) (flat-lift O p))

    A-eq : (O : [ X , G ]) (p : map₂ θ O ≡ 0g) → map₂ σG O ≡ map₂ σε (flatOut O p)
    A-eq O p = cong (map₂ σG) (sym (flatOut-ε O p)) ∙ A-flat (flatOut O p)
