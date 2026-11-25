{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The class sequences of the hexagon as exact sequences of groups (Stage 15, c5.1; card 115).

  Card 113 proved Stage 6's four exactness conditions for π₀(X → −) as pointed sets. Here they
  are proved for the class groups Cl X n A = π_{n+1}(X → A) (FibreGroups): groups for every n,
  abelian for n ≥ 1, with the hexagon's maps acting by group homomorphisms (post-composition).

  These are the group-level class sequences of the hexagon of the higher group G = ΩBG, one
  degree up. With BG = B²H for a higher group H (so G = BH), Cl X 0 (−) of the G-level objects are
  the classes π₀(X → −) of the H-level objects: Cl X 0 G = π₁(X → BH) = π₀(X → H). This is the
  "continuation one step" of the brief. At U(1) it is applied with H = BU(1)_conn (card 116).

  • square                  : definitional.
  • ker_q        (exact at g): the library LES for (−)ʃ : g → ʃg, with fib ≃ G∞ (`top-g`).
  • exact_left  (exact at G): the LES for (−)ʃ : G → ʃG (fibre G∞) and for d : G∞ → g (fibre
                              the left corner, ≃ ♭G∞ by `top`).
  • exact_right             : the right square is a pullback (`gap`). Lift sphere maps pointwise
                              through gap, and pass between loops and sphere maps
                              (`sphere-post`).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit ; lUnit)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup using (Group→AbGroup)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module ΩLES)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.FibreGroups
open import SRFormal.Cohesion.HexagonRecord
open import SRFormal.EMRecognition using (Conn)

module SRFormal.Cohesion.ClassGroups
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
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (ʃ)

------------------------------------------------------------------------
-- The pointed objects and maps (all maps preserve base points by refl)

G∙ G∞∙ g∙ ʃG∙ ʃg∙ : Pointed ℓ-zero
G∙ = G , refl
G∞∙ = G∞ , (refl , refl)
g∙ = g , g₀
ʃG∙ = ʃ G , ∣ refl ∣
ʃg∙ = ʃ g , ∣ g₀ ∣

θ∙ : G∙ →∙ g∙
θ∙ = θ , refl
σG∙ : G∙ →∙ ʃG∙
σG∙ = σG , refl
σg∙ : g∙ →∙ ʃg∙
σg∙ = σg , refl
ʃθ∙ : ʃG∙ →∙ ʃg∙
ʃθ∙ = ʃθ , refl
π∞∙ : G∞∙ →∙ G∙
π∞∙ = π∞ , refl
d∙ : G∞∙ →∙ g∙
d∙ = (λ x → θ (π∞ x)) , refl

-- the left corner, as the fibre of d (≃ ♭G∞ by `top`, with its map to G∞ the counit by `top-ε`)
L∙ : Pointed ℓ-zero
L∙ = ΩLES.fibf d∙

lc∙ : L∙ →∙ G∞∙
lc∙ = fst , refl

j∙ : L∙ →∙ G∙
j∙ = (λ w → π∞ (fst w)) , refl

------------------------------------------------------------------------
-- Composites of refl-pointed maps

module _ (X : Type) (n : ℕ) where

  private
    -- post-composition respects composition of pointed maps
    post∘ : {A B C : Pointed ℓ-zero} (F : B →∙ C) (H : A →∙ B) → post X (F ∘∙ H) ≡ post X F ∘∙ post X H
    post∘ F H = refl

    Post∘ : {A B C : Pointed ℓ-zero} (F : B →∙ C) (H : A →∙ B) (x : π (suc n) (Map∙ X A))
      → πFun n (post X F) (πFun n (post X H) x) ≡ πFun n (post X (F ∘∙ H)) x
    Post∘ F H x = sym (πFun∘ n (post X F) (post X H) x) ∙ πFun≡ n (sym (post∘ F H)) x

    -- a composite of refl-pointed maps is the refl-pointed composite
    ∘∙refl : {A B C : Pointed ℓ-zero} (f : typ B → typ C) (h : typ A → typ B)
      (pf : f (snd B) ≡ snd C) (ph : h (snd A) ≡ snd B)
      → (f , pf) ∘∙ (h , ph) ≡ ((λ a → f (h a)) , cong f ph ∙ pf)
    ∘∙refl f h pf ph = refl

  ----------------------------------------------------------------------
  -- square: q ∘ θ = ch ∘ A

  square : (x : π (suc n) (Map∙ X G∙))
    → Post X n σg∙ .fst (Post X n θ∙ .fst x) ≡ Post X n ʃθ∙ .fst (Post X n σG∙ .fst x)
  square x = Post∘ σg∙ θ∙ x ∙ sym (Post∘ ʃθ∙ σG∙ x)

  ----------------------------------------------------------------------
  -- ker_q: G∞ → g → ʃg is exact (as groups)

  private
    top-g∙ : G∞∙ ≃∙ ΩLES.fibf σg∙
    top-g∙ = top-g , ΣPathP (refl , sym (rUnit refl))

    module KQ = FibSeq X σg∙ top-g∙

    KQι≡d : KQ.ι ≡ d∙
    KQι≡d = ΣPathP (refl , sym (rUnit refl))

  ker-q→ : (x : π (suc n) (Map∙ X g∙)) → isInKer (Post X n σg∙) x → isInIm (Post X n d∙) x
  ker-q→ x k = subst (λ f → isInIm (Post X n f) x) KQι≡d (KQ.ker⊂im n x k)

  ker-q← : (x : π (suc n) (Map∙ X g∙)) → isInIm (Post X n d∙) x → isInKer (Post X n σg∙) x
  ker-q← x i = KQ.im⊂ker n x (subst (λ f → isInIm (Post X n f) x) (sym KQι≡d) i)

  ----------------------------------------------------------------------
  -- exact_left: the left corner L → G is the kernel of (θ, A)

  private
    module KA = FibSeq X σG∙ (idEquiv∙ (ΩLES.fibf σG∙))
    module KD = FibSeq X d∙ (idEquiv∙ L∙)

    KAι≡π∞ : KA.ι ≡ π∞∙
    KAι≡π∞ = ΣPathP (refl , sym (rUnit refl))

    KDι≡lc : KD.ι ≡ lc∙
    KDι≡lc = ΣPathP (refl , sym (rUnit refl))

    -- the composites, as refl-pointed maps
    πlc : π∞∙ ∘∙ lc∙ ≡ j∙
    πlc = ΣPathP (refl , sym (rUnit refl))

    θπ : θ∙ ∘∙ π∞∙ ≡ d∙
    θπ = ΣPathP (refl , sym (rUnit refl))

  exact-left→ : (x : π (suc n) (Map∙ X G∙))
    → isInKer (Post X n θ∙) x → isInKer (Post X n σG∙) x → isInIm (Post X n j∙) x
  exact-left→ x kθ kσ =
    PT.rec PT.squash₁ step (subst (λ f → isInIm (Post X n f) x) KAι≡π∞ (KA.ker⊂im n x kσ))
    where
    step : Σ[ δ ∈ π (suc n) (Map∙ X G∞∙) ] Post X n π∞∙ .fst δ ≡ x → isInIm (Post X n j∙) x
    step (δ , p) = PT.map (λ (v , q) → v , sym (Post∘ π∞∙ lc∙ v ∙ πFun≡ n (cong (post X) πlc) v)
                                           ∙ cong (Post X n π∞∙ .fst) q ∙ p)
      (subst (λ f → isInIm (Post X n f) δ) KDι≡lc (KD.ker⊂im n δ
        (sym (Post∘ θ∙ π∞∙ δ ∙ πFun≡ n (cong (post X) θπ) δ) ∙ cong (Post X n θ∙ .fst) p ∙ kθ)))

  exact-left← : (x : π (suc n) (Map∙ X G∙)) → isInIm (Post X n j∙) x
    → isInKer (Post X n θ∙) x × isInKer (Post X n σG∙) x
  exact-left← x = PT.rec (isProp× (GroupStr.is-set (snd (Cl X n g∙)) _ _) (GroupStr.is-set (snd (Cl X n ʃG∙)) _ _))
    λ (v , p) →
      subst (λ x → isInKer (Post X n θ∙) x) p
        (cong (Post X n θ∙ .fst) (sym (Post∘ π∞∙ lc∙ v ∙ πFun≡ n (cong (post X) πlc) v))
         ∙ Post∘ θ∙ π∞∙ (Post X n lc∙ .fst v) ∙ πFun≡ n (cong (post X) θπ) (Post X n lc∙ .fst v)
         ∙ KD.im⊂ker n (Post X n lc∙ .fst v) (subst (λ f → isInIm (Post X n f) (Post X n lc∙ .fst v)) (sym KDι≡lc) ∣ v , refl ∣₁))
      , subst (λ x → isInKer (Post X n σG∙) x) p
        (cong (Post X n σG∙ .fst) (sym (Post∘ π∞∙ lc∙ v ∙ πFun≡ n (cong (post X) πlc) v))
         ∙ KA.im⊂ker n (Post X n π∞∙ .fst (Post X n lc∙ .fst v))
             (subst (λ f → isInIm (Post X n f) (Post X n π∞∙ .fst (Post X n lc∙ .fst v))) (sym KAι≡π∞)
               ∣ Post X n lc∙ .fst v , refl ∣₁))

------------------------------------------------------------------------
-- exact_right: the right square is a pullback, so classes agreeing in ʃg lift

-- the pullback g ×_{ʃg} ʃG, pointed, with its projections
P∙ : Pointed ℓ-zero
P∙ = P , (g₀ , ∣ refl ∣ , refl)

prA∙ : P∙ →∙ g∙
prA∙ = fst , refl

prB∙ : P∙ →∙ ʃG∙
prB∙ = (λ t → fst (snd t)) , refl

-- G ≃ P, pointed by refl; the projections after gap are θ and (−)ʃ, definitionally
gap∙ : G∙ ≃∙ P∙
gap∙ = gap , refl

private
  Pθ : prA∙ ∘∙ ≃∙map gap∙ ≡ θ∙
  Pθ = ΣPathP (refl , sym (rUnit refl))

  Pσ : prB∙ ∘∙ ≃∙map gap∙ ≡ σG∙
  Pσ = ΣPathP (refl , sym (rUnit refl))

  -- the square needed for the base point of a lift
  tri : {D : Type} {a b c : D} (h : a ≡ b) (u : a ≡ c) (v : b ≡ c)
    → PathP (λ i → h i ≡ c) u v → PathP (λ j → v j ≡ u j) (sym h) refl
  tri {a = a} {b} h u v Q =
    J (λ c u → (v : b ≡ c) → PathP (λ i → h i ≡ c) u v → PathP (λ j → v j ≡ u j) (sym h) refl)
      (λ v Q → J (λ b' h' → (v : b' ≡ a) → PathP (λ i → h' i ≡ a) refl v → PathP (λ j → v j ≡ a) (sym h') refl)
                 (λ v Q → J (λ v _ → PathP (λ j → v j ≡ a) refl refl) refl Q) h v Q)
      u v Q

module _ (X : Type) (n : ℕ) where

  private
    S∙ = S₊∙ (suc n)

    -- lift a pair of sphere maps agreeing in ʃg through the pullback
    liftP : (F : S∙ →∙ Map∙ X g∙) (B : S∙ →∙ Map∙ X ʃG∙)
      → post X σg∙ ∘∙ F ≡ post X ʃθ∙ ∘∙ B
      → Σ[ O ∈ S∙ →∙ Map∙ X P∙ ] (post X prA∙ ∘∙ O ≡ F) × (post X prB∙ ∘∙ O ≡ B)
    liftP F B E = O , ΣPathP (refl , sym (rUnit (snd F))) , ΣPathP (refl , sym (rUnit (snd B)))
      where
      h : (s : typ S∙) (x : X) → σg (fst F s x) ≡ ʃθ (fst B s x)
      h s x i = fst (E i) s x
      Q : (x : X) → PathP (λ i → h (snd S∙) x i ≡ ∣ g₀ ∣)
                          ((λ j → σg (snd F j x)) ∙ refl) ((λ j → ʃθ (snd B j x)) ∙ refl)
      Q x i = funExt⁻ (snd (E i)) x
      sq3 : (x : X) → PathP (λ j → ʃθ (snd B j x) ≡ σg (snd F j x)) (sym (h (snd S∙) x)) refl
      sq3 x = tri (h (snd S∙) x) (λ j → σg (snd F j x)) (λ j → ʃθ (snd B j x))
        (subst2 (λ u v → PathP (λ i → h (snd S∙) x i ≡ ∣ g₀ ∣) u v)
                (sym (rUnit _)) (sym (rUnit _)) (Q x))
      O : S∙ →∙ Map∙ X P∙
      O = (λ s x → fst F s x , fst B s x , sym (h s x))
        , funExt λ x → ΣPathP (funExt⁻ (snd F) x , ΣPathP (funExt⁻ (snd B) x , sq3 x))

    -- transport a class along G ≃ P
    GP = πIso (post≃ X gap∙) n

    -- Post of a projection, after transporting along G ≃ P
    throughP : {C : Pointed ℓ-zero} (pr : P∙ →∙ C) (f : G∙ →∙ C) → pr ∘∙ ≃∙map gap∙ ≡ f
      → (y : π (suc n) (Map∙ X P∙)) → Post X n f .fst (invEq (fst GP) y) ≡ Post X n pr .fst y
    throughP pr f e y = πFun≡ n (cong (post X) (sym e)) (invEq (fst GP) y)
      ∙ πFun∘ n (post X pr) (post X (≃∙map gap∙)) (invEq (fst GP) y)
      ∙ cong (Post X n pr .fst) (secEq (fst GP) y)

  -- **exact_right, as groups**: classes agreeing in ʃg lift to G
  exact-right : (a : π (suc n) (Map∙ X g∙)) (b : π (suc n) (Map∙ X ʃG∙))
    → Post X n σg∙ .fst a ≡ Post X n ʃθ∙ .fst b
    → ∥ Σ[ O ∈ π (suc n) (Map∙ X G∙) ] (Post X n θ∙ .fst O ≡ a) × (Post X n σG∙ .fst O ≡ b) ∥₁
  exact-right a b p = PT.rec2 PT.squash₁ step (⟦⟧-surj a) (⟦⟧-surj b)
    where
    step : Σ[ F ∈ S₊∙ (suc n) →∙ Map∙ X g∙ ] ⟦ F ⟧ ≡ a → Σ[ B ∈ S₊∙ (suc n) →∙ Map∙ X ʃG∙ ] ⟦ B ⟧ ≡ b
         → ∥ Σ[ O ∈ π (suc n) (Map∙ X G∙) ] (Post X n θ∙ .fst O ≡ a) × (Post X n σG∙ .fst O ≡ b) ∥₁
    step (F , pF) (B , pB) =
      PT.map fin
        (⟦⟧-eq (post X σg∙ ∘∙ F) (post X ʃθ∙ ∘∙ B)
               (sym (sphere-post n (post X σg∙) F) ∙ cong (Post X n σg∙ .fst) pF ∙ p
                ∙ cong (Post X n ʃθ∙ .fst) (sym pB) ∙ sphere-post n (post X ʃθ∙) B))
      where
      fin : post X σg∙ ∘∙ F ≡ post X ʃθ∙ ∘∙ B
        → Σ[ O ∈ π (suc n) (Map∙ X G∙) ] (Post X n θ∙ .fst O ≡ a) × (Post X n σG∙ .fst O ≡ b)
      fin E = invEq (fst GP) ⟦ O ⟧
            , throughP prA∙ θ∙ Pθ ⟦ O ⟧ ∙ sphere-post n (post X prA∙) O ∙ cong ⟦_⟧ (fst (snd l)) ∙ pF
            , throughP prB∙ σG∙ Pσ ⟦ O ⟧ ∙ sphere-post n (post X prB∙) O ∙ cong ⟦_⟧ (snd (snd l)) ∙ pB
        where
        l = liftP F B E
        O : S₊∙ (suc n) →∙ Map∙ X P∙
        O = fst l

------------------------------------------------------------------------
-- An instance of Stage 6's `Hexagon` (HexagonRecord), at n = 0, once the six class groups
-- are known to be abelian (card 116 at U(1))

module _ (X : Type)
  (cG : (a b : fst (Cl X 0 G∙)) → GroupStr._·_ (snd (Cl X 0 G∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 G∙)) b a)
  (cʃG : (a b : fst (Cl X 0 ʃG∙)) → GroupStr._·_ (snd (Cl X 0 ʃG∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 ʃG∙)) b a)
  (cg : (a b : fst (Cl X 0 g∙)) → GroupStr._·_ (snd (Cl X 0 g∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 g∙)) b a)
  (cʃg : (a b : fst (Cl X 0 ʃg∙)) → GroupStr._·_ (snd (Cl X 0 ʃg∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 ʃg∙)) b a)
  (cL : (a b : fst (Cl X 0 L∙)) → GroupStr._·_ (snd (Cl X 0 L∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 L∙)) b a)
  (cD : (a b : fst (Cl X 0 G∞∙)) → GroupStr._·_ (snd (Cl X 0 G∞∙)) a b ≡ GroupStr._·_ (snd (Cl X 0 G∞∙)) b a)
  where

  stage6 : Stage6Hexagon
  Stage6Hexagon.Be stage6 = Group→AbGroup (Cl X 0 G∙) cG
  Stage6Hexagon.Bc stage6 = Group→AbGroup (Cl X 0 ʃG∙) cʃG
  Stage6Hexagon.F stage6 = Group→AbGroup (Cl X 0 g∙) cg
  Stage6Hexagon.P stage6 = Group→AbGroup (Cl X 0 ʃg∙) cʃg
  Stage6Hexagon.L stage6 = Group→AbGroup (Cl X 0 L∙) cL
  Stage6Hexagon.D stage6 = Group→AbGroup (Cl X 0 G∞∙) cD
  Stage6Hexagon.θ stage6 = Post X 0 θ∙
  Stage6Hexagon.A stage6 = Post X 0 σG∙
  Stage6Hexagon.q stage6 = Post X 0 σg∙
  Stage6Hexagon.ch stage6 = Post X 0 ʃθ∙
  Stage6Hexagon.j stage6 = Post X 0 j∙
  Stage6Hexagon.d stage6 = Post X 0 d∙
  Stage6Hexagon.exact-left→ stage6 = exact-left→ X 0
  Stage6Hexagon.exact-left← stage6 = exact-left← X 0
  Stage6Hexagon.square stage6 = square X 0
  Stage6Hexagon.exact-right stage6 = exact-right X 0
  Stage6Hexagon.ker-q→ stage6 = ker-q→ X 0
  Stage6Hexagon.ker-q← stage6 = ker-q← X 0
