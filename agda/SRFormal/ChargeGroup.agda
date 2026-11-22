{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The group structure on the charge [S¹, G] and Φ_G as a group isomorphism, at k = 1 (card 92).

  P3 Thm 4.6: "both are isomorphisms of groups, as is the identification of the charge with π_k(G),
  so Φ is one too." The charge π₀(Gau(P)) = [X, G] is a group under pointwise multiplication in G.
  For a connected H-space G and X = S¹ (the one-dimensional causal base, k = 1), the identification
  [S¹, G] ≅ π₁(G) of card 88 sends the pointwise product to composition of loops (Eckmann–Hilton
  for H-spaces), so it is a group isomorphism, and so is Φ_G.
-}
module SRFormal.ChargeGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.EilenbergMacLane.Base

open import SRFormal.Delooping using (πEM)
open import SRFormal.ChargeWitnessHSpace using (leftInv ; free≅based ; charge≅π ; Φ-G)

private
  variable
    ℓ : Level

-- conjugation of a loop along a path
conj : {A : Type ℓ} {x y : A} → x ≡ y → x ≡ x → y ≡ y
conj Q l = sym Q ∙∙ l ∙∙ Q

conj-∙ : {A : Type ℓ} {x y : A} (Q : x ≡ y) (X Y : x ≡ x) → conj Q (X ∙ Y) ≡ conj Q X ∙ conj Q Y
conj-∙ {x = x} Q X Y =
  J (λ y Q → conj Q (X ∙ Y) ≡ conj Q X ∙ conj Q Y)
    (sym (rUnit (X ∙ Y)) ∙ cong₂ _∙_ (rUnit X) (rUnit Y)) Q

-- a homotopy H : f ∼ id conjugates cong f p back to p
conj-natural : {A : Type ℓ} (f : A → A) (H : (a : A) → f a ≡ a) {x : A} (p : x ≡ x)
  → conj (H x) (cong f p) ≡ p
conj-natural f H {x} p =
  transport (PathP≡doubleCompPathˡ (H x) (cong f p) p (H x)) (λ j i → H (p i) j)

-- cong₂ in the other order
cong₂Funct' : {A B : Type ℓ} (f : A → A → B) {x y : A} (p : x ≡ y) {u v : A} (q : u ≡ v)
  → cong₂ f p q ≡ cong (f x) q ∙ cong (λ z → f z v) p
cong₂Funct' f {x} p q = J (λ y p → cong₂ f p q ≡ cong (f x) q ∙ cong (λ z → f z _) p) (rUnit _) p

module _ (G : Pointed ℓ) (hG : HSpace G) (conn : (x : typ G) → ∥ pt G ≡ x ∥₁) where

  open HSpace hG

  private
    e₀ : typ G
    e₀ = pt G

  -- Eckmann–Hilton for an H-space: the pointwise product of loops is their composite
  EH-H : (a b : e₀ ≡ e₀) → conj (μₗ e₀) (cong₂ μ a b) ≡ a ∙ b
  EH-H a b =
      cong (conj (μₗ e₀)) (cong₂Funct μ a b)
    ∙ conj-∙ (μₗ e₀) _ _
    ∙ cong₂ _∙_
        (cong (λ Q → conj Q (cong (λ x → μ x e₀) a)) μₗᵣ ∙ conj-natural (λ x → μ x e₀) μᵣ a)
        (conj-natural (μ e₀) μₗ b)

  -- the same with the factors the other way round, hence loops in an H-space commute
  EH-H' : (a b : e₀ ≡ e₀) → conj (μₗ e₀) (cong₂ μ a b) ≡ b ∙ a
  EH-H' a b =
      cong (conj (μₗ e₀)) (cong₂Funct' μ a b)
    ∙ conj-∙ (μₗ e₀) _ _
    ∙ cong₂ _∙_
        (conj-natural (μ e₀) μₗ b)
        (cong (λ Q → conj Q (cong (λ x → μ x e₀) a)) μₗᵣ ∙ conj-natural (λ x → μ x e₀) μᵣ a)

  loop-comm : (a b : e₀ ≡ e₀) → a ∙ b ≡ b ∙ a
  loop-comm a b = sym (EH-H a b) ∙ EH-H' a b

  -- π_k(G) is abelian, for every k ≥ 1
  π-ab : (j : ℕ) → AbGroup ℓ
  π-ab zero = Group→AbGroup (πGr 0 G)
    (ST.elim2 (λ _ _ → isOfHLevelPath 2 squash₂ _ _) λ a b → cong ∣_∣₂ (loop-comm a b))
  π-ab (suc j) = Group→AbGroup (πGr (suc j) G) (π-comm j)

  π-ab-iso : (j : ℕ) → GroupIso (πGr j G) (AbGroup→Group (π-ab j))
  π-ab-iso zero = idGroupIso
  π-ab-iso (suc j) = idGroupIso

  -- Φ_G with E := π_k(G): no hypothesis π_k(G) ≅ E
  Φ-G-π : (j : ℕ) → Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc (suc j)) (EM∙ (π-ab j) (suc (suc j))))
  Φ-G-π j = Φ-G G hG conn (π-ab j) j (π-ab-iso j)

  -- the same, for loops at arbitrary points joined to e₀ by paths
  private
    EH-based : {a b : typ G} (pa : e₀ ≡ a) (pb : e₀ ≡ b) (cf : a ≡ a) (cg : b ≡ b)
      → conj (cong₂ μ (sym pa) (sym pb) ∙ μₗ e₀) (cong₂ μ cf cg)
      ≡ conj (sym pa) cf ∙ conj (sym pb) cg
    EH-based {a} {b} pa pb =
      J (λ a pa → (cf : a ≡ a) (cg : b ≡ b)
           → conj (cong₂ μ (sym pa) (sym pb) ∙ μₗ e₀) (cong₂ μ cf cg)
           ≡ conj (sym pa) cf ∙ conj (sym pb) cg)
        (J (λ b pb → (cf : e₀ ≡ e₀) (cg : b ≡ b)
              → conj (cong₂ μ refl (sym pb) ∙ μₗ e₀) (cong₂ μ cf cg)
              ≡ conj refl cf ∙ conj (sym pb) cg)
           (λ cf cg →
               cong (λ Q → conj Q (cong₂ μ cf cg)) (sym (lUnit (μₗ e₀)))
             ∙ EH-H cf cg
             ∙ cong₂ _∙_ (rUnit cf) (rUnit cg))
           pb)
        pa

  -- the group structure on the charge [S¹, G]: pointwise multiplication
  _⋆_ : ∥ (S¹ → typ G) ∥₂ → ∥ (S¹ → typ G) ∥₂ → ∥ (S¹ → typ G) ∥₂
  _⋆_ = ST.rec2 squash₂ (λ f g → ∣ (λ x → μ (f x) (g x)) ∣₂)

  -- the charge identification of card 88 at k = 1
  χ : Iso ∥ (S¹ → typ G) ∥₂ (π 1 G)
  χ = charge≅π G hG conn 0

  private
    -- a based map S¹ → G is the loop it traces
    sec : (f : S¹ → typ G) (p : f base ≡ e₀) → Ω→SphereMap 1 (sym p ∙∙ cong f loop ∙∙ p) ≡ (f , p)
    sec f p =
      ΣPathP ((funExt (λ { base → sym p
                         ; (loop i) j → doubleCompPath-filler (sym p) (cong f loop) p (~ j) i }))
             , λ i j → p (~ i ∨ j))

  -- on a based map, χ is the conjugated loop
  χ-based : (f : S¹ → typ G) (p : f base ≡ e₀) → Iso.fun χ ∣ f ∣₂ ≡ ∣ conj p (cong f loop) ∣₂
  χ-based f p =
      cong (Iso.fun (fst (π'Gr≅πGr 0 G))) (Iso.leftInv (free≅based G hG conn (S₊∙ 1)) ∣ f , p ∣₂)
    ∙ cong ∣_∣₂ ( cong (Iso.fun (IsoSphereMapΩ 1)) (sym (sec f p))
                ∙ Iso.rightInv (IsoSphereMapΩ 1) (conj p (cong f loop)))

  -- χ is a homomorphism: the pointwise product goes to the composite of loops
  χ-hom : (x y : ∥ (S¹ → typ G) ∥₂) → Iso.fun χ (_⋆_ x y) ≡ ·π 0 (Iso.fun χ x) (Iso.fun χ y)
  χ-hom = ST.elim2 (λ _ _ → isOfHLevelPath 2 squash₂ _ _) λ f g →
    PT.rec2 (squash₂ _ _)
      (λ pf pg →
          χ-based (λ x → μ (f x) (g x)) (cong₂ μ (sym pf) (sym pg) ∙ μₗ e₀)
        ∙ cong ∣_∣₂ (EH-based pf pg (cong f loop) (cong g loop))
        ∙ cong₂ (·π 0) (sym (χ-based f (sym pf))) (sym (χ-based g (sym pg))))
      (conn (f base)) (conn (g base))

  -- Φ_G at k = 1 is a homomorphism for the pointwise product on the charge
  module _ (E : AbGroup ℓ) (e : GroupIso (πGr 0 G) (AbGroup→Group E)) where

    Φ-G-hom₁ : (x y : ∥ (S¹ → typ G) ∥₂)
      → Iso.fun (Φ-G G hG conn E 0 e) (_⋆_ x y)
      ≡ ·π 1 (Iso.fun (Φ-G G hG conn E 0 e) x) (Iso.fun (Φ-G G hG conn E 0 e) y)
    Φ-G-hom₁ x y =
        cong (Iso.fun (fst (compGroupIso e (πEM E 1)))) (χ-hom x y)
      ∙ IsGroupHom.pres· (snd (compGroupIso e (πEM E 1))) (Iso.fun χ x) (Iso.fun χ y)
