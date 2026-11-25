{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Class groups of mapping spaces, and exactness from fibre sequences (Stage 15, c5; card 115).

  For a type X and a pointed type A, the class groups are
      Cl X n A := πGr n (X → A, const) = π_{n+1}(X → A),
  groups for every n and abelian for n ≥ 1 (Eckmann–Hilton, `EH`). A pointed map f : A →∙ B acts
  by post-composition, a group homomorphism `Post X n f`.

  `FibSeq`: if F ≃∙ fib(f) over the base point, then post-composition gives an exact sequence of
  groups Cl X n F → Cl X n A → Cl X n B (the library's LES of homotopy groups, applied to the
  post-composition map on mapping spaces, whose fibre is the mapping space into the fibre).
-}
module SRFormal.Cohesion.FibreGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit ; lUnit ; rCancel ; doubleCompPath-elim)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathrEquiv ; compPathlEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso ; setTruncIso)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES

-- the pointed mapping space
Map∙ : Type → Pointed ℓ-zero → Pointed ℓ-zero
Map∙ X A = (X → typ A) , (λ _ → pt A)

-- post-composition
post : (X : Type) {A B : Pointed ℓ-zero} → A →∙ B → Map∙ X A →∙ Map∙ X B
post X (f , p) = (λ h x → f (h x)) , funExt (λ _ → p)

-- **the class groups and the induced homomorphisms**
Cl : (X : Type) (n : ℕ) → Pointed ℓ-zero → Group ℓ-zero
Cl X n A = πGr n (Map∙ X A)

Post : (X : Type) (n : ℕ) {A B : Pointed ℓ-zero} → A →∙ B → GroupHom (Cl X n A) (Cl X n B)
Post X n f = πHom n (post X f)

-- abelian in degree n ≥ 1
Cl-comm : (X : Type) (n : ℕ) (A : Pointed ℓ-zero) (a b : fst (Cl X (suc n) A))
  → GroupStr._·_ (snd (Cl X (suc n) A)) a b ≡ GroupStr._·_ (snd (Cl X (suc n) A)) b a
Cl-comm X n A = ST.elim2 (λ _ _ → isProp→isSet (squash₂ _ _)) λ p q → cong ∣_∣₂ (EH n p q)

------------------------------------------------------------------------
-- functoriality of πFun

module _ {A B C : Pointed ℓ-zero} where

  πFun∘ : (n : ℕ) (g : B →∙ C) (f : A →∙ B) (x : π (suc n) A)
    → πFun n (g ∘∙ f) x ≡ πFun n g (πFun n f x)
  πFun∘ n g f = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
    λ p → cong ∣_∣₂ (funExt⁻ (cong fst (Ω^→∘∙ (suc n) g f)) p)

πFun≡ : {A B : Pointed ℓ-zero} (n : ℕ) {f g : A →∙ B} → f ≡ g → (x : π (suc n) A) → πFun n f x ≡ πFun n g x
πFun≡ n p x i = πFun n (p i) x

------------------------------------------------------------------------
-- post-composition with an equivalence

module _ (X : Type) {A B : Pointed ℓ-zero} where

  post≃ : A ≃∙ B → Map∙ X A ≃∙ Map∙ X B
  post≃ e = (_ , isoToIsEquiv (iso (fst (post X (≃∙map e))) (λ h x → invEq (fst e) (h x))
    (λ h → funExt λ x → secEq (fst e) (h x)) (λ h → funExt λ x → retEq (fst e) (h x))))
    , snd (post X (≃∙map e))

------------------------------------------------------------------------
-- exactness from a fibre sequence

module FibSeq (X : Type) {A B F : Pointed ℓ-zero} (f : A →∙ B) (e : F ≃∙ ΩLES.fibf f) where

  private
    fibA = ΩLES.fibf f
    fibP = ΩLES.fibf (post X f)

  -- the fibre inclusion F → A
  ι : F →∙ A
  ι = (fst , refl) ∘∙ ≃∙map e

  private
    -- the mapping space into the fibre is the fibre of post-composition
    Φ : Map∙ X fibA ≃∙ fibP
    Φ = isoToEquiv (iso (λ h → (λ x → fst (h x)) , funExt (λ x → snd (h x)))
                        (λ (k , p) x → k x , funExt⁻ p x) (λ _ → refl) (λ _ → refl))
        , refl

    Ψ : Map∙ X F ≃∙ fibP
    Ψ = compEquiv∙ (post≃ X e) Φ

    pr : fibP →∙ Map∙ X A
    pr = fst , refl

    -- the fibre projection after Ψ is post-composition with ι
    Ψ-fst : pr ∘∙ ≃∙map Ψ ≡ post X ι
    Ψ-fst = ΣPathP (refl , lem)
      where
      q : fst (fst Φ) (λ x → fst (fst e) (pt F)) ≡ pt fibP
      q = cong (fst (fst Φ)) (funExt (λ _ → snd e))
      lem : cong fst (q ∙ refl) ∙ refl ≡ funExt (λ (_ : X) → cong fst (snd e) ∙ refl)
      lem = sym (rUnit (cong fst (q ∙ refl))) ∙ cong (cong fst) (sym (rUnit q))
          ∙ cong funExt (funExt λ _ → rUnit (cong fst (snd e)))

  module L = πLES (post X f)

  private
    -- the LES fibre map is πFun of the projection
    lemL : (n : ℕ) (y : π (suc n) fibP) → L.fib→A n .fst y ≡ πFun n pr y
    lemL n y = funExt⁻ (cong ST.map (cong fst (Ω^fibf→A≡ (suc n) (post X f)))) y

    -- every class of F maps along ι as its image in the fibre does
    through : (n : ℕ) (z : π (suc n) (Map∙ X F)) → Post X n ι .fst z ≡ L.fib→A n .fst (πFun n (≃∙map Ψ) z)
    through n z = sym (πFun≡ n Ψ-fst z) ∙ πFun∘ n pr (≃∙map Ψ) z ∙ sym (lemL n (πFun n (≃∙map Ψ) z))

  -- **Ker (f∗) ⊆ Im (ι∗)**
  ker⊂im : (n : ℕ) (x : π (suc n) (Map∙ X A))
    → isInKer (Post X n f) x → isInIm (Post X n ι) x
  ker⊂im n x k = PT.map step (L.Ker-A→B⊂Im-fib→A n x k)
    where
    ΨI = πIso Ψ n
    step : Σ[ y ∈ π (suc n) fibP ] L.fib→A n .fst y ≡ x
         → Σ[ z ∈ π (suc n) (Map∙ X F) ] Post X n ι .fst z ≡ x
    step (y , p) = invEq (fst ΨI) y , through n (invEq (fst ΨI) y) ∙ cong (L.fib→A n .fst) (secEq (fst ΨI) y) ∙ p

  -- **Im (ι∗) ⊆ Ker (f∗)**
  im⊂ker : (n : ℕ) (x : π (suc n) (Map∙ X A))
    → isInIm (Post X n ι) x → isInKer (Post X n f) x
  im⊂ker n x = PT.rec (GroupStr.is-set (snd (Cl X n B)) _ _) λ (z , p) →
    L.Im-fib→A⊂Ker-A→B n x ∣ πFun n (≃∙map Ψ) z , sym (through n z) ∙ p ∣₁

------------------------------------------------------------------------
-- Loops and sphere maps: πFun is post-composition of sphere maps (library `Ω^→≈post∘∙`)

-- the class of a sphere map
⟦_⟧ : {A : Pointed ℓ-zero} {n : ℕ} → S₊∙ (suc n) →∙ A → π (suc n) A
⟦_⟧ {n = n} F = ∣ SphereMap→Ω (suc n) F ∣₂

module _ {A B : Pointed ℓ-zero} where

  sphere-post : (n : ℕ) (f : A →∙ B) (F : S₊∙ (suc n) →∙ A) → πFun n f ⟦ F ⟧ ≡ ⟦ f ∘∙ F ⟧
  sphere-post n f F = cong ∣_∣₂
    ( sym (Iso.rightInv (IsoSphereMapΩ (suc n)) _)
    ∙ cong (SphereMap→Ω (suc n)) (sym (funExt⁻ (cong fst (Ω^→≈post∘∙ n f)) (SphereMap→Ω (suc n) F)))
    ∙ cong (λ F' → SphereMap→Ω (suc n) (f ∘∙ F')) (Iso.leftInv (IsoSphereMapΩ (suc n)) F))

module _ {A : Pointed ℓ-zero} where

  -- every class is the class of a sphere map
  ⟦⟧-surj : {n : ℕ} (x : π (suc n) A) → ∥ Σ[ F ∈ S₊∙ (suc n) →∙ A ] ⟦ F ⟧ ≡ x ∥₁
  ⟦⟧-surj {n} = ST.elim (λ _ → isProp→isSet PT.squash₁)
    λ p → ∣ Ω→SphereMap (suc n) p , cong ∣_∣₂ (Iso.rightInv (IsoSphereMapΩ (suc n)) p) ∣₁

  -- equal classes come from merely equal sphere maps
  ⟦⟧-eq : {n : ℕ} (F F' : S₊∙ (suc n) →∙ A) → ⟦ F ⟧ ≡ ⟦ F' ⟧ → ∥ F ≡ F' ∥₁
  ⟦⟧-eq {n} F F' p = PT.map (λ q → sym (Iso.leftInv (IsoSphereMapΩ (suc n)) F)
                                    ∙ cong (Ω→SphereMap (suc n)) q ∙ Iso.leftInv (IsoSphereMapΩ (suc n)) F')
                            (Iso.fun PathIdTrunc₀Iso p)

------------------------------------------------------------------------
-- Loops in a fibre, as transposed squares (used by Deloop and the U(1) tower)

module _ {A B : Type} (F : A → B) (a : A) where

  -- Ω(fib F (F a)) ≃ Σ (r : a ≡ a) (cong F r ≡ refl), by transposing the square
  Ωfib : Iso (Σ[ r ∈ a ≡ a ] cong F r ≡ refl) (Path (fiber F (F a)) (a , refl) (a , refl))
  Iso.fun Ωfib (r , t) i = r i , λ j → t j i
  Iso.inv Ωfib p = (λ i → fst (p i)) , λ j i → snd (p i) j
  Iso.rightInv Ωfib p = refl
  Iso.leftInv Ωfib (r , t) = refl

-- Ω commutes with fibres: if A and B deloop compatibly with f, fib(f) is a loop space
module _ {A B A' B' : Type} (f : A → B) (f' : A' → B') (a : A) (a' : A')
  (σA : A ≃ (a' ≡ a')) (σB : B ≃ (f' a' ≡ f' a')) (σB0 : equivFun σB (f a) ≡ refl)
  (nat : (x : A) → equivFun σB (f x) ≡ cong f' (equivFun σA x)) where

  Ωfib≃ : fiber f (f a) ≃ Path (fiber f' (f' a')) (a' , refl) (a' , refl)
  Ωfib≃ = compEquiv
    (Σ-cong-equiv-snd (λ x → compEquiv (congEquiv σB)
      (compEquiv (compPathrEquiv σB0) (compPathlEquiv (sym (nat x))))))
    (compEquiv (Σ-cong-equiv-fst {B = λ r → cong f' r ≡ refl} σA) (isoToEquiv (Ωfib f' a')))

------------------------------------------------------------------------
-- Classes of maps into a loop space are classes of loops of maps (Stage 15, c5.2)

-- an equivalence onto a loop space can be re-based so that it is pointed (loop spaces are
-- homogeneous)
rebase : {T Z : Type} {z : Z} (t₀ : T) → T ≃ (z ≡ z) → Σ[ e ∈ T ≃ (z ≡ z) ] equivFun e t₀ ≡ refl
rebase t₀ e = compEquiv e (compPathrEquiv (sym (equivFun e t₀))) , rCancel (equivFun e t₀)

module LoopClasses (X : Type) {T : Type} {Z : Pointed ℓ-zero} (t₀ : T)
                   (e : T ≃ (pt Z ≡ pt Z)) (e₀ : equivFun e t₀ ≡ refl) where

  -- [X, T] ≅ π₁(X → Z) = Cl X 0 Z
  β : ∥ (X → T) ∥₂ ≃ fst (Cl X 0 Z)
  β = isoToEquiv (setTruncIso (equivToIso (compEquiv (equivΠCod (λ _ → e)) funExtEquiv)))

  β-0 : equivFun β ∣ (λ _ → t₀) ∣₂ ≡ GroupStr.1g (snd (Cl X 0 Z))
  β-0 = cong ∣_∣₂ (cong funExt (funExt λ _ → e₀))

-- naturality: a map of T's that is, under e and e', the loop map of a map F
module _ (X : Type) {T T' : Type} {Z : Pointed ℓ-zero} {B : Type} (F : typ Z → B)
         (t₀ : T) (e : T ≃ (pt Z ≡ pt Z)) (e₀ : equivFun e t₀ ≡ refl)
         (t₀' : T') (e' : T' ≃ (F (pt Z) ≡ F (pt Z))) (e₀' : equivFun e' t₀' ≡ refl)
         (f : T → T') (c : (t : T) → equivFun e' (f t) ≡ cong F (equivFun e t)) where

  private
    module C = LoopClasses X t₀ e e₀
    module C' = LoopClasses X {Z = B , F (pt Z)} t₀' e' e₀'

    dc : {C : Type} {b : C} (q : b ≡ b) → q ≡ refl ∙∙ q ∙∙ refl
    dc q = sym (doubleCompPath-elim refl q refl ∙ sym (rUnit _) ∙ sym (lUnit q))

  β-nat : (h : ∥ (X → T) ∥₂)
    → equivFun C'.β (ST.map (λ k x → f (k x)) h) ≡ Post X 0 (F , refl) .fst (equivFun C.β h)
  β-nat = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
    λ h → cong ∣_∣₂ (cong funExt (funExt λ x → c (h x)) ∙ dc _)

------------------------------------------------------------------------
-- Classes into a loop space commute (Eckmann–Hilton, pointwise)

Cl-Ω-comm : (X : Type) (Z : Pointed ℓ-zero) (a b : fst (Cl X 0 (Ω Z)))
  → GroupStr._·_ (snd (Cl X 0 (Ω Z))) a b ≡ GroupStr._·_ (snd (Cl X 0 (Ω Z))) b a
Cl-Ω-comm X Z = ST.elim2 (λ _ _ → isProp→isSet (squash₂ _ _))
  λ p q → cong ∣_∣₂ (λ i j x → EH 0 (λ k → p k x) (λ k → q k x) i j)

-- commutativity transfers along a group equivalence
comm-transfer : {G H : Group ℓ-zero} → GroupEquiv G H
  → ((a b : fst H) → GroupStr._·_ (snd H) a b ≡ GroupStr._·_ (snd H) b a)
  → (a b : fst G) → GroupStr._·_ (snd G) a b ≡ GroupStr._·_ (snd G) b a
comm-transfer φ c a b = invEq (congEquiv (fst φ))
  (IsGroupHom.pres· (snd φ) a b ∙ c _ _ ∙ sym (IsGroupHom.pres· (snd φ) b a))

-- **Cl X 0 A is abelian when A is (as a type) a loop space**
Cl-loop-comm : (X : Type) (A : Pointed ℓ-zero) {Z : Type} {z : Z} → typ A ≃ (z ≡ z)
  → (a b : fst (Cl X 0 A)) → GroupStr._·_ (snd (Cl X 0 A)) a b ≡ GroupStr._·_ (snd (Cl X 0 A)) b a
Cl-loop-comm X A {Z} {z} e =
  comm-transfer (πIso (post≃ X (fst (rebase (pt A) e) , snd (rebase (pt A) e))) 0) (Cl-Ω-comm X (Z , z))
