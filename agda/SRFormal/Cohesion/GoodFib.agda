{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Good fibrations: discrete fibres descend along the shape unit (Stage 14, c2; card 110).
  [My] = Myers, arXiv:2106.15390v2; [GF] = Myers, "Good fibrations through the modal prism".

  • [My] Prop 2.2.3 ([GF] Thm 6.1): "Let π : E → B and suppose that there is a crisp, discrete
    type F so that for all b : B, ∥fib_π(b) = F∥. Then π is an ∞-cover", i.e. its ʃ-naturality
    square is a pullback (`isInfCover`).
  • [My] Lemma 2.4.1: "Let G be a crisp higher group (that is, BG is a crisply pointed
    0-connected type). Then any crisp map f :: X → BG is a ʃ-fibration." Here: ʃ fib_f(pt) ≃
    fib_ʃf(pt^ʃ) (`shape-fibre`).

  Both are the argument of cards 80 and 108, made general. The fibres are merely F, so the family
  of fibres lands in BAut F, which is discrete (card 105, `conn-discrete`, and R♭). It therefore
  descends along σ : B → ʃB (NullLemmas, `descent`), and its total space is the shape of E.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.CommRing
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.NullLemmas using (descent)
open import SRFormal.EMRecognition using (Conn)

module SRFormal.Cohesion.GoodFib
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (conn-discrete)

S : Unit → Type
S = Line Rring

ʃ : Type → Type
ʃ X = Null S X

ʃ-map : {X Y : Type} → (X → Y) → ʃ X → ʃ Y
ʃ-map f = rec (isNull-Null S) (∣_∣ ∘ f)

------------------------------------------------------------------------
-- Fibres of a projection, and fibres along an equivalence over the base

module _ {C : Type} (𝒬 : C → Type) where

  fiberFst : (c : C) → fiber (fst {B = 𝒬}) c ≃ 𝒬 c
  fiberFst c = isoToEquiv (iso (λ ((c' , q) , p) → subst 𝒬 p q) (λ q → (c , q) , refl)
    (λ q → substRefl {B = 𝒬} q)
    (λ ((c' , q) , p) i → ((p (~ i)) , subst-filler 𝒬 p q (~ i)) , λ j → p (~ i ∨ j)))

  -- if g agrees with fst after an equivalence A ≃ Σ C 𝒬, the fibres of g are the values of 𝒬
  fiber-over : {A : Type} (e : A ≃ Σ C 𝒬) (g : A → C) (h : (a : A) → fst (equivFun e a) ≡ g a)
    (c : C) → fiber g c ≃ 𝒬 c
  fiber-over e g h c =
    compEquiv (Σ-cong-equiv-snd (λ a → compPathlEquiv (h a)))
    (compEquiv (Σ-cong-equiv-fst {B = λ w → fst w ≡ c} e) (fiberFst c))

------------------------------------------------------------------------
-- ʃ(Σ B P) ≃ ʃ(Σ B (ʃ ∘ P))

module _ {B : Type} (P : B → Type) where

  private
    m : Σ B P → Σ B (ʃ ∘ P)
    m (b , p) = b , ∣ p ∣

    inv' : Σ B (ʃ ∘ P) → ʃ (Σ B P)
    inv' (b , z) = rec (isNull-Null S) (λ p → ∣ b , p ∣) z

    inv : ʃ (Σ B (ʃ ∘ P)) → ʃ (Σ B P)
    inv = rec (isNull-Null S) inv'

    sec' : (b : B) (z : ʃ (P b)) → ʃ-map m (inv' (b , z)) ≡ ∣ b , z ∣
    sec' b = elim (λ _ → isNull≡ (isNull-Null S)) (λ p → refl)

  ʃΣʃ : ʃ (Σ B P) ≃ ʃ (Σ B (ʃ ∘ P))
  ʃΣʃ = isoToEquiv (iso (ʃ-map m) inv
    (elim (λ _ → isNull≡ (isNull-Null S)) (λ (b , z) → sec' b z))
    (elim (λ _ → isNull≡ (isNull-Null S)) (λ _ → refl)))

------------------------------------------------------------------------
-- BAut of a crisp discrete type is discrete

module _ (@♭ F : Type) (@♭ nF : isNull S F) where

  BAut : Type₁
  BAut = Σ[ X ∈ Type ] ∥ X ≃ F ∥₁

  private
    b₀ : BAut
    b₀ = F , ∣ idEquiv F ∣₁

    BAut-path : (X Y : BAut) → (fst X ≡ fst Y) ≃ (X ≡ Y)
    BAut-path X Y = Σ≡PropEquiv (λ _ → PT.squash₁)

    BAut-Conn : Conn BAut
    BAut-Conn X Y =
      PT.map2 (λ e f → equivFun (BAut-path X Y) (ua (compEquiv e (invEquiv f)))) (snd X) (snd Y)

    Ωb₀-null : isNull S (b₀ ≡ b₀)
    Ωb₀-null = equivPreservesIsNull (invEquiv (compEquiv (invEquiv (BAut-path b₀ b₀)) univalence))
                 (isNullEquiv nF nF)

  BAut-null : isNull S BAut
  BAut-null = r♭→ BAut (conn-discrete b₀ BAut-Conn (r♭← (b₀ ≡ b₀) Ωb₀-null))

  BAut-fibre-null : (X : BAut) → isNull S (fst X)
  BAut-fibre-null X = PT.rec isPropIsNull (λ e → equivPreservesIsNull (invEquiv e) nF) (snd X)

------------------------------------------------------------------------
-- Descent of a family of fibres merely equal to F

module Descend {B : Type} (@♭ F : Type) (@♭ nF : isNull S F)
               (P : B → Type) (mere : (b : B) → ∥ P b ≃ F ∥₁) where

  Ĝ : ʃ B → BAut F nF
  Ĝ = rec (BAut-null F nF) (λ b → P b , mere b)

  -- the descended family: 𝒫 ∣ b ∣ = P b
  𝒫 : ʃ B → Type
  𝒫 y = fst (Ĝ y)

  𝒫-null : (y : ʃ B) → isNull S (𝒫 y)
  𝒫-null y = BAut-fibre-null F nF (Ĝ y)

  -- ʃ(Σ B P) ≃ Σ ʃB 𝒫, over ʃB
  ʃtotal : ʃ (Σ B P) ≃ Σ (ʃ B) 𝒫
  ʃtotal = descent S 𝒫 𝒫-null

  ʃtotal-fst : (z : ʃ (Σ B P)) → fst (equivFun ʃtotal z) ≡ ʃ-map fst z
  ʃtotal-fst = elim (λ _ → isNull≡ (isNull-Null S)) (λ _ → refl)

------------------------------------------------------------------------
-- ∞-covers ([My] Def 2.2.2): the ʃ-naturality square is a pullback

-- the canonical map on fibres of the ʃ-naturality square of π, over b
φ : {E B : Type} (π : E → B) (b : B) → fiber π b → fiber (ʃ-map π) ∣ b ∣
φ π b (e , q) = ∣ e ∣ , cong ∣_∣ q

isInfCover : {E B : Type} (π : E → B) → Type
isInfCover {B = B} π = (b : B) → isEquiv (φ π b)

-- [My] Prop 2.2.3 for a projection
module _ {B : Type} (@♭ F : Type) (@♭ nF : isNull S F)
         (P : B → Type) (mere : (b : B) → ∥ P b ≃ F ∥₁) where

  open Descend F nF P mere

  private
    -- the fibre of ʃ fst over ∣ b ∣ is P b
    ψ : (b : B) → fiber (ʃ-map (fst {B = P})) ∣ b ∣ ≃ P b
    ψ b = fiber-over 𝒫 ʃtotal (ʃ-map fst) ʃtotal-fst ∣ b ∣

    ψφ : (b : B) (w : fiber (fst {B = P}) b) → equivFun (ψ b) (φ fst b w) ≡ equivFun (fiberFst P b) w
    ψφ b ((b' , p) , q) = J (λ b q → equivFun (ψ b) (φ fst b ((b' , p) , q)) ≡ subst P q p)
      (cong (λ (r : Path (ʃ B) ∣ b' ∣ ∣ b' ∣) → subst 𝒫 r p) (sym (rUnit refl))) q

  fst-isInfCover : isInfCover (fst {B = P})
  fst-isInfCover b = subst isEquiv (funExt λ w → cong (invEq (ψ b)) (sym (ψφ b w)) ∙ retEq (ψ b) (φ fst b w))
    (snd (compEquiv (fiberFst P b) (invEquiv (ψ b))))

-- [My] Prop 2.2.3 ([GF] Thm 6.1): fibres merely a crisp discrete F make π an ∞-cover
module _ {E B : Type} (@♭ F : Type) (@♭ nF : isNull S F) (π : E → B)
         (mere : (b : B) → ∥ fiber π b ≃ F ∥₁) where

  private
    α : E ≃ Σ B (fiber π)
    α = isoToEquiv (iso (λ e → π e , e , refl) (λ (b , e , q) → e) (λ (b , e , q) → ΣPathP (q , ΣPathP (refl , λ i j → q (i ∧ j)))) (λ _ → refl))

    path : Path (Σ[ E' ∈ Type ] (E' → B)) (E , π) (Σ B (fiber π) , fst)
    path = ΣPathP (ua α , ua→ (λ e → refl))

  infCover : isInfCover π
  infCover = subst (λ (E' , π') → isInfCover π') (sym path) (fst-isInfCover F nF (fiber π) mere)

------------------------------------------------------------------------
-- [My] Lemma 2.4.1: a crisp map into a crisp 0-connected type is a ʃ-fibration

module _ {@♭ X BG : Type} (@♭ f : X → BG) (@♭ pt : BG) (@♭ conn : Conn BG) where

  private
    F : Type
    F = ʃ (fiber f pt)

    Q : BG → Type
    Q b = ʃ (fiber f b)

    mere : (b : BG) → ∥ Q b ≃ F ∥₁
    mere b = PT.map (λ p → pathToEquiv (cong Q (sym p))) (conn pt b)

    open Descend F (isNull-Null S) Q mere

    α : X ≃ Σ BG (fiber f)
    α = isoToEquiv (iso (λ x → f x , x , refl) (λ (b , x , q) → x) (λ (b , x , q) → ΣPathP (q , ΣPathP (refl , λ i j → q (i ∧ j)))) (λ _ → refl))

    -- ʃX ≃ Σ ʃBG 𝒫, over ʃBG
    e : ʃ X ≃ Σ (ʃ BG) 𝒫
    e = compEquiv (nullPreservesEquiv S α) (compEquiv (ʃΣʃ (fiber f)) ʃtotal)

    e-fst : (z : ʃ X) → fst (equivFun e z) ≡ ʃ-map f z
    e-fst = elim (λ _ → isNull≡ (isNull-Null S)) (λ _ → refl)

  -- **ʃ fib_f(pt) ≃ fib_ʃf(pt^ʃ)**
  shape-fibre : fiber (ʃ-map f) ∣ pt ∣ ≃ ʃ (fiber f pt)
  shape-fibre = fiber-over 𝒫 e (ʃ-map f) e-fst ∣ pt ∣

  -- it sends the image of a point of the fibre to its shape class (Stage 15)
  shape-fibre-φ : (w : fiber f pt) → equivFun shape-fibre (φ f pt w) ≡ ∣ w ∣
  shape-fibre-φ (x , q) = J (λ b q → equivFun (fiber-over 𝒫 e (ʃ-map f) e-fst ∣ b ∣) (φ f b (x , q)) ≡ ∣ x , q ∣)
    (cong (λ (r : Path (ʃ BG) ∣ f x ∣ ∣ f x ∣) → subst 𝒫 r ∣ x , refl ∣) (sym (rUnit refl))
     ∙ substRefl {B = 𝒫} {x = ∣ f x ∣} w₀) q
    where
    w₀ : ʃ (fiber f (f x))
    w₀ = ∣ x , refl ∣
