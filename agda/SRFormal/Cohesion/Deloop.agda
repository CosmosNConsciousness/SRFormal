{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The hexagon deloops (Stage 15, c5.1; card 115). [My] = Myers, arXiv:2106.15390v2, Thm 2.4.2,
  last sentence: when G is deloopable, the hexagon of G is the loop space of the hexagon of BG.

  For a crisp pointed connected BG whose loop space G = (pt ≡ pt) is also connected, compare
      L = the hexagon of the higher group ΩG, i.e. of BG' := G = ΩBG with base point refl,
      U = the hexagon of G, i.e. of BG.
  Each corner of L is the loop space of the matching corner of U:
      eG   : L.G   ≃ Ω U.G          (transposition of 2-loops, `flip`)
      eʃG  : ʃ L.G ≃ Ω ʃU.G          (ʃ commutes with Ω on crisp connected types; [My] Lemma 2.4.1)
      eg   : L.g   ≃ Ω U.g           (Ω commutes with fibres, and with ♭: [Sh] Thm 6.1)
      eʃg  : ʃ L.g ≃ Ω ʃU.g          (U.g is connected)
      eG∞  : L.G∞  ≃ Ω U.G∞
      e♭G∞ : ♭L.G∞ ≃ Ω ♭U.G∞
  each sending the base point to refl. Under them the maps of L are the loop maps of the maps of
  U (pointwise homotopies `…-compat`): σG, θ, σg, ʃθ, π∞ and j = π∞ ∘ (−)♭.

  So the long sequences of U continue one step to the left through Ω, and π₀ of maps from X into
  a corner of L is π₁ of maps into the corner of U, a group (ClassGroups, DeloopClasses).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPathlEquiv ; compPathrEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit ; lCancel ; rCancel)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.CommRing
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)
import SRFormal.Cohesion.Hexagon
open import SRFormal.Cohesion.FibreGroups using (Ωfib)

module SRFormal.Cohesion.Deloop
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open import SRFormal.Cohesion.FlatPath J♭crisp using (flat-path ; ε-decode ; con≡ ; con≡-refl ; ε-con≡ ; decode)
open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (♭-Conn)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭←
  using (S ; ʃ ; ʃ-map ; φ ; shape-fibre ; shape-fibre-φ)

------------------------------------------------------------------------
-- ʃ commutes with Ω on crisp connected types ([My] Lemma 2.4.1 for a point)

module _ {@♭ A : Type} (@♭ a : A) (@♭ cA : Conn A) where

  private
    f : Unit → A
    f _ = a

    ʃUnit-contr : isContr (ʃ Unit)
    ʃUnit-contr = ∣ tt ∣ , elim (λ _ → isNull≡ (isNull-Null S)) (λ _ → refl)

    c₁ : Path (ʃ A) (∣ a ∣) (∣ a ∣) ≃ fiber (ʃ-map f) (∣ a ∣)
    c₁ = invEquiv (isoToEquiv (Σ-contractFstIso {B = λ u → ʃ-map f u ≡ (∣ a ∣)} ʃUnit-contr))

    c₃ : ʃ (fiber f a) ≃ ʃ (a ≡ a)
    c₃ = nullPreservesEquiv S (isoToEquiv (iso snd (λ p → tt , p) (λ _ → refl) (λ _ → refl)))

    C : Path (ʃ A) (∣ a ∣) (∣ a ∣) ≃ ʃ (a ≡ a)
    C = compEquiv c₁ (compEquiv (shape-fibre f a cA) c₃)

    C-σ : (p : a ≡ a) → equivFun C (cong ∣_∣ p) ≡ ∣ p ∣
    C-σ p = cong (equivFun c₃) (shape-fibre-φ f a cA (tt , p))

  -- opaque: only its value on shape classes (Ωʃ-σ) is used
  opaque
    Ωʃ : ʃ (a ≡ a) ≃ Path (ʃ A) (∣ a ∣) (∣ a ∣)
    Ωʃ = invEquiv C

    Ωʃ-σ : (p : a ≡ a) → equivFun Ωʃ ∣ p ∣ ≡ cong ∣_∣ p
    Ωʃ-σ p = cong (invEq C) (sym (C-σ p)) ∙ retEq C (cong ∣_∣ p)

------------------------------------------------------------------------
-- ♭ of a crisp equivalence

♭-equiv : {@♭ A B : Type} (@♭ e : A ≃ B) → ♭ A ≃ ♭ B
♭-equiv e = isoToEquiv (iso (♭-map (equivFun e)) (♭-map (invEq e))
  (♭-ind _ (λ b → con≡ (secEq e b)))
  (♭-ind _ (λ a → con≡ (retEq e a))))

-- con≡ respects crisp paths between crisp paths
con≡-cong : {@♭ A : Type} {@♭ u v : A} {@♭ p q : u ≡ v} (@♭ h : p ≡ q) → con≡ p ≡ con≡ q
con≡-cong {p = p} {q} h = fst (J♭crisp (λ p q _ → con≡ p ≡ con≡ q) (λ _ → refl)) p q h

------------------------------------------------------------------------
-- The comparison

module Deloop (@♭ BG : Type) (@♭ pt : BG) (@♭ conn : Conn BG) (@♭ connΩ : Conn (pt ≡ pt)) where

  module U = SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← BG pt conn
  module L = SRFormal.Cohesion.Hexagon J♭crisp ♭crisp ∥∥crisp Rring r♭→ r♭← (pt ≡ pt) refl connΩ

  ----------------------------------------------------------------------
  -- G

  flip : L.G → Path U.G refl refl
  flip l i j = l j i

  eG : L.G ≃ Path U.G refl refl
  eG = isoToEquiv (iso flip flip (λ _ → refl) (λ _ → refl))

  ----------------------------------------------------------------------
  -- ʃG

  eʃG : ʃ L.G ≃ Path (ʃ U.G) (∣ refl ∣) (∣ refl ∣)
  eʃG = compEquiv (nullPreservesEquiv S eG) (Ωʃ {A = U.G} refl connΩ)

  σG-compat : (l : L.G) → equivFun eʃG (L.σG l) ≡ cong U.σG (flip l)
  σG-compat l = Ωʃ-σ {A = U.G} refl connΩ (flip l)

  ----------------------------------------------------------------------
  -- g: Ω(fib ε) ≃ fib(Ω ε) ≃ fib(ε on Ω)  ([Sh] Thm 6.1, [My] Lemma 2.1.3)

  eg : L.g ≃ Path U.g U.g₀ U.g₀
  eg = compEquiv
    (Σ-cong-equiv (invEquiv (isoToEquiv (flat-path pt pt))) (λ v → compPathlEquiv (ε-decode pt pt v)))
    (isoToEquiv (Ωfib (ε {A = BG}) (con pt)))

  private
    -- the transposed square of a pair (r , t), at r = refl up to a path
    θ-lem : (r : con pt ≡ con pt) (e : refl ≡ r) (l : Path (pt ≡ pt) refl refl)
      → Iso.fun (Ωfib (ε {A = BG}) (con pt)) (r , cong (cong ε) (sym e) ∙ l) ≡ cong U.θ (flip l)
    θ-lem r e l = J (λ r e → Iso.fun (Ωfib (ε {A = BG}) (con pt)) (r , cong (cong ε) (sym e) ∙ l) ≡ cong U.θ (flip l))
      (cong (λ t → Iso.fun (Ωfib (ε {A = BG}) (con pt)) (refl , t)) (sym (lUnit l))) e

    ε-con≡-refl : ε-con≡ (refl {x = pt}) ≡ cong (cong ε) (con≡-refl pt)
    ε-con≡-refl = snd (J♭crisp (λ u v p → cong ε (con≡ p) ≡ p) (λ u → cong (cong ε) (con≡-refl u))) pt

  θ-compat : (l : L.G) → equivFun eg (L.θ l) ≡ cong U.θ (flip l)
  θ-compat l =
    cong (λ t → Iso.fun (Ωfib (ε {A = BG}) (con pt)) (con≡ refl , t ∙ l)) ε-con≡-refl
    ∙ θ-lem (con≡ refl) (sym (con≡-refl pt)) l

  ----------------------------------------------------------------------
  -- ʃg: U.g is connected, so ʃ commutes with its loops

  g-conn : Conn U.g
  g-conn w w' = PT.rec2 PT.squash₁ (λ p q → ∣ p ∙ sym q ∣₁) (to-base w) (to-base w')
    where
    to-base : (w : U.g) → ∥ w ≡ U.g₀ ∥₁
    to-base (u , s) = PT.rec PT.squash₁ (λ a → J (λ u b → (s : ε u ≡ pt) → ∥ (u , s) ≡ U.g₀ ∥₁)
        (λ s → PT.map (cong (λ s → (con pt , s))) (connΩ s refl)) (sym a) s)
      (♭-Conn conn u (con pt))

  eʃg : ʃ L.g ≃ Path (ʃ U.g) (∣ U.g₀ ∣) (∣ U.g₀ ∣)
  eʃg = compEquiv (nullPreservesEquiv S eg) (Ωʃ U.g₀ g-conn)

  σg-compat : (w : L.g) → equivFun eʃg (L.σg w) ≡ cong U.σg (equivFun eg w)
  σg-compat w = Ωʃ-σ U.g₀ g-conn (equivFun eg w)

  ʃθ-compat : (z : ʃ L.G) → equivFun eʃg (L.ʃθ z) ≡ cong U.ʃθ (equivFun eʃG z)
  ʃθ-compat = elim (λ _ → isNull≡ (isNull≡ (isNull-Null S)))
    (λ l → σg-compat (L.θ l) ∙ cong (cong U.σg) (θ-compat l)
           ∙ cong (cong U.ʃθ) (sym (σG-compat l)))

  ----------------------------------------------------------------------
  -- G∞ = fib(σG)

  eʃG-pt : equivFun eʃG (∣ refl ∣) ≡ refl
  eʃG-pt = σG-compat refl

  private

    -- the fibrewise step: ∣ l ∣ ≡ ∣ refl ∣  ≃  cong σG (flip l) ≡ refl
    step : (l : L.G) → (L.σG l ≡ ∣ refl ∣) ≃ (cong U.σG (flip l) ≡ refl)
    step l = compEquiv (congEquiv eʃG)
      (compEquiv (compPathlEquiv (sym (σG-compat l))) (compPathrEquiv eʃG-pt))

  eG∞ : L.G∞ ≃ Path U.G∞ (refl , refl) (refl , refl)
  eG∞ = compEquiv (Σ-cong-equiv-snd step)
    (compEquiv (Σ-cong-equiv-fst {B = λ m → cong U.σG m ≡ refl} eG)
               (isoToEquiv (Ωfib U.σG refl)))

  π∞-compat : (x : L.G∞) → cong U.π∞ (equivFun eG∞ x) ≡ flip (L.π∞ x)
  π∞-compat x = refl

  ----------------------------------------------------------------------
  -- ♭G∞ and j = π∞ ∘ (−)♭

  e♭G∞ : ♭ L.G∞ ≃ Path (♭ U.G∞) (con (refl , refl)) (con (refl , refl))
  e♭G∞ = compEquiv (♭-equiv eG∞) (invEquiv (isoToEquiv (flat-path (refl , refl) (refl , refl))))

  j-compat : (v : ♭ L.G∞) → cong (λ w → U.π∞ (ε w)) (equivFun e♭G∞ v) ≡ flip (L.π∞ (ε v))
  j-compat v = cong (cong U.π∞) (ε-decode (refl , refl) (refl , refl) (♭-map (equivFun eG∞) v)
                                 ∙ ε-natural (equivFun eG∞) v)

  ----------------------------------------------------------------------
  -- base points go to refl

  eg-pt : equivFun eg L.g₀ ≡ refl
  eg-pt = θ-compat refl

  eʃg-pt : equivFun eʃg (∣ L.g₀ ∣) ≡ refl
  eʃg-pt = σg-compat L.g₀ ∙ cong (cong U.σg) eg-pt

  eG∞-pt : equivFun eG∞ (refl , refl) ≡ refl
  eG∞-pt = cong (λ t → Iso.fun (Ωfib U.σG refl) (refl , t))
    (cong (_∙ eʃG-pt) (sym (rUnit (sym eʃG-pt))) ∙ lCancel eʃG-pt)

  e♭G∞-pt : equivFun e♭G∞ (con (refl , refl)) ≡ refl
  e♭G∞-pt = con≡-cong eG∞-pt ∙ con≡-refl (refl , refl)
