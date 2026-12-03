{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Generic facts about a group isomorphism Φ : G ≅ π_{k+1}(A) when Ω^{k+1}A is a set.
  They are the type-theoretic content shared by P3 Prop 2.5, Thm 3.5 (Steps 2′, 3), Thm 4.1 and
  Thm 4.6:
    • the canonical term refl has the unit class;
    • each class is represented by an actual (k+1)-loop, a term of the (k+1)-th identity type;
    • Φ(g⁻¹) = Φ(g)⁻¹, and the representing loop of g⁻¹ is the inverse path;
    • the composite of the loop of g with the loop of g⁻¹ is refl;
    • the class cancelling Φ(g) is exactly Φ(g⁻¹).
-}
module SRFormal.Witness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base

module Witness {ℓ : Level} (G : Group ℓ) (A : Pointed ℓ) (k : ℕ)
         (Φ : GroupIso G (πGr k A))
         (setΩ : isSet (typ ((Ω^ (suc k)) A))) where

  private
    module G = GroupStr (snd G)
    module H = GroupStr (snd (πGr k A))
    module TH = GroupTheory (πGr k A)

  -- Φ and its inverse Ψ ("the class of")
  Φf : fst G → π (suc k) A
  Φf = Iso.fun (fst Φ)

  Ψ : GroupIso (πGr k A) G
  Ψ = invGroupIso Φ

  Ψf : π (suc k) A → fst G
  Ψf = Iso.fun (fst Ψ)

  -- every class is represented by a (k+1)-loop
  loopOf : fst G → typ ((Ω^ (suc k)) A)
  loopOf g = ST.rec setΩ (idfun _) (Φf g)

  loopOf-class : (g : fst G) → ∣ loopOf g ∣₂ ≡ Φf g
  loopOf-class g =
    ST.elim {B = λ x → ∣ ST.rec setΩ (idfun _) x ∣₂ ≡ x}
      (λ _ → isOfHLevelPath 2 squash₂ _ _) (λ _ → refl) (Φf g)

  -- Ψ ∘ Φ = id
  Ψ∘Φ : (g : fst G) → Ψf (Φf g) ≡ g
  Ψ∘Φ = Iso.leftInv (fst Φ)

  -- the class of the loop of g is g
  loopOf-has-class : (g : fst G) → Ψf ∣ loopOf g ∣₂ ≡ g
  loopOf-has-class g = cong Ψf (loopOf-class g) ∙ Ψ∘Φ g

  -- the canonical term refl has the unit class
  refl-class : Ψf ∣ refl ∣₂ ≡ G.1g
  refl-class = IsGroupHom.pres1 (snd Ψ)

  -- Φ(g⁻¹) is the inverse class
  Φ-inv : (g : fst G) → Φf (G.inv g) ≡ H.inv (Φf g)
  Φ-inv = IsGroupHom.presinv (snd Φ)

  Φ-cancel : (g : fst G) → Φf g H.· Φf (G.inv g) ≡ H.1g
  Φ-cancel g = cong (Φf g H.·_) (Φ-inv g) ∙ H.·InvR (Φf g)

  -- the loop of g⁻¹ is the inverse path of the loop of g
  loopOf-inv : (g : fst G) → loopOf (G.inv g) ≡ sym (loopOf g)
  loopOf-inv g =
    cong (ST.rec setΩ (idfun _))
      (loopOf-class (G.inv g) ∙ Φ-inv g ∙ cong H.inv (sym (loopOf-class g)))

  -- the loops compose as the group: the loop of g · h is the concatenation
  loopOf-hom : (g h : fst G) → loopOf (g G.· h) ≡ loopOf g ∙ loopOf h
  loopOf-hom g h = cong (ST.rec setΩ (idfun _))
    (loopOf-class (g G.· h) ∙ IsGroupHom.pres· (snd Φ) g h
      ∙ cong₂ H._·_ (sym (loopOf-class g)) (sym (loopOf-class h)))

  -- the composite of the loop of g with the loop of g⁻¹ is refl
  loopOf-cancel : (g : fst G) → loopOf g ∙ loopOf (G.inv g) ≡ refl
  loopOf-cancel g = cong (loopOf g ∙_) (loopOf-inv g) ∙ rCancel (loopOf g)

  -- the class of the inverse loop is the inverse class
  sym-loop-class : (g : fst G) → Ψf ∣ sym (loopOf g) ∣₂ ≡ G.inv g
  sym-loop-class g = cong (λ p → Ψf ∣ p ∣₂) (sym (loopOf-inv g)) ∙ loopOf-has-class (G.inv g)

  -- if g = h, the loop of g composed with the inverse of the loop of h is refl
  loop-sym-cancel : {g h : fst G} → g ≡ h → loopOf g ∙ sym (loopOf h) ≡ refl
  loop-sym-cancel {g} p = cong (λ z → loopOf g ∙ sym (loopOf z)) (sym p) ∙ rCancel (loopOf g)

  -- the class that cancels Φ(g) is exactly the class of g⁻¹
  cancels→ : (g : fst G) (x : π (suc k) A) → Φf g H.· x ≡ H.1g → Ψf x ≡ G.inv g
  cancels→ g x p =
    cong Ψf (TH.invUniqueR {g = Φf g} p)
    ∙ IsGroupHom.presinv (snd Ψ) (Φf g)
    ∙ cong G.inv (Iso.leftInv (fst Φ) g)

  cancels← : (g : fst G) (x : π (suc k) A) → Ψf x ≡ G.inv g → Φf g H.· x ≡ H.1g
  cancels← g x p =
    cong (Φf g H.·_) (sym (Iso.rightInv (fst Φ) x) ∙ cong Φf p) ∙ Φ-cancel g

  cancels-iff : (g : fst G) (x : π (suc k) A)
    → ((Φf g H.· x ≡ H.1g) → Ψf x ≡ G.inv g) × ((Ψf x ≡ G.inv g) → Φf g H.· x ≡ H.1g)
  cancels-iff g x = cancels→ g x , cancels← g x
