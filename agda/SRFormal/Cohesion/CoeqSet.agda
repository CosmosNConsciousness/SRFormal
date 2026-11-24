{-# OPTIONS --cubical --safe --guardedness #-}
{-
  A free ℤ-action has a set as homotopy coequalizer (Stage 13; card 106).

  [Sh] = Shulman, arXiv:1509.07584v3. [Sh] Thm {UA} 9.2: "Suppose R is a set and f : R ≃ R an
  equivalence such that for all r : R and m, n : Z, if fⁿ(r) = fᵐ(r), then m = n. (In other
  words, the induced action of Z on R is free.) Then the homotopy coequalizer of id, f : R ⇉ R
  is also a set."

  The proof is [Sh]'s. P : S¹ → Type is R over base and ua f over loop. Then:
  • Σ S¹ P is a set: a path (base, u) ≡ (base, v) is a loop p with p_* u = v; the loop is
    intLoop n for n = winding p, and transport along it is fⁿ, so freeness fixes n.
  • The coequalizer is a retract of Σ S¹ P ([Sh] cites the flattening lemma, HoTT book §6.12;
    a retraction is all the set-level statement needs). The one non-trivial square, on the
    path constructor, is filled using that R is a set (`ua→-glue`).
  No cohesion is used.
-}
module SRFormal.Cohesion.CoeqSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc)
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; ΩS¹ ; intLoop ; winding ; ΩS¹Isoℤ ; toPropElim ; toPropElim2 ; isGroupoidS¹)

-- the homotopy coequalizer of id, f : R ⇉ R
data Coeq {R : Type} (f : R → R) : Type where
  [_] : R → Coeq f
  shift : (r : R) → [ r ] ≡ [ f r ]

module _ {R : Type} (isSetR : isSet R) (e : R ≃ R) where

  private
    f f⁻ : R → R
    f = fst e
    f⁻ = invEq e

  -- the ℤ-action: fⁿ
  fpow : ℤ → R → R
  fpow (pos zero) r = r
  fpow (pos (suc n)) r = f (fpow (pos n) r)
  fpow (negsuc zero) r = f⁻ r
  fpow (negsuc (suc n)) r = f⁻ (fpow (negsuc n) r)

  -- [ r ] ≡ [ fⁿ r ] in the coequalizer
  shiftPow : (n : ℤ) (r : R) → Path (Coeq f) [ r ] [ fpow n r ]
  shiftPow (pos zero) r = refl
  shiftPow (pos (suc n)) r = shiftPow (pos n) r ∙ shift (fpow (pos n) r)
  shiftPow (negsuc zero) r = cong [_] (sym (secEq e r)) ∙ sym (shift (f⁻ r))
  shiftPow (negsuc (suc n)) r =
    shiftPow (negsuc n) r ∙ cong [_] (sym (secEq e _)) ∙ sym (shift (f⁻ (fpow (negsuc n) r)))

  -- the family over S¹
  P : S¹ → Type
  P base = R
  P (loop i) = ua e i

  isSetP : (x : S¹) → isSet (P x)
  isSetP = toPropElim (λ _ → isPropIsSet) isSetR

  -- transport along intLoop n is fⁿ
  substP : (n : ℤ) (u : R) → subst P (intLoop n) u ≡ fpow n u
  substP (pos zero) u = transportRefl u
  substP (pos (suc n)) u =
    substComposite P (intLoop (pos n)) loop u ∙ uaβ e _ ∙ cong f (substP (pos n) u)
  substP (negsuc zero) u = ~uaβ e u
  substP (negsuc (suc n)) u =
    substComposite P (intLoop (negsuc n)) (sym loop) u ∙ ~uaβ e _ ∙ cong f⁻ (substP (negsuc n) u)

  ------------------------------------------------------------------------
  -- Σ S¹ P is a set when the action is free

  module _ (free : (r : R) (m n : ℤ) → fpow n r ≡ fpow m r → m ≡ n) where

    private
      base-case : (u v : R) (p q : ΩS¹)
        → PathP (λ i → P (p i)) u v → PathP (λ i → P (q i)) u v → p ≡ q
      base-case u v p q r s =
        sym (Iso.leftInv ΩS¹Isoℤ p) ∙ cong intLoop w ∙ Iso.leftInv ΩS¹Isoℤ q
        where
        t : (l : ΩS¹) → PathP (λ i → P (l i)) u v → fpow (winding l) u ≡ v
        t l r' = sym (substP (winding l) u) ∙ cong (λ l' → subst P l' u) (Iso.leftInv ΩS¹Isoℤ l)
                 ∙ fromPathP r'
        w : winding p ≡ winding q
        w = free u (winding p) (winding q) (t q s ∙ sym (t p r))

      loops-eq : (x y : S¹) (u : P x) (v : P y) (p q : x ≡ y)
        → PathP (λ i → P (p i)) u v → PathP (λ i → P (q i)) u v → p ≡ q
      loops-eq = toPropElim2
        (λ x y → isPropΠ2 λ _ _ → isPropΠ2 λ p q → isPropΠ2 λ _ _ → isGroupoidS¹ x y p q)
        base-case

    isSetΣP : isSet (Σ S¹ P)
    isSetΣP (x , u) (y , v) =
      isOfHLevelRetractFromIso 1 (invIso ΣPathIsoPathΣ)
        λ (p , r) (q , s) → Σ≡Prop (λ l → isOfHLevelPathP' 1 (isSetP y) _ _) (loops-eq x y u v p q r s)

  ------------------------------------------------------------------------
  -- The coequalizer is a retract of Σ S¹ P

  -- the square on the path constructor: R is a set, so the transports inside ua→ can be
  -- straightened by filling squares in R
  module _ {B : Type} {f₀ f₁ : R → B} (h : (a : R) → f₀ a ≡ f₁ (f a)) (a : R) where

    private
      t : (i : I) → R
      t i = transp (λ j → ua e (~ j ∧ i)) (~ i) (ua-gluePathExt e i a)

      lem : f (transport (sym (ua e)) (f a)) ≡ f a
      lem = secEq e _ ∙ transportRefl _

      m : t i1 ≡ a
      m = ~uaβ e (f a) ∙ retEq e a

      Q : Square (refl {x = a}) m (λ i → t i) refl
      Q = isSet→isSet' isSetR refl m (λ i → t i) refl

      L : Square (cong f m) (refl {x = f a}) lem refl
      L = isSet→isSet' isSetR (cong f m) refl lem refl

    ua→-glue : PathP (λ i → ua→ {e = e} {B = λ _ → B} {f₀ = f₀} {f₁ = f₁} h i (ua-gluePathExt e i a) ≡ h a i)
                     refl refl
    ua→-glue i k =
      hcomp (λ j → λ { (i = i0) → f₀ a ; (i = i1) → f₁ (L j k) ; (k = i1) → h a i })
            (h (Q i k) i)

  toΣ : Coeq f → Σ S¹ P
  toΣ [ r ] = base , r
  toΣ (shift r i) = loop i , ua-gluePathExt e i r

  private
    F : (x : S¹) → P x → Coeq f
    F base = [_]
    F (loop i) = ua→ {e = e} {B = λ _ → Coeq f} {f₀ = [_]} {f₁ = [_]} shift i

  fromΣ : Σ S¹ P → Coeq f
  fromΣ (x , y) = F x y

  fromΣ-toΣ : (c : Coeq f) → fromΣ (toΣ c) ≡ c
  fromΣ-toΣ [ r ] = refl
  fromΣ-toΣ (shift r i) = ua→-glue {B = Coeq f} {f₀ = [_]} {f₁ = [_]} shift r i

  -- **[Sh] Thm 9.2**: the coequalizer of a free action is a set
  isSetCoeq : (free : (r : R) (m n : ℤ) → fpow n r ≡ fpow m r → m ≡ n) → isSet (Coeq f)
  isSetCoeq free = isSetRetract toΣ fromΣ fromΣ-toΣ (isSetΣP free)
