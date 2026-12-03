{-# OPTIONS --cubical --safe --guardedness #-}
{-
  π₁(ℝP³) ≅ ℤ/2 (Step 2 of 3 December; card 189).

  agda/cubical's `RP 3` (Buchholtz–Rijke) has the double cover cov⁻¹ whose total space is S³; at
  the base point x₀ = inr tt its fibre is Bool.
  • `φ`: the monodromy of the cover, ℓ ↦ transport of `true` along ℓ.
  • `π₁≃Bool`: φ induces ∥ x₀ ≡ x₀ ∥₂ ≃ Bool. Its fibres are the path types of the total space
    S³, which is 2-connected, so φ is a 0-connected map and an equivalence on set truncations.
  • `φ-hom`: φ is a homomorphism into ℤ/2 (`BoolGroup`), since every transport of Bool is c ⊕ −.
  • **`π₁RP3≅ℤ/2`**: π₁(ℝP³, x₀) ≅ ℤ/2 as groups.
  • `isPropGroupIsoBool`: a group has at most one isomorphism onto ℤ/2.
  • **`π₁RP3≅ℤ/2-at`**: so π₁(ℝP³, x) ≅ ℤ/2 at every point x (ℝP³ is connected, card 176).
  With the cited closed-manifold shape (SO(3) ≅ ℝP³), this gives π₁(ʃSO(3)) ≅ ℤ/2
  (`π₁ʃSO3≅ℤ/2`, `Cohesion/SO3Level.agda`).
-}
module SRFormal.RP3Pi1 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt ; tt*)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.NatMinusOne using (ℕ₋₁ ; ℕ→ℕ₋₁)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Truncation as Tr using (hLevelTrunc ; isOfHLevelTrunc)
open import Cubical.HITs.Truncation.Properties using (setTruncTrunc2Iso)
open import Cubical.HITs.Susp using (Susp ; north)
open import Cubical.HITs.Sn using (S)
open import Cubical.HITs.Pushout using () renaming (inr to pinr)
open import Cubical.HITs.RPn using (RP ; cov⁻¹ ; TotalCov≃Sn)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Homotopy.Group.Base using (πGr)

open import SRFormal.RP3 using (RP3-conn)
open import Cubical.Data.Sum using (inl ; inr)

open BoolReflection

private
  n3 : ℕ₋₁
  n3 = ℕ→ℕ₋₁ 3

  Fib : RP n3 → Type
  Fib x = fst (cov⁻¹ n3 x)

  Tot : Type
  Tot = Σ (RP n3) Fib

x₀ : RP n3
x₀ = pinr tt

-- the monodromy of the double cover
φ : x₀ ≡ x₀ → Bool
φ ℓ = subst Fib ℓ true

private
  tr-⊕ : (P : Bool ≡ Bool) (b : Bool) → transport P b ≡ transport P false ⊕ b
  tr-⊕ P b = funExt⁻ (categorize P) b ∙ transportRefl _

-- S 3 is 3-connected (isConnected 4)
private
  S-conn : (n : ℕ) → isConnected (suc n) (S (ℕ→ℕ₋₁ n))
  S-conn zero = isConnectedSusp 0 (tt* , λ _ → refl)
  S-conn (suc n) = isConnectedSusp (suc n) (S-conn n)

  Tot-conn : isConnected 4 Tot
  Tot-conn = isConnectedRetractFromIso 4 (equivToIso (TotalCov≃Sn n3)) (S-conn 3)

  -- the fibre of the monodromy over b is the type of paths (x₀, true) ≡ (x₀, b) in the total space
  fib≃path : (b : Bool) → fiber φ b ≃ (Path Tot (x₀ , true) (x₀ , b))
  fib≃path b = ΣPathTransport≃PathΣ (x₀ , true) (x₀ , b)

  fib-conn : (b : Bool) → isConnected 2 (fiber φ b)
  fib-conn b = isConnectedSubtr 2 1
    (isConnectedRetractFromIso 3 (equivToIso (fib≃path b)) (isConnectedPath 3 Tot-conn _ _))

-- **π₁(RP³) has two elements**: the monodromy induces ∥ x₀ ≡ x₀ ∥₂ ≃ Bool
π₁≃Bool : ∥ x₀ ≡ x₀ ∥₂ ≃ Bool
π₁≃Bool = isoToEquiv (compIso setTruncTrunc2Iso
  (compIso (connectedTruncIso 2 φ fib-conn) (Tr.truncIdempotentIso 2 isSetBool)))

-- the monodromy is a homomorphism into BoolGroup (unit true; a · b = true iff a = b)
φ-hom : (ℓ m : x₀ ≡ x₀) → φ (ℓ ∙ m) ≡ GroupStr._·_ (snd BoolGroup) (φ ℓ) (φ m)
φ-hom ℓ m = substComposite Fib ℓ m true ∙ tr-⊕ (cong Fib m) (φ ℓ) ∙ lem (subst Fib m false) (φ ℓ)
  ∙ cong (GroupStr._·_ (snd BoolGroup) (φ ℓ)) (sym (tr-⊕ (cong Fib m) true))
  where
  lem : (c a : Bool) → c ⊕ a ≡ GroupStr._·_ (snd BoolGroup) a (c ⊕ true)
  lem false false = refl
  lem false true = refl
  lem true false = refl
  lem true true = refl

-- **π₁(RP³) ≅ ℤ/2 as groups**, at the base point
π₁RP3≅ℤ/2 : GroupIso (πGr 0 (RP n3 , x₀)) BoolGroup
fst π₁RP3≅ℤ/2 = equivToIso π₁≃Bool
snd π₁RP3≅ℤ/2 = makeIsGroupHom (ST.elim2 (λ _ _ → isProp→isSet (isSetBool _ _)) φ-hom)

-- an isomorphism onto ℤ/2 is unique
isPropGroupIsoBool : (G : Group ℓ-zero) → isProp (GroupIso G BoolGroup)
isPropGroupIsoBool G φ' ψ' = GroupIso≡ (Iso≡Set (GroupStr.is-set (snd G)) isSetBool _ _ funEq invEq')
  where
  open GroupStr (snd G) using (1g)
  f g : fst G → Bool
  f = Iso.fun (fst φ')
  g = Iso.fun (fst ψ')

  -- f x ≡ true exactly when x is the unit (the same for g)
  unit-of : (h : GroupIso G BoolGroup) (x : fst G) → Iso.fun (fst h) x ≡ true → x ≡ 1g
  unit-of h x p = sym (Iso.leftInv (fst h) x) ∙ cong (Iso.inv (fst h)) (p ∙ sym (IsGroupHom.pres1 (snd h)))
    ∙ Iso.leftInv (fst h) 1g

  funEq : (x : fst G) → f x ≡ g x
  funEq x with dichotomyBool (f x) | dichotomyBool (g x)
  ... | inl p | _ = p ∙ sym (IsGroupHom.pres1 (snd ψ')) ∙ cong g (sym (unit-of φ' x p))
  ... | inr p | inl q = ⊥.rec (true≢false (sym (IsGroupHom.pres1 (snd φ')) ∙ cong f (sym (unit-of ψ' x q)) ∙ p))
  ... | inr p | inr q = p ∙ sym q

  invEq' : (b : Bool) → Iso.inv (fst φ') b ≡ Iso.inv (fst ψ') b
  invEq' b = sym (Iso.leftInv (fst ψ') _) ∙ cong (Iso.inv (fst ψ')) (sym (funEq _) ∙ Iso.rightInv (fst φ') b)

-- **π₁(RP³, x) ≅ ℤ/2 at every point x** (RP³ is connected, and the isomorphism is unique)
π₁RP3≅ℤ/2-at : (x : RP n3) → GroupIso (πGr 0 (RP n3 , x)) BoolGroup
π₁RP3≅ℤ/2-at x = PT.rec (isPropGroupIsoBool _)
  (λ p → subst (λ y → GroupIso (πGr 0 (RP n3 , y)) BoolGroup) p π₁RP3≅ℤ/2) (RP3-conn x₀ x)
