{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P1 Lem "Suspension identification of the two integer groups" (lem:two-Z):

      π₀(Gau(P)) ≅ H̃¹(S¹; ℤ)  ≅[Σ]  H̃²(S²; ℤ) ≅ π₂(Π Ê_ω).

  Here:
    • the suspension isomorphism H̃¹(S¹) ≅ H̃²(S²) and its naturality, from the cubical library's
      Eilenberg–Steenrod structure on reduced ℤ-cohomology (`isCohomTheoryZ`);
    • the same isomorphism in unreduced cohomology, which agrees with the reduced one in
      positive degree and computes: Σ[f] = [suspΩ f] (library `suspFunCharac`,
      `suspensionAx-Sn`), with its naturality (Σf)*∘Σ = Σ∘f*;
    • the suspension map sends the charge n ∈ H¹(S¹) ≅ ℤ to n ∈ H²(S²) ≅ ℤ;
    • π₂(K(ℤ,2)) ≅ ℤ (SRFormal.Delooping), hence H²(S²) ≅ π₂(K(ℤ,2)).

  S² is Susp S¹ by definition (`S₊ 2 = Susp (S₊ 1)`). The left-hand identification π₀(Gau(P)) ≅
  H̃¹(S¹) needs the smooth gauge group; its homotopy form at X = S¹ is SRFormal.LargeGauge.
-}
module SRFormal.Suspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.Homotopy.EilenbergSteenrod
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (H¹-S¹≅ℤ ; Hⁿ-Sⁿ≅ℤ ; suspensionAx-Sn)
open import Cubical.ZCohomology.EilenbergSteenrodZ using (isCohomTheoryZ ; suspFunCharac)

open import SRFormal.Delooping using (π₂K₂≅ℤ)

open coHomTheory

------------------------------------------------------------------------
-- The suspension isomorphism in reduced cohomology, with its naturality

-- H̃²(S²; ℤ) ≅ H̃¹(S¹; ℤ)  (its inverse is the suspension map Σ)
susp-H̃ : AbGroupEquiv (coHomRedGroup 2 (S₊∙ 2)) (coHomRedGroup 1 (S₊∙ 1))
susp-H̃ = fst (Suspension isCohomTheoryZ) (pos 1) {A = S₊∙ 1}

-- naturality: for f : A →∙ B,  (Σf)* ∘ Σ = Σ ∘ f*  on H̃¹(B)
susp-H̃-natural : {A B : Pointed ℓ-zero} (f : A →∙ B)
  → fst (Hmap isCohomTheoryZ (pos 2) (suspFun (fst f) , refl))
      ∘ invEq (fst (fst (Suspension isCohomTheoryZ) (pos 1) {A = B}))
  ≡ invEq (fst (fst (Suspension isCohomTheoryZ) (pos 1) {A = A}))
      ∘ fst (Hmap isCohomTheoryZ (pos 1) f)
susp-H̃-natural f = snd (Suspension isCohomTheoryZ) f (pos 1)

------------------------------------------------------------------------
-- The same isomorphism in unreduced cohomology (positive degree), where it computes

-- pullback of a class along a map
_* : {A B : Type} {n : ℕ} → (A → B) → coHom n B → coHom n A
_* f = ST.map (λ h → h ∘ f)

-- the suspension isomorphism H²(ΣA) ≅ H¹(A) for any pointed A (cubical library), and its
-- inverse, the suspension map Σ : H¹(A) → H²(ΣA)
susp-iso : (A : Pointed ℓ-zero) → Iso (coHom 2 (Susp (typ A))) (coHom 1 (typ A))
susp-iso A = suspFunCharac {A = A} 0

Σ₁ : (A : Pointed ℓ-zero) → coHom 1 (typ A) → coHom 2 (Susp (typ A))
Σ₁ A = Iso.inv (susp-iso A)

-- explicitly, Σ sends the class of f : A → K₁ to the class of the map
-- north, south ↦ 0, merid a ↦ the loop of f(a)  (the adjoint of K₁ ≃ ΩK₂)
suspΩ : {A : Type} → (A → coHomK 1) → Susp A → coHomK 2
suspΩ f north = 0ₖ 2
suspΩ f south = 0ₖ 2
suspΩ f (merid a i) = Kn→ΩKn+1 1 (f a) i

Σ₁-explicit : (A : Pointed ℓ-zero) (f : typ A → coHomK 1) → Σ₁ A ∣ f ∣₂ ≡ ∣ suspΩ f ∣₂
Σ₁-explicit A f = cong ∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid a i) → refl })

-- naturality of Σ:  (Σf)* ∘ Σ = Σ ∘ f*
Σ₁-natural : {A B : Pointed ℓ-zero} (f : typ A → typ B) (c : coHom 1 (typ B))
  → _* {n = 2} (suspFun f) (Σ₁ B c) ≡ Σ₁ A (_* {n = 1} f c)
Σ₁-natural f = ST.elim (λ _ → ST.isSetPathImplicit)
  λ g → cong ∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid a i) → refl })

------------------------------------------------------------------------
-- Σ sends the charge n to n

-- the charge on S¹ and the class on S² = ΣS¹
χ₁ : GroupIso (coHomGr 1 (S₊ 1)) ℤGroup
χ₁ = H¹-S¹≅ℤ

-- χ₂ is opaque; χ₂-def is the one place it is unfolded
opaque
  χ₂ : GroupIso (coHomGr 2 (S₊ 2)) ℤGroup
  χ₂ = Hⁿ-Sⁿ≅ℤ 1

-- the library's H²(S²) ≅ H¹(S¹) for spheres is inverse to Σ
Σ≡suspAx⁻ : (c : coHom 1 (S₊ 1)) → Σ₁ (S₊∙ 1) c ≡ Iso.inv (fst (suspensionAx-Sn 0 0)) c
Σ≡suspAx⁻ = ST.elim (λ _ → ST.isSetPathImplicit)
  λ f → cong ∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid a i) → refl })


-- the library's H²(S²) ≅ ℤ is H¹(S¹) ≅ ℤ after its suspension isomorphism for spheres
opaque
  unfolding χ₂
  χ₂-def : (x : coHom 2 (S₊ 2)) → Iso.fun (fst χ₂) x ≡ Iso.fun (fst χ₁) (Iso.fun (fst (suspensionAx-Sn 0 0)) x)
  χ₂-def x = refl

-- the suspension isomorphism sends charge n to n:  χ₂ ∘ Σ = χ₁
Σ-charge : (c : coHom 1 (S₊ 1)) → Iso.fun (fst χ₂) (Σ₁ (S₊∙ 1) c) ≡ Iso.fun (fst χ₁) c
Σ-charge c = χ₂-def (Σ₁ (S₊∙ 1) c)
  ∙ cong (Iso.fun (fst χ₁))
      (cong (Iso.fun (fst (suspensionAx-Sn 0 0))) (Σ≡suspAx⁻ c)
      ∙ Iso.rightInv (fst (suspensionAx-Sn 0 0)) c)

-- H¹(S¹) ≅ H²(S²) as groups: the library's suspension isomorphism for spheres, whose forward map
-- is Σ (Σ-GroupIso-is-Σ)
Σ-GroupIso : GroupIso (coHomGr 1 (S₊ 1)) (coHomGr 2 (S₊ 2))
Σ-GroupIso = invGroupIso (suspensionAx-Sn 0 0)

Σ-GroupIso-is-Σ : (c : coHom 1 (S₊ 1)) → Iso.fun (fst Σ-GroupIso) c ≡ Σ₁ (S₊∙ 1) c
Σ-GroupIso-is-Σ c = sym (Σ≡suspAx⁻ c)

------------------------------------------------------------------------
-- π₂(K(ℤ,2)) ≅ ℤ and the right-hand identification H²(S²) ≅ π₂(K(ℤ,2))

π₂K₂ : GroupIso (πGr 1 (coHomK-ptd 2)) ℤGroup
π₂K₂ = π₂K₂≅ℤ

H²S²≅π₂K₂ : GroupIso (coHomGr 2 (S₊ 2)) (πGr 1 (coHomK-ptd 2))
H²S²≅π₂K₂ = compGroupIso χ₂ (invGroupIso π₂K₂)

-- the two integer groups of P1 Lem two-Z, identified through Σ
two-Z : GroupIso (coHomGr 1 (S₊ 1)) (πGr 1 (coHomK-ptd 2))
two-Z = compGroupIso Σ-GroupIso H²S²≅π₂K₂

two-Z-def : (c : coHom 1 (S₊ 1))
  → Iso.fun (fst two-Z) c ≡ Iso.inv (fst π₂K₂) (Iso.fun (fst χ₂) (Iso.fun (fst Σ-GroupIso) c))
two-Z-def c = refl

-- under these identifications, two-Z is the identity on ℤ
two-Z-charge : (c : coHom 1 (S₊ 1))
  → Iso.fun (fst π₂K₂) (Iso.fun (fst two-Z) c) ≡ Iso.fun (fst χ₁) c
two-Z-charge c =
    cong (Iso.fun (fst π₂K₂)) (two-Z-def c)
  ∙ Iso.rightInv (fst π₂K₂) (Iso.fun (fst χ₂) (Iso.fun (fst Σ-GroupIso) c))
  ∙ cong (Iso.fun (fst χ₂)) (Σ-GroupIso-is-Σ c)
  ∙ Σ-charge c
