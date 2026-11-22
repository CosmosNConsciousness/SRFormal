{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Thm "Bidirectional Stability" (thm:bidirectional) at U(1).

  Step 2, the class equation (eq. sigma-equals-eta):

      [σ] = Σ(g*u) = (Σg)*Σu = (Σg)*ε*ι = [η]_O,

  where g : S¹ → K(ℤ,1) is the based gauge transformation carrying the charge, u ∈ H¹(K(ℤ,1)) and
  ι ∈ H²(K(ℤ,2)) are the fundamental classes, Σ is the suspension isomorphism, and
  ε : ΣK(ℤ,1) → K(ℤ,2) is adjoint to K(ℤ,1) ≃ ΩK(ℤ,2), so that ε*ι = Σu.

  Steps 2′ and 3: in π₂(K(ℤ,2)) ≅ ℤ, the 2-loop σ of the state has class n (its charge), the return
  2-path σ⁻¹ has class −n, and the composite η̄ · σ⁻¹ of the obstruction 2-loop with σ⁻¹ is refl.

  [η]_O := (ε ∘ Σg)*ι is taken as the definition of the obstruction evaluated on the state; that it
  is the Beck–Chevalley 2-cell of the tower is out of reach (no ∞-toposes).
-}
module SRFormal.Bidirectional where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (idfun ; _∘_)
open import Cubical.Data.Int using (ℤ ; -_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Truncation as T using (∣_∣ₕ)
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)

open import SRFormal.Suspension
open import SRFormal.LargeGauge using (θ ; charge-θ ; π₀Map-S¹≅H¹)
open import SRFormal.Defect using (isSetId²)
open import SRFormal.Witness using (module Witness)

-- the fundamental classes u ∈ H¹(K(ℤ,1)) and ι ∈ H²(K(ℤ,2))
u : coHom 1 (coHomK 1)
u = ∣ idfun _ ∣₂

ι : coHom 2 (coHomK 2)
ι = ∣ idfun _ ∣₂

-- ε : ΣK(ℤ,1) → K(ℤ,2), adjoint to K(ℤ,1) ≃ ΩK(ℤ,2)
ε : Susp (coHomK 1) → coHomK 2
ε = suspΩ (idfun _)

-- ε*ι = Σu
ε*ι≡Σu : _* {n = 2} ε ι ≡ Σ₁ (coHomK-ptd 1) u
ε*ι≡Σu = sym (Σ₁-explicit (coHomK-ptd 1) (idfun _))

module _ (g : S₊∙ 1 →∙ coHomK-ptd 1) where

  -- the charge of the state, g*u ∈ H¹(S¹)
  g*u : coHom 1 (S₊ 1)
  g*u = _* {n = 1} (fst g) u

  -- the class of the extracted 2-loop: the suspension of the charge (opaque abbreviation)
  opaque
    [σ] : coHom 2 (S₊ 2)
    [σ] = Σ₁ (S₊∙ 1) g*u

  -- Σg : S² = ΣS¹ → ΣK(ℤ,1)
  Σg : S₊ 2 → Susp (coHomK 1)
  Σg = suspFun (fst g)

  -- the tautological class evaluated on the state, [η]_O := (ε ∘ Σg)*ι
  [η]O : coHom 2 (S₊ 2)
  [η]O = _* {n = 2} (ε ∘ Σg) ι

  opaque
    unfolding [σ]

    -- Step 2: the class equation  [σ] = Σ(g*u) = (Σg)*Σu = (Σg)*ε*ι = [η]_O
    class-equation : [σ] ≡ [η]O
    class-equation =
        sym (Σ₁-natural {A = S₊∙ 1} {B = coHomK-ptd 1} (fst g) u)
      ∙ cong (_* {n = 2} Σg) (sym ε*ι≡Σu)

    -- under H²(S²) ≅ ℤ the class is the charge:  χ₂[η]_O = χ₂[σ] = χ₁(g*u)
    class-is-charge : Iso.fun (fst χ₂) [η]O ≡ Iso.fun (fst χ₁) g*u
    class-is-charge = cong (Iso.fun (fst χ₂)) (sym class-equation) ∙ Σ-charge g*u

-- the winding-n gauge transformation θ⁽ⁿ⁾ as a based map S¹ → K(ℤ,1)
θ∙ : ℤ → S₊∙ 1 →∙ coHomK-ptd 1
θ∙ n = (λ x → ∣ θ n x ∣ₕ) , refl

-- for θ⁽ⁿ⁾ the charge is n, so the class [η]_O is n
charge-θ∙ : (n : ℤ) → g*u (θ∙ n) ≡ Iso.fun π₀Map-S¹≅H¹ ∣ θ n ∣₂
charge-θ∙ n = refl

class-θ : (n : ℤ) → Iso.fun (fst χ₂) ([η]O (θ∙ n)) ≡ n
class-θ n = class-is-charge (θ∙ n) ∙ cong (Iso.fun (fst χ₁)) (charge-θ∙ n) ∙ charge-θ n

------------------------------------------------------------------------
-- Steps 2′ and 3 in π₂(K(ℤ,2)) ≅ ℤ

module Steps = Witness ℤGroup (coHomK-ptd 2) 1 (invGroupIso π₂K₂) isSetId²

module _ (g : S₊∙ 1 →∙ coHomK-ptd 1) where

  -- the obstruction 2-loop η̄ and the extracted 2-loop σ, 2-paths refl ≡ refl at the base point
  -- of K(ℤ,2) (opaque abbreviations)
  opaque
    η̄ σ : Path (Path (coHomK 2) (0ₖ 2) (0ₖ 2)) refl refl
    η̄ = Steps.loopOf (Iso.fun (fst χ₂) ([η]O g))
    σ = Steps.loopOf (Iso.fun (fst χ₂) ([σ] g))

  opaque
    unfolding η̄ σ

    -- σ has class n, the charge of the state
    σ-class : Steps.Ψf ∣ σ ∣₂ ≡ Iso.fun (fst χ₂) ([σ] g)
    σ-class = Steps.loopOf-has-class (Iso.fun (fst χ₂) ([σ] g))

    -- Step 2′: the return 2-path σ⁻¹ has class −n
    σ⁻¹-class : Steps.Ψf ∣ sym σ ∣₂ ≡ - (Iso.fun (fst χ₂) ([σ] g))
    σ⁻¹-class = Steps.sym-loop-class (Iso.fun (fst χ₂) ([σ] g))

    -- Step 3: the vertical composite η̄ · σ⁻¹ is the identity 2-path refl_refl
    bidirectional : η̄ ∙ sym σ ≡ refl
    bidirectional = Steps.loop-sym-cancel (cong (Iso.fun (fst χ₂)) (sym (class-equation g)))
