{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Thm "Charge-as-Witness" (thm:charge-witness) at U(1), its homotopy-theoretic content:

    • Φ : ℤ ≅ π₂(K(ℤ,2)) is a group isomorphism (2-path concatenation ↦ +);
    • Φ(n) is the class of a 2-loop, a term of Id_{Id_{K(ℤ,2)}(*,*)}(refl, refl), and equivalently
      the class of a pointed map S² → K(ℤ,2) (S² = ΣS¹);
    • Φ(−n) = −Φ(n), Φ(n) + Φ(−n) = 0, and the 2-loop of −n is the inverse 2-path, so the vertical
      composite of the two is refl.

  The compactification step Map_c(D, K(ℤ,2)) ≃ Map_*(D^cpt, K(ℤ,2)) with D^cpt ≅ S² for the open
  causal diamond D ≅ ℝ² is out of reach (no ℝ² with its topology); the theorem starts here from
  pointed maps S² → K(ℤ,2).
-}
module SRFormal.ChargeWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (ℤ ; -_ ; _+_ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.Homotopy.Group.Base
open import Cubical.ZCohomology.Base

open import SRFormal.Delooping using (πK)
open import SRFormal.Defect using (K₂ ; Id² ; isSetId²)
open import SRFormal.Witness using (module Witness)

-- the semantic function Φ : ℤ → π₂(K(ℤ,2)), a group isomorphism
Φ : GroupIso ℤGroup (πGr 1 K₂)
Φ = πK 1

-- Φ(n) as a pointed map S² → K(ℤ,2), up to homotopy
Φ-maps : GroupIso ℤGroup (π'Gr 1 K₂)
Φ-maps = compGroupIso (πK 1) (invGroupIso (π'Gr≅πGr 1 K₂))

Φ-maps-type : π' 2 K₂ ≡ ∥ (S₊∙ 2 →∙ K₂) ∥₂
Φ-maps-type = refl

-- group isomorphism: Φ(n + m) = Φ(n) · Φ(m)
Φ-hom : (n m : ℤ) → Iso.fun (fst (πK 1)) (n + m)
                   ≡ ·π 1 (Iso.fun (fst (πK 1)) n) (Iso.fun (fst (πK 1)) m)
Φ-hom = IsGroupHom.pres· (snd (πK 1))

-- Re-exported from SRFormal.Witness with Φ = πK 1:
--   Φf          : ℤ → π₂(K(ℤ,2))                      (= Iso.fun (fst Φ))
--   Φ-loop n    : Id², a 2-loop (a term of Id_{Id_{K(ℤ,2)}(*,*)}(refl, refl))
--   Φ-loop-class n : ∣ Φ-loop n ∣₂ ≡ Φf n
--   Φ-neg n     : Φf (−n) ≡ −Φf n
--   Φ-cancel n  : Φf n · Φf (−n) ≡ 1
--   Φ-loop-neg n : Φ-loop (−n) ≡ sym (Φ-loop n)
--   Φ-loop-composite n : Φ-loop n ∙ Φ-loop (−n) ≡ refl
open Witness ℤGroup K₂ 1 (πK 1) isSetId² public
  using (Φf)
  renaming ( loopOf to Φ-loop ; loopOf-class to Φ-loop-class
           ; Φ-inv to Φ-neg ; Φ-cancel to Φ-cancel
           ; loopOf-inv to Φ-loop-neg ; loopOf-cancel to Φ-loop-composite )
