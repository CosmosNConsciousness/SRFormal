{-# OPTIONS --cubical --safe --guardedness #-}
{-
  P3 Thm "Charge-as-Witness, single-stage general case" (thm:charge-witness-general), its
  Eilenberg–MacLane part, for any abelian group E and every k:

    • Ω^{k+1} K(E, k+1) ≃ E and π_{k+1}(K(E, k+1)) ≅ E as groups;
    • Φ : E ≅ π_{k+1}(K(E, k+1)) is a group isomorphism;
    • each Φ(e) is the class of a (k+1)-loop, a term of the (k+1)-th order identity type;
    • the bidirectionality composite is trivial: Φ(e) · Φ(−e) = 0, and the (k+1)-loop of −e is the
      inverse path, whose composite with the loop of e is refl.

  Not formalized: G as a connected Lie group, (k−1)-connected with π_k(G) ≅ E; the charge
  [X, G] ≅ π_k(G) for Π X ≃ S^k; the Postnikov-stage map G → K(E, k); the open (k+1)-region
  compactifying to S^{k+1}.
-}
module SRFormal.ChargeWitnessGeneral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base

open import SRFormal.Delooping using (πEM ; ΩEM)
open import SRFormal.Witness using (module Witness)

module _ {ℓ : Level} (E : AbGroup ℓ) (k : ℕ) where

  private
    module E = AbGroupStr (snd E)
    K : Pointed ℓ
    K = EM∙ E (suc k)

  -- Ω^{k+1} K(E, k+1) ≃ E
  ΩK≃E : typ ((Ω^ (suc k)) K) ≃ fst E
  ΩK≃E = ΩEM E k

  isSetΩK : isSet (typ ((Ω^ (suc k)) K))
  isSetΩK = isOfHLevelRespectEquiv 2 (invEquiv ΩK≃E) E.is-set

  -- the semantic function Φ : E ≅ π_{k+1}(K(E, k+1))
  Φ : GroupIso (AbGroup→Group E) (πGr k K)
  Φ = πEM E k

  -- Re-exported from SRFormal.Witness with Φ = πEM E k:
  --   Φf, Φ-loop e : a (k+1)-loop of class Φ(e); Φ-loop-class; Φ-neg : Φf (−e) ≡ −Φf e;
  --   Φ-cancel : Φf e · Φf (−e) ≡ 1; Φ-loop-neg : Φ-loop (−e) ≡ sym (Φ-loop e);
  --   Φ-loop-composite : Φ-loop e ∙ Φ-loop (−e) ≡ refl; cancelling-class.
  open Witness (AbGroup→Group E) K k (πEM E k) isSetΩK public
    using (Φf)
    renaming ( loopOf to Φ-loop ; loopOf-class to Φ-loop-class
             ; Φ-inv to Φ-neg ; Φ-cancel to Φ-cancel
             ; loopOf-inv to Φ-loop-neg ; loopOf-cancel to Φ-loop-composite
             ; cancels-iff to cancelling-class )
