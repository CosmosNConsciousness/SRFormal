{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Card 197's hexagon record is the shared hexagon of cards 116 and 168 (round of 9 December;
  card 204).

  Card 197 (HexagonSynthesis) states P1's Synthesis theorems over its own record `Hexagon`; cards
  116 (ClassesU1, the U(1) instance) and 168 (Stage6Port) use the Agda mirror `Stage6Hexagon` of
  Stage 6's Lean `Hexagon`. The two records have the same data (six abelian groups, six
  homomorphisms) and equivalent exactness fields: `Stage6Hexagon` states exactness at Be and
  ker q = im d as pairs of maps between kernels and images, `Hexagon` as the composites being
  zero plus one direction.
  • `toHexagon : Stage6Hexagon → Hexagon` and `fromHexagon : Hexagon → Stage6Hexagon`;
  • `to-data`, `from-data`: both keep the groups and the maps (refl on every component).
  So card 197's theorems (`gaugeFixed-exists`, `explicitSynthesis-exists`, …) apply to every
  `Stage6Hexagon`, in particular to card 116's `U1-hexagon X` (`U1-Hexagon`, ClassesU1).
-}
module SRFormal.HexagonBridge where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Sigma
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)

open import SRFormal.Cohesion.HexagonRecord using (Stage6Hexagon)
open import SRFormal.HexagonSynthesis using (Hexagon)

-- **from the shared hexagon of cards 116/168 to card 197's record**
toHexagon : Stage6Hexagon → Hexagon
toHexagon H = record
  { Be = Be ; Bc = Bc ; F = F ; P = P ; L = L ; D = D
  ; θ = θ ; A = A ; q = q ; ch = ch ; j = j ; d = d
  ; θj = λ l → fst (exact-left← (fst j l) ∣ l , refl ∣₁)
  ; Aj = λ l → snd (exact-left← (fst j l) ∣ l , refl ∣₁)
  ; exact-left = exact-left→
  ; square = square
  ; exact-right = exact-right
  ; qd = λ δ → ker-q← (fst d δ) ∣ δ , refl ∣₁
  ; ker-q = ker-q→
  }
  where open Stage6Hexagon H

-- **and back**
fromHexagon : Hexagon → Stage6Hexagon
fromHexagon H = record
  { Be = Be ; Bc = Bc ; F = F ; P = P ; L = L ; D = D
  ; θ = θ ; A = A ; q = q ; ch = ch ; j = j ; d = d
  ; exact-left→ = exact-left
  ; exact-left← = λ O → PT.rec (isProp× (isPropKer Be F θ O) (isPropKer Be Bc A O))
      λ { (l , p) → subst (λ O → isInKer θ O × isInKer A O) p (θj l , Aj l) }
  ; square = square
  ; exact-right = exact-right
  ; ker-q→ = ker-q
  ; ker-q← = λ f → PT.rec (isPropKer F P q f) λ { (δ , p) → subst (isInKer q) p (qd δ) }
  }
  where
  open Hexagon H
  isPropKer : (X Y : AbGroup ℓ-zero) (h : AbGroupHom X Y) (x : fst X) → isProp (isInKer h x)
  isPropKer X Y h x = AbGroupStr.is-set (snd Y) _ _

-- both keep the groups and the maps
to-data : (H : Stage6Hexagon)
  → (Hexagon.Be (toHexagon H) ≡ Stage6Hexagon.Be H) × (Hexagon.θ (toHexagon H) ≡ Stage6Hexagon.θ H)
  × (Hexagon.A (toHexagon H) ≡ Stage6Hexagon.A H) × (Hexagon.q (toHexagon H) ≡ Stage6Hexagon.q H)
  × (Hexagon.ch (toHexagon H) ≡ Stage6Hexagon.ch H)
to-data H = refl , refl , refl , refl , refl

from-data : (H : Hexagon)
  → (Stage6Hexagon.Be (fromHexagon H) ≡ Hexagon.Be H) × (Stage6Hexagon.θ (fromHexagon H) ≡ Hexagon.θ H)
  × (Stage6Hexagon.A (fromHexagon H) ≡ Hexagon.A H) × (Stage6Hexagon.q (fromHexagon H) ≡ Hexagon.q H)
  × (Stage6Hexagon.ch (fromHexagon H) ≡ Hexagon.ch H)
from-data H = refl , refl , refl , refl , refl
