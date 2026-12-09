{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Card 197's hexagon at U(1): the shared hexagon of card 116 as an instance of card 197's record
  (round of 9 December; card 204).

  `U1-Hexagon X = toHexagon (U1-hexagon X)` (HexagonBridge), for G = BU(1)_conn and every test
  type X. Card 197's theorems then hold at U(1): `U1-gaugeFixed-exists` (every class of Bc has a
  gauge-fixed preimage, given a section h of q) is card 197's `gaugeFixed-exists` at this instance.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Algebra.CommRing

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.HexagonSynthesis using (Hexagon ; module Hexagon)
import SRFormal.HexagonSynthesis as HS
open import SRFormal.HexagonBridge using (toHexagon ; to-data)

module SRFormal.Cohesion.HexagonU1Bridge
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open import SRFormal.Cohesion.ClassesU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (U1-hexagon)

module _ (X : Type) where

  -- **card 116's U(1) hexagon as card 197's record**
  U1-Hexagon : Hexagon
  U1-Hexagon = toHexagon (U1-hexagon X)

  -- card 197's existence of gauge-fixed preimages, at U(1)
  U1-gaugeFixed-exists : (σ : HS.Section U1-Hexagon) (p : fst (Hexagon.Bc U1-Hexagon))
    → ∥ Σ[ O ∈ fst (Hexagon.Be U1-Hexagon) ] HS.GaugeFixedOver U1-Hexagon σ p O ∥₁
  U1-gaugeFixed-exists σ p = HS.gaugeFixed-exists U1-Hexagon σ p
