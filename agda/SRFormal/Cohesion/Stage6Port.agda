{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Stage 6's class-level theorems, in Agda, over the Agda hexagon record (Step 4; card 168).

  Lean cards 54–59 prove P1 §3.3's statements on an abstract `Hexagon` of abelian groups. The
  cohesive layer produces an Agda instance of the same hypotheses (card 116: `U1-hexagon X`, for
  every test type X). Until now the two met only as a cross-system correspondence (gap C). Here
  the choice-free theorems are proved in Agda, over `Stage6Hexagon`, so that they apply to the
  Agda instance formally:
  • P1 Def "The Realization maps": `Section` (h with q ∘ h = id), `SynthesisMap` (S with
    A ∘ S = id and θ ∘ S = h ∘ ch), `inJ` (O ∈ im j);
  • P1 Thm "Analysis retracts Synthesis": `A-S` (A ∘ S_h = id), `J-ker` (J ⊆ ker θ ∩ ker A),
    `ker-J` (ker θ ∩ ker A ⊆ J);
  • P1 Thm "The residual": `residual`, `residual-ker-q` (q ε = 0), `residual-im-d` (ε ∈ im d),
    `residual-S` (ε vanishes on the image of S);
  • P1 Thm "Split idempotent": `SA-idem` (S_h A is idempotent);
  • P1 Rem no-curvature-detection, on classes: `A-blind` — any map factoring through A takes the
    same value on O and on S_h A O, while θ O and θ(S_h A O) differ by the residual.
  Synthesis maps are data here: without choice, the existence of a function S is not provable
  from the pointwise exactness (Lean uses choice).
-}
module SRFormal.Cohesion.Stage6Port where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)

open import SRFormal.Cohesion.HexagonRecord

module _ (H : Stage6Hexagon) where
  open Stage6Hexagon H

  private
    module F = AbGroupStr (snd F)
    module P = AbGroupStr (snd P)
    qhom = snd q

  -- **P1 Def "The Realization maps"**
  record Section : Type where
    field
      h  : fst P → fst F
      qh : (x : fst P) → fst q (h x) ≡ x

  module _ (σ : Section) where
    open Section σ

    record SynthesisMap : Type where
      field
        S  : fst Bc → fst Be
        AS : (p : fst Bc) → fst A (S p) ≡ p
        θS : (p : fst Bc) → fst θ (S p) ≡ h (fst ch p)

    inJ : fst Be → Type
    inJ O = isInIm j O

    -- **Thm "Analysis retracts Synthesis"**: J = ker θ ∩ ker A, and A ∘ S_h = id
    J-ker : (O : fst Be) → inJ O → isInKer θ O × isInKer A O
    J-ker = exact-left←

    ker-J : (O : fst Be) → isInKer θ O → isInKer A O → inJ O
    ker-J = exact-left→

    A-S : (Sy : SynthesisMap) (p : fst Bc) → fst A (SynthesisMap.S Sy p) ≡ p
    A-S Sy = SynthesisMap.AS Sy

    -- **Thm "The residual"**: ε_O = θ O − h(ch(A O)) lies in ker q = im d
    residual : fst Be → fst F
    residual O = fst θ O F.+ F.- h (fst ch (fst A O))

    residual-ker-q : (O : fst Be) → fst q (residual O) ≡ P.0g
    residual-ker-q O =
      IsGroupHom.pres· qhom (fst θ O) (F.- h (fst ch (fst A O)))
      ∙ cong₂ P._+_ (square O) (IsGroupHom.presinv qhom (h (fst ch (fst A O))) ∙ cong P.-_ (qh _))
      ∙ P.+InvR _

    residual-im-d : (O : fst Be) → isInIm d (residual O)
    residual-im-d O = ker-q→ (residual O) (residual-ker-q O)

    -- the residual vanishes on the image of a Synthesis map
    residual-S : (Sy : SynthesisMap) (p : fst Bc) → residual (SynthesisMap.S Sy p) ≡ F.0g
    residual-S Sy p =
      cong₂ (λ x y → x F.+ F.- h (fst ch y)) (SynthesisMap.θS Sy p) (SynthesisMap.AS Sy p)
      ∙ F.+InvR _

    -- **Thm "Split idempotent"**: S_h A is idempotent
    SA-idem : (Sy : SynthesisMap) (O : fst Be)
      → SynthesisMap.S Sy (fst A (SynthesisMap.S Sy (fst A O))) ≡ SynthesisMap.S Sy (fst A O)
    SA-idem Sy O = cong (SynthesisMap.S Sy) (SynthesisMap.AS Sy (fst A O))

    -- **Rem no-curvature-detection, on classes**: a map factoring through A cannot tell O from
    -- S_h A O, while θ O − θ(S_h A O) is the residual of O
    A-blind : (Sy : SynthesisMap) {T : Type} (F' : fst Bc → T) (O : fst Be)
      → F' (fst A O) ≡ F' (fst A (SynthesisMap.S Sy (fst A O)))
    A-blind Sy F' O = cong F' (sym (SynthesisMap.AS Sy (fst A O)))

    θ-gap : (Sy : SynthesisMap) (O : fst Be)
      → fst θ O F.+ F.- fst θ (SynthesisMap.S Sy (fst A O)) ≡ residual O
    θ-gap Sy O = cong (λ x → fst θ O F.+ F.- x) (SynthesisMap.θS Sy (fst A O))
