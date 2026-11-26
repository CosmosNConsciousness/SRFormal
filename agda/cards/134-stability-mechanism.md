# Card 134 — P1 Prop "Stability is a property of the seeding mechanism", at U(1)

**Status:** proved, at U(1). Checked with `--cubical --safe --guardedness --cohesion`. No
postulates. Class (a) content.

**Paper reference:** P1 Prop stability-mechanism: "(i) If the obstruction seeding 𝓔_ω is of
Mechanism 1 type, its class is independent of the pass index and of any accumulated spectral data.
Once discharged by the resolution algorithm of §…, it remains discharged at every subsequent pass.
(ii) If the obstruction seeding 𝓔_ω is of Mechanism 2 type, its class depends on the spectra
accumulated by prior passes, and may be regenerated at each pass." Stage 19, item 1 (cards 123–124).

**Agda file:** `agda/SRFormal/Cohesion/Stability.agda` (exports `isSetFib`, `fibℤ`, `fibℤ-σ` added
to `ExtractE.agda`)

## Agda statements

```agda
-- generic: the cell along q × id_D is the cell along q, pointwise in D
curry-fib : Iso (fiber (λ f x → f (q (fst x) , snd x)) const) (D → fiber (λ g a → g (q a)) const)
-- (i) Mechanism 1: card 124's intrinsic cell in the context of arbitrary pass data D
cell-pass D : (BU × D → K) → (BR × D → K)        E-pass D = ∥ fiber (cell-pass D) const ∥₂
E-pass≃ : E-pass D ≃ (D → ℤ)
shape-class-constant : equivFun E-pass≃ ∣ shape-pass ∣₂ ≡ (λ _ → pos 1)   -- 1 at every pass
-- (ii) Mechanism 2: the relational cell along s : Unit → Unit × S¹ (S¹ ≃ ʃU(1), card 106),
-- family Y over S¹ on which the generator of π₁ acts by a swap of Bool ⊎ Unit
datum-trivial-at : isContr (promotion-datum base X σ-good)       -- σ-good extends uniquely
datum-empty-at : ¬ promotion-datum base X σ-bad                  -- σ-bad does not extend
```

## Non-vacuity

- **(i) is not a definition.** E_D ≃ (D → ℤ) uses card 124's identification of the fibre with
  ℤ, which goes through the classification of pointed self-maps of K(ℤ,2). The class of the shape
  unit is 1 at every d : D because card 124 computes it, not because it is posited. For a cell
  whose class read the pass data, the function would not be constant.
- **(ii) gives a witness:** the same family and the same cell, with two accumulated sections whose
  promotion data differ (contractible against empty). The emptiness uses the monodromy around
  S¹: transport along the loop swaps, and inl true is not fixed.

## Differences from the paper

1. **(i) at U(1):** the intrinsic cell of card 124. "Pass data" is an arbitrary type D, which
   includes the pass index and any accumulated spectra.
2. **"Once discharged, it remains discharged":** the resolution algorithm is not formalized. The
   discharge at U(1) is card 127's return path, which depends only on the class. That
   class is constant, by (i).
3. **(ii) is a witness, not a classification:** the classifier pair (a point, S¹ ≃ ʃU(1)) and the
   family are chosen to exhibit the dependence. P1's statement is existential ("may be
   regenerated").
4. **Axioms used:** those of card 108 for (i); none for (ii).

**Sign-off:** ☒ approved — 2026-11-26
