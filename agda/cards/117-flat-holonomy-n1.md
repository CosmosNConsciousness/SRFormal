# Card 117 — J(X) = H¹(X; ℝ)/H¹(X; ℤ) at n = 1: the first step, and what is missing

**Status:** partly proved. The first step, ΩBU(1)_conn ≃ ♭U(1), is checked with
`--cubical --safe --guardedness --cohesion`, with no postulates. It depends on the cited
hypothesis FormResolution (card 109), using only its exactness at U(1). **The identification of
J(X) is not proved**; the steps it still needs are listed below.

**Paper reference:** P1 Rem "The choice of section, and the flat holonomy" (§3.3):
"For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the indexing of §…, J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)." P1 §3.3.1 defines
"J(X) := im(π₀𝓔_ω(X, LeftCorner) → π₀Being_ω(X))" (card 114). [My] p. 33: "ΩB^k_∇U(1) =
♭B^{k−1}U(1)". Stage 15 brief, item 3.

**Agda file:** `agda/SRFormal/Cohesion/FlatHolonomyU1.agda`

## Agda statements

```agda
ΩBU1conn≃ker : fiber d (d u₀) ≃ Ω (BU1conn , (embase , refl))    -- Ω commutes with fib(Bd)
ker≃♭U : fiber d (d u₀) ≃ ♭ U                       -- (3.1.1) exact at U(1): ker d₀ = im (−)♭
ΩBU1conn≃♭U : Ω BU1conn ≃ ♭ U        -- [My]'s ΩB¹_∇U(1) = ♭U(1): automorphisms of the trivial
                                     -- connection are the flat gauge transformations
```

## The route at n = 1, and what is missing

Take G = BU(1)_conn, with card 116's hexagon. J(X) = im(j : [X, ♭G∞] → [X, G]) is a subgroup of
Being(X) (cards 114, 116). The identification needs five steps.

| Step | Statement | Status | Uses |
|---|---|---|---|
| 1 | ΩG ≃ ♭U(1) | **proved** (this card) | LongExact at U(1) (cited) |
| 2 | G∞ ≃ BR_conn := fib(BR → BΛ¹). The universal ∞-cover of BU(1)_conn is the groupoid of ℝ-connections | missing | BR_conn → BU(1)_conn has fibres merely ℤ, so it is an ∞-cover (`infCover`); ʃBR_conn = ∗ (card 108's ʃBR = ∗, card 111's Λ¹-argument) |
| 3 | ♭G∞ ≃ B♭R, so [X, ♭G∞] = H¹(X; ♭ℝ) | missing | ♭ commutes with B for crisp groups (from `flat-path`, `♭-Conn`); ♭Λ¹ = ∗ (`Infinitesimal`, cited) |
| 4 | ker j = im(H¹(X; ℤ) → H¹(X; ♭ℝ)) | missing | the Mayer–Vietoris sequence of the right square at G, with connecting map Ωʃg ≃ ♭G∞ (`Ωʃg≃♭G∞`, card 110) equal to j. Its Ωg-term contributes nothing, because Ωg = fib(♭G → G) is contractible: ♭G = ♭(Λ¹//U(1)) ≃ B♭U(1) (♭Λ¹ = ∗), and ♭G → G is an equivalence onto the component of the trivial connection, whose loop space is ♭U(1) (step 1). The ΩʃG-term is [X, ΩK(ℤ,2)] = H¹(X; ℤ) (card 111) |
| 5 | H¹(X; ♭ℝ) is P1's H¹(X; ℝ) | external | B♭R is discrete (R♭), so [X, B♭R] = [ʃX, B♭R], the real cohomology of the homotopy type of X. Matching ʃX with the singular complex of a manifold is a statement about the model |

Steps 1–4 give, for every type X, J(X) ≅ H¹(X; ♭ℝ)/im H¹(X; ℤ). That is P1's sentence at n = 1,
with ℝ read as the discrete reals. Estimate for steps 2–4: 2–4 days of Agda. The tools exist
(cards 108, 110, 111, 115), but steps 3 and 4 add new ♭- and Mayer–Vietoris lemmas.

## Differences from the paper

1. **Not proved; partial.** Only step 1 is formal. P1's sentence stays flagged, as in card 114.
2. **De Rham is not what is missing.** This corrects card 114, item 3, which said that the
   identification "also needs de Rham's theorem".
   - At n = 1, steps 1–4 do not use the cited `DeRham`. They give real cohomology with discrete
     coefficients, which is P1's H¹(X; ℝ).
   - `DeRham` (P1 §3.1.2, §3.2.1; [My] Conj 3.3.8) is needed only to represent those classes by
     closed forms. An example is P1's harmonic projection H¹(C_N; ℝ) ≅ ℋ¹ at X = C_N, which is
     Lean card 102 on the cohomology side.
   - What is missing is steps 2–4.
3. **n ≥ 2.** P1's sentence for 𝐁ⁿU(1)_conn needs the Deligne objects B^n_∇U(1), with Λ² and the
   exactness at Λ¹, … (card 116, item 2). Its steps are the same with B^{n−1}♭ℝ. Not attempted.
4. **Axioms used** (step 1): crisp Id-, truncation- and S¹-induction; the line R with
   characteristic 0; R♭; the form classifiers with FormResolution, of which only the exactness
   at U(1) is used.

**Sign-off:** ☒ approved — 2026-11-25

## Stage 16 update

Steps 2–4 are now proved (card 118): G∞ ≃ BR_conn, ♭G∞ ≃ K(♭ℝ, 1), and ker j = im H¹(X; ℤ).
With them, J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) for every type X. Item 1 ("not proved; partial") is
superseded by card 118.

**Sign-off (Stage 16 update):** ☐ approved ☐ changes requested
