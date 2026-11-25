# Card 109 — The form classifiers (Myers' Assumption 1), and ʃΛᵏ = ∗

**Status:** a cited hypothesis, plus one proved consequence. The hypothesis is a *type* in
`Cohesion/Cited.agda`, taken as a crisp module parameter; nothing is postulated. Checked with
`--cubical --safe --guardedness --cohesion` (Agda 2.8.0, agda/cubical v0.9).

**Paper reference:** P1 §2.3, the hexagon's corners Π♭_dR Ê_ω and the curvature forms, and P1
eq. (u1-shape)'s 𝐁U(1)_conn. [My] = Myers, arXiv:2106.15390v2, §3.1, Assumption 1 (form
classifiers) and Lemma 3.1.5. Stage 14 brief, c1.

**Agda files:** `agda/SRFormal/Cohesion/Cited.agda` (module `FormClassifiers`),
`agda/SRFormal/Cohesion/Forms.agda`

## Statement ([My] Assumption 1, verbatim)

> • (Form classifiers): We now come to the assumption which has a special differential geometric
> character. We will assume the existence of a contractible and infinitesimal resolution of U(1)
>
>     0 → ♭U(1) → U(1) −d→ Λ¹ −d→ Λ² −d→ ···            (3.1.1)
>
> given by the differential k-form classifiers Λᵏ. That is:
> – The Λᵏ are crisp R-vector spaces.
> – The maps d :: Λᵏ → Λᵏ⁺¹ are crisply ♭R-linear (not R-linear!), and the sequence Eq. (3.1.1)
>   is crisply long exact.
> – The Λᵏ are infinitesimal: ♭Λᵏ = ∗. Therefore the closed k-form classifiers
>   Λᵏ_cl :≡ ker(d : Λᵏ → Λᵏ⁺¹) are also infinitesimal.

**Why a hypothesis.** [My] Rem 3.1.2: "For reasons of space, we will not justify this assumption
in this paper. In forthcoming work, we will show how one can construct the form classifiers and
their long exact sequence … from the axioms of synthetic diffential geometry with tiny
infinitesimals and a principle of constancy." Our axioms have neither (docs/CohesivePlan.md §7).

**Model.** The ∞-Cahiers topos SynthDiff∞Grpd ([My] p. 28; Schreiber, dcct, Def 4.5.7 and
Rem 4.5.6). Λᵏ is the sheaf of k-forms, a C∞-module; d is the de Rham differential, linear over
♭R (locally constant functions); (3.1.1) is exact by the Poincaré lemma and, at U(1), by d log;
♭Λᵏ = Λᵏ(pt) = 0 for k ≥ 1.

## Agda statements

```agda
module FormClassifiers (@♭ Rring : CommRing ℓ-zero) (@♭ char0 : …) where
  Vect = LeftModule (CommRing→Ring Rring) ℓ-zero
  record FormData : Type₁ where
    Λ  : ℕ → Vect                                            -- Λ n = Λⁿ⁺¹
    d₀ : GroupHom U1 (LeftModule→Group (Λ 0))                -- U(1) → Λ¹
    d  : (n : ℕ) → GroupHom (LeftModule→Group (Λ n)) (LeftModule→Group (Λ (suc n)))
  -- for a crisp D : FormData
  ♭R-linear D = (@♭ n : ℕ) (c : ♭ R) (ω : L D n) → dfun D n (ε c ⋆ ω) ≡ ε c ⋆ dfun D n ω
  LongExact D = (ε : ♭U(1) → U(1) injective) × (d₀ ∘ ε = 0) × (ker d₀ ⊆ im ε)
              × (d ∘ d₀ = 0) × (ker d ⊆ im d₀) × (d ∘ d = 0) × (ker d ⊆ im d)
  Infinitesimal D = (@♭ n : ℕ) → isContr (♭ (L D n))
  FormResolution D = ♭R-linear D × LongExact D × Infinitesimal D

-- Forms.agda, [My] Lemma 3.1.5, proved:
Λ-contractible : (n : ℕ) → isContr (ʃ (L D n))
```

## Library results used

`Cubical.Algebra.Module` (`LeftModule`, `⋆AnnihilL`, `⋆IdL`), `Cubical.HITs.Nullification`.

## Differences from the paper

1. **U(1) is R/ℤ** (card 107). [My] takes the unit complex numbers {z : C | z z̄ = 1}. In the
   model the two agree by exp(2πi −). Synthetically they agree given the principle of constancy
   ([My] Rem 3.1.2), which is not assumed.
2. **Indexing.** `Λ n` is Λⁿ⁺¹, so the resolution reads U(1) → Λ 0 → Λ 1 → ⋯.
3. **"Contractible" is proved, not assumed.** [My] Lemma 3.1.5 derives ʃΛᵏ = ∗ from the vector
   space structure; `Λ-contractible` proves it the same way, with "contractible" read as
   ʃ-connected.
4. **Exactness is stated as kernel ⊆ image, with images as mere fibres.** "Crisply long exact"
   is carried by taking the whole hypothesis as a crisp parameter.
5. **"Therefore Λᵏ_cl are also infinitesimal"** is a consequence in [My]. It is not used yet.

**Sign-off:** ☐ approved ☐ changes requested
