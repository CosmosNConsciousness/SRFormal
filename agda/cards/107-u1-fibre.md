# Card 107 — Nullification lemmas, U(1) = R/ℤ, and the fibre of BR → BU(1)

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion` (Agda 2.8.0,
agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The axioms are crisp module
parameters (card 104); docs/CohesivePlan.md §2 names a model for each.

**Paper reference:** the ingredients of P1 eq. (u1-shape), "Π 𝐁U(1)_conn ≃ 𝐁²ℤ". P1 §4.1: the
cover ℝ → U(1) with kernel ℤ. [Sh] = Shulman, arXiv:1509.07584v3; [My] = Myers, arXiv:2106.15390v2. Stage 13 brief, target (a).

**Agda files:** `agda/SRFormal/Cohesion/NullLemmas.agda`, `U1Group.agda`, `U1Fibre.agda`

## Statement (plain language)

- Nullification: a map whose fibres are S-connected induces an equivalence on maps into every
  S-null type, so its nullification is an equivalence. Families of null types descend:
  Null (Σ X (G ∘ ∣_∣)) ≃ Σ (Null X) G. A map of null types that is an equivalence on maps into
  null types is an equivalence.
- U(1) := R/ℤ, the quotient of the additive group of the line by ℤ·1. Its kernel is ℤ, since R
  has characteristic 0.
- The fibre of Bπ : BR → BU(1) over the base point is pointed-equivalent to Bℤ.

## Agda statements

```agda
isNullConn X = isContr (Null S X)
conn-const : isNullConn X → isNull S B → isEquiv (λ (b : B) (_ : X) → b)
precomp-equiv : (f : X → Y) → ((y : Y) → isNullConn (fiber f y)) → isNull S B → isEquiv (_∘ f)
null-yoneda : … → isEquiv f            null-equiv : … → isEquiv (Null-map f)
descent : Null S (Σ X (G ∘ ∣_∣)) ≃ Σ (Null S X) G                   -- G a family of null types
ιhom : GroupHom ℤGroup G        Z1 : NormalSubgroup G        U1 : Group ℓ-zero    -- U1 = G / Z1
ι-inj : (a b : ℤ) → fst ιhom a ≡ fst ιhom b → a ≡ b                  -- characteristic 0
π : R → fst U1      πhom : GroupHom G U1      π-surj      ker≅ℤ : Iso ℤ ker
BR = EM₁ G   BU = EM₁ U1   Bπ : BR → BU   Bι : EM₁ ℤGroup → BR
F₀ = fiber Bπ embase       Φ : EM₁ ℤGroup → F₀
Bℤ≃∙F₀ : (EM₁ ℤGroup , embase) ≃∙ F₀∙
```

## Library results used

`Cubical.HITs.Nullification`; `Cubical.Algebra.Group.QuotientGroup`, `Subgroup` (`imSubgroup`,
`isNormalIm`); `Cubical.HITs.SetQuotients.Properties` (`isEquivRel→TruncIso`);
`Cubical.Homotopy.EilenbergMacLane.Properties` (`ΩEM₁Iso`, `isConnectedEM₁`); card 95
(`connected-ΩEquiv→Equiv`).

## Differences from the paper

1. **The nullification lemmas are standard** (Rijke–Shulman–Spitters 2020) but are not in the
   library. They are proved here for nullification at any family.
2. **Opacity.** The loop decoders ΩBR → R, ΩBℤ → ℤ and ΩBU(1) → U(1) are `opaque`, together
   with the identification Ω F₀ ≅ ker π. Without that, Agda's conversion checker unfolds the
   transport-based `encode` over the ring structure and does not finish (it needed over 15 GB).
3. **One U(1).** This U1 is the object of both card 106 (ʃU1 ≃ S¹, through [Sh] Thm 9.2) and
   card 108 (ʃBU1 ≃∙ K(ℤ,2)).

**Sign-off:** ☒ approved — 2026-11-24
