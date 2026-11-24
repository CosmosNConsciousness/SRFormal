# Card 105 — Identifications in ♭, and discreteness of S¹

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion` (Agda 2.8.0,
agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The axioms are crisp module
parameters (card 104); docs/CohesivePlan.md §2 names a model for each.

**Paper reference:** the facts behind P1's "Cohesion makes Disc fully faithful" (§2.3) and the
discreteness of the shape corner. [Sh] = Shulman, arXiv:1509.07584v3; [My] = Myers, arXiv:2106.15390v2. Stage 13 brief, target (a).

**Agda files:** `agda/SRFormal/Cohesion/FlatPath.agda`, `FlatConn.agda`, `Discrete.agda`

## Statement (plain language)

- (u♭ = v♭) ≃ ♭(u = v) for crisp u, v ([Sh] Thm 6.1).
- Under that equivalence, ε on paths is the counit of ♭(u = v) ([My] Lemma 2.1.3).
- A crisp 0-connected type whose loops are crisply discrete is crisply discrete. This follows
  the pattern of [My] Lemma 2.1.4.
- ♭S¹ ≃ S¹: S¹ is crisply discrete ([Sh] Cor 6.5, Thm 6.21).

## Agda statements

```agda
con≡ : (@♭ p : u ≡ v) → con u ≡ con v            -- p ↦ p^{=♭} ([Sh] Cor 6.3)
con≡-refl : con≡ (refl {x = u}) ≡ refl            ε-con≡ : cong ε (con≡ p) ≡ p
flat-path : (@♭ u v : A) → Iso (con u ≡ con v) (♭ (u ≡ v))        -- [Sh] Thm 6.1
cong-ε-is-ε : cong ε p ≡ ε (encode u (con v) p)                   -- [My] Lemma 2.1.3
cong-ε-isEquiv : isEquiv (ε {A = u ≡ v}) → isEquiv {A = con u ≡ con v} (cong ε)
♭-Conn : (@♭ connX : Conn X) → Conn (♭ X)                          -- [Sh] Cor 6.7, n = 0
conn-discrete : (@♭ x₀ : X) (@♭ connX : Conn X) → isEquiv (ε {A = x₀ ≡ x₀}) → isEquiv (ε {A = X})
s : S¹ → ♭ S¹                ♭S¹≅S¹ : Iso (♭ S¹) S¹            isEquiv-εS¹ : isEquiv (ε {A = S¹})
```

## Library results used

`Cubical.HITs.S1`, `Cubical.HITs.Truncation` (`propTruncTrunc1Iso`); card 95's
`connected-ΩEquiv→Equiv`.

## Differences from the paper

1. **`conn-discrete` is proved here.** [My] Lemma 2.1.4 states the delooping fact for crisp
   higher groups. This card proves the discreteness consequence directly, with card 95 doing the
   Whitehead-style step (a map of connected types that is an equivalence on loops).
2. **♭S¹ ≃ S¹ is proved by hand.** It is not deduced from [Sh] Cor 6.4 (♭ commutes with
   coequalizers): the inverse is built with p ↦ p^{=♭}, and crisp S¹-induction closes the round
   trip.

**Sign-off:** ☐ approved ☐ changes requested
