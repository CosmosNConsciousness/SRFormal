# Card 106 — ʃ(R/ℤ) ≃ S¹

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion` (Agda 2.8.0,
agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The axioms are crisp module
parameters (card 104); docs/CohesivePlan.md §2 names a model for each.

**Paper reference:** P1 eq. (u1-shape), "Π U(1) ≃ 𝐁ℤ", in the setting of P1 §4.1 (U(1) ≃ ℝ/ℤ).
[Sh] Def 9.1 ("𝕊¹ :≡ ℝ/ℤ"), Thm {R♭} 9.17 ("ʃ𝕊¹ = S¹"). Stage 13 brief, target (a).

**Agda file:** `agda/SRFormal/Cohesion/ShapeCircle.agda`

## Paper statement (plain language)

The shape of the circle R/ℤ (the coequalizer of id and +1 on the line) is the homotopy circle S¹.

## Agda statements

```agda
ʃ : Type → Type                     ʃ X = Null (Line Rring) X
isDiscrete X = isNull (Line Rring) X
ʃR-contr : isContr (ʃ R)                              -- [Sh] Cor 9.10/9.11
S¹-discrete : isDiscrete S¹                           -- card 105 and R♭
data R/ℤ : Type where [_] : R → R/ℤ ; shift : (r : R) → [ r ] ≡ [ r + 1r ]
q : R/ℤ → S¹
precomp-q : isDiscrete B → isEquiv (λ (f : S¹ → B) → f ∘ q)
discrete-yoneda : … → isEquiv f
φ : ʃ R/ℤ → S¹
ʃR/ℤ≃S¹ : ʃ R/ℤ ≃ S¹                                  -- [Sh] Thm 9.17
ʃR/ℤ≃S¹-pt : equivFun ʃR/ℤ≃S¹ ∣ [ 0r ] ∣ ≡ base
```

## Library results used

`Cubical.HITs.Nullification` (`NullRecEquiv`, `generatorsConnected`, `rec`),
`Cubical.HITs.S1` (`IsoFunSpaceS¹`), `Σ-cong-equiv`.

## Differences from the paper

1. **R/ℤ is [Sh]'s coequalizer** (a HIT), not a set quotient. [Sh] Thm 9.2 / Cor 9.4 shows they
   agree when R has characteristic 0. That identification is **not yet formalized**: card 108
   uses the quotient *group* U(1) = R/ℤ, and linking the two needs [Sh] Thm 9.2 (the flattening
   lemma).
2. **The proof is [Sh]'s.** ʃ preserves the coequalizer (as a reflector into discrete types),
   ʃR is contractible, and S¹ is discrete. It is stated as an equivalence through maps into
   discrete types (`discrete-yoneda`).
3. **U(1) is R/ℤ.** [My] defines it as the unit complex numbers over R; the two agree given the
   principle of constancy ([My] Rem 3.1.2), which is not assumed here.

**Sign-off:** ☐ approved ☐ changes requested
