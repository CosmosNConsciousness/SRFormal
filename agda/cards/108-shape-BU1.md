# Card 108 — ʃBU(1) ≃∙ K(ℤ,2)

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion` (Agda 2.8.0,
agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The axioms are crisp module
parameters (card 104); docs/CohesivePlan.md §2 names a model for each.

**Paper reference:** P1 eq. (u1-shape): "Ω^∞ΠÊ_ω ≃ 𝐁(ΠU(1)) ≃ 𝐁²ℤ ≃ K(ℤ,2)", with
Ω^∞Ê_ω ≃ 𝐁U(1)_conn. [My] §1.5 (p. 16): "for example ʃ𝐁U(1) ≃ 𝐁²ℤ, where the former is the
moduli stack of Hermitian line bundles and the latter is the constant stack at a double
delooping of the integers". Stage 13 brief, target (a).

**Agda file:** `agda/SRFormal/Cohesion/ShapeBU1.agda`

## Paper statement (plain language)

The shape of the classifying stack of U(1)-bundles is K(ℤ,2).

## Agda statements

```agda
BAut : Type₁                          BAut = Σ[ X ∈ Type ] ∥ X ≃ F₀ ∥₁
BAut-null : isNull S BAut             -- card 105 (conn-discrete) and R♭
y₀ : ʃ BU                             ʃBU∙ : Pointed ℓ-zero
ʃBU≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU∙       -- ʃBU(1) ≃∙ K(ℤ,2)
```

The proof uses these private steps:
- `F₀-null`;
- `ʃBR-contr` (BR is ʃ-connected);
- `Ĝ : ʃ BU → BAut` (the descended fibre family);
- `total-contr` (Σ 𝒢 ≃ ʃBR ≃ 1);
- `ΩʃBU≃∙F₀` (fundamental theorem of identity types);
- `ʃBU-conn`, `ʃBU-lvl`, `π₂ʃBU`;
- EM recognition (card 96).

## Library results used

`Cubical.HITs.Nullification`, `Cubical.Foundations.Equiv.Fiberwise` (`recognizeId`),
`Cubical.Homotopy.Group.Base` (`GrIso-πΩ-π`, `πIso`), `Cubical.Homotopy.Connected`
(`isConnectedPoint2`); cards 95, 96, 89 (`π₁BE`), 105, 106, 107.

## Differences from the paper

1. **A synthetic proof, where [My] cites a semantic fact.** [My] states ʃ𝐁U(1) ≃ 𝐁²ℤ for
   smooth stacks, citing Schreiber. The synthetic route [My] indicates (p. 23, through
   Myers' *Good fibrations*, Thm 8.6) is not used. Instead the fibre family of BR → BU(1),
   whose fibres are merely Bℤ, descends along σ because BAut(F₀) is discrete. Its total space
   ʃBR is contractible, so ΩʃBU(1) ≃ Bℤ.
2. **BU(1), not BU(1)_conn.** P1's corner is 𝐁U(1)_conn. ʃ𝐁U(1)_conn ≃ ʃ𝐁U(1) needs [My]'s
   form classifiers (Def 3.2.1, Lemma 3.2.2); that is target (c).
3. **U(1) is the quotient group R/ℤ.** Card 106's ʃ(R/ℤ) ≃ S¹ is for the coequalizer. The two
   agree by [Sh] Thm 9.2, which is not yet formalized (card 106, item 1).
4. **The stable statement ΠÊ_ω ≃ Σ²Hℤ is not formalized** (spectra; CohesivePlan risk R3).

**Sign-off:** ☐ approved ☐ changes requested
