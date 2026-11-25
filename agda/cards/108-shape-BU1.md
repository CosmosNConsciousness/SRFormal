# Card 108 — ʃBU(1) ≃∙ K(ℤ,2)

**Status:** proved, in a restricted form. Checked with `--cubical --safe --guardedness
--cohesion` (Agda 2.8.0, agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The
axioms are crisp module parameters (card 104); docs/CohesivePlan.md §2 names a model for each.

**Paper reference:** P1 eq. (u1-shape): "Ω^∞ΠÊ_ω ≃ 𝐁(ΠU(1)) ≃ 𝐁²ℤ ≃ K(ℤ,2)", with
Ω^∞Ê_ω ≃ 𝐁U(1)_conn. [My] §1.5 (p. 16): "for example ʃ𝐁U(1) ≃ 𝐁²ℤ, where the former is the
moduli stack of Hermitian line bundles and the latter is the constant stack at a double
delooping of the integers". Stage 13 brief, target (a).

**Agda files:** `agda/SRFormal/Cohesion/ShapeBU1.agda`; restated on the single U(1) in
`agda/SRFormal/Cohesion/CircleU1.agda`

## Restrictions

1. **Unstable, not spectra (remains).** It proves the underlying unstable statement
   ʃBU(1) ≃∙ K(ℤ,2), not Π Ê ≃ Σ²Hℤ as spectra (CohesivePlan risk R3). This stays.
2. ~~BU(1), not BU(1)_conn.~~ **Removed in Stage 14 (c3):** card 111 proves that
   BU(1)_conn → BU(1) is a ʃ-equivalence and `ʃBU1conn≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU1conn∙`. It uses
   the data of [My]'s form classifiers (card 109, a cited hypothesis) and BU(1)_conn := fib(Bd),
   the connection groupoid Λ¹ // U(1). The comparison with [My] Def 3.2.1 is not formalized
   (card 111, item 1).
3. **From the stated axioms.** It holds from the axioms of card 104, taken as crisp module
   parameters: crisp Id-induction, crisp truncation-induction, crisp S¹-induction, the line R with
   characteristic 0, and real cohesion in both directions (R♭). Kock–Lawvere is not used. The
   BU(1)_conn form adds the form-classifier data.

## Paper statement (plain language)

The shape of the classifying stack of U(1)-bundles is K(ℤ,2).

## Agda statements

```agda
BAut : Type₁                          BAut = Σ[ X ∈ Type ] ∥ X ≃ F₀ ∥₁
BAut-null : isNull S BAut             -- card 105 (conn-discrete) and R♭
y₀ : ʃ BU                             ʃBU∙ : Pointed ℓ-zero
ʃBU≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU∙       -- ʃBU(1) ≃∙ K(ℤ,2), BU = EM₁ U1

-- CircleU1: the same U1 as card 106's ʃU1≃S¹
ʃBU1≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ (ʃ (EM₁ U1) , snd ʃBU∙)

-- BU1Conn (Stage 14, card 111): for BU(1)_conn
ʃforget : ʃ BU1conn ≃ ʃ BU
ʃBU1conn≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU1conn∙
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

The three restrictions above, and:

1. **A synthetic proof, where [My] cites a semantic fact.** [My] states ʃ𝐁U(1) ≃ 𝐁²ℤ for
   smooth stacks, citing Schreiber. The synthetic route [My] indicates (p. 23, through Myers'
   *Good fibrations*, Thm 8.6) is not used. Instead the fibre family of BR → BU(1), whose fibres
   are merely Bℤ, descends along σ because BAut(F₀) is discrete. Its total space ʃBR is
   contractible, so ΩʃBU(1) ≃ Bℤ.
2. **One U(1).** U(1) is the quotient group R/ℤ of card 107. Card 106 identifies it with
   [Sh]'s coequalizer ([Sh] Thm 9.2, Cor 9.4), and proves ʃU(1) ≃ S¹ for the same object.

**Sign-off:** ☒ approved — 2026-11-24

**Sign-off (Stage 14 update, restriction 2 removed):** ☐ approved ☐ changes requested
