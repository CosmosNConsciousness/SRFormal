# Card 104 — The synthetic cohesive layer: ♭ and the axioms

**Status:** constructed. Checked with `--cubical --safe --guardedness --cohesion` (Agda 2.8.0,
agda/cubical v0.9). No postulates.

**Paper reference:** the setting of P1 §2.1–§2.3 (the cohesive base 𝓔_dSt, the formal disk
𝔻 = {ε ∈ R | ε² = 0}, the modalities Π ⊣ Disc ⊣ Γ). Stage 12 plan (docs/CohesivePlan.md),
decision 1. [Sh] = Shulman, arXiv:1509.07584v3; [My] = Myers, arXiv:2106.15390v2.

**Agda files:** `agda/SRFormal/Cohesion/Flat.agda`, `agda/SRFormal/Cohesion/Axioms.agda`

## Statement (plain language)

The internal language of a cohesive ∞-topos, as in Shulman's spatial type theory:
- crisp variables and the flat modality ♭;
- the crisp induction principles;
- a line R: a commutative ring of characteristic 0 with the Kock–Lawvere axiom for 𝔻;
- real cohesion for R: a crisp type is discrete iff every map from R into it is constant;
- the shape ʃ, defined as nullification at R.

## Agda statements

```agda
data ♭ {@♭ ℓ : Level} (@♭ A : Type ℓ) : Type ℓ where con : (@♭ x : A) → ♭ A
ε : ♭ A → A                     ♭-ind : ((@♭ x : A) → C (con x)) → (x : ♭ A) → C x
♭Crisp  : Typeω   -- [Sh] Lemma 5.1, crisp ♭-induction (eliminator , computation)
J♭Crisp : Typeω   -- [Sh] Thm 5.6, crisp Id-induction
∥∥Crisp : Typeω   -- [Sh] Thm 5.8, crisp truncation-induction
tr♭ : (@♭ C : (@♭ z : B) → Type ℓ') (@♭ p : u ≡ v) → C u → C v
S¹Crisp : J♭Crisp → Typeω         -- [Sh] Thm 5.7 remark, crisp S¹-induction
𝔻 = Σ[ d ∈ R ] d · d ≡ 0r           fromℤ n = n ℤ[ Radd ]· 1r        Line _ = R
record LineAxioms : Type where
  char0 : (n : ℤ) → fromℤ n ≡ 0r → n ≡ pos 0
  KL    : isEquiv (λ (ab : R × R) (d : 𝔻) → fst ab + snd ab · fst d)
R♭→ : {@♭ ℓ} (@♭ A : Type ℓ) → isEquiv (ε {A = A}) → isNull Line A   -- [Sh] Axiom R♭
R♭← : {@♭ ℓ} (@♭ A : Type ℓ) → isNull Line A → isEquiv (ε {A = A})
-- Stage 16 additions (types; taken as crisp module parameters where used)
♭𝔻≃1 = isContr (♭ 𝔻)                                         -- the only crisp infinitesimal is 0
ℚAlgebra = (n : ℕ) → Σ[ r ∈ R ] fromℤ (pos (suc n)) · r ≡ 1r  -- R is a ℚ-algebra
```

## Library results used

Agda's `--cohesion` (crisp variables); `Cubical.HITs.Nullification` (`isNull`, `Null`);
`Cubical.Algebra.CommRing`; `Cubical.Algebra.Group.ZAction`.

## Differences from the paper

1. **Axioms as crisp module parameters, not record fields.** Agda 2.8 rejects any record field
   whose type mentions ♭ ("… is not usable at the required modality @ω"), and `--flat-split`
   is incompatible with `--safe` (the flag tests in agda/cohesion-test). So the axioms
   that mention ♭ have their *types* defined here, and every module takes them as crisp
   parameters. The ring axioms are the record `LineAxioms`. Nothing is postulated.
2. **[Sh] derives the crisp induction principles from ♯.** Agda's `--cohesion` has no ♯, so
   each principle is an axiom, with its computation rule as a path.
3. **The line has nilpotents**, as P1 §2.1 requires (decision 1). It is not [Sh]'s Dedekind
   reals. This matches [My] Assumption 1's smooth reals ("Note: the smooth reals will not be
   the Dedekind reals"), with Kock–Lawvere added.
4. **ʃ is defined, not assumed**: `Null Line`, the library's nullification HIT ([Sh] Def 9.6).
5. **Unity of Opposites ([My] Axiom 2) is not an axiom.** It follows from R♭ once ʃ is
   R-nullification.
6. **Which results use which axioms.** Crisp ♭-induction (`♭Crisp`) and Kock–Lawvere are part
   of the layer but are not used by cards 105–108. Card 106 uses crisp Id- and S¹-induction,
   characteristic 0 and R♭ (discrete ⇒ R-null). Card 108 also uses crisp truncation-induction
   and the converse direction of R♭.
7. **Semantics.** Every axiom holds in SynthDiff∞Grpd. Interpreting crisp (cubical) type theory
   with univalent universes there is an open problem ([Sh] Rem 7.5; [My] Rem 1.5.4); see
   CohesivePlan §2.

**Sign-off:** ☒ approved — 2026-11-24

## Stage 16 update: two further axioms

- **♭𝔻 ≃ 1.** The author's decision (Stage 15 review) cites P1 §2.1 as "over ordinary Cartesian
  spaces it collapses to the point". That wording is not in P1; the nearest sentences are in §2.2
  (The Tower of Slice Toposes):
  - "The points D are infinitesimal: a map from an ordinary Cartesian space into D factors
    uniquely through its point, so reduction ℝⁿ × D ↦ ℝⁿ is right adjoint to the inclusion of
    Cartesian spaces."
  - "As a sheaf on C^∞Cart it sends U to {f ∈ C^∞(U) : f² = 0}, and C^∞(U) is reduced, so that
    set is {0} and 𝔻 becomes the terminal object. The image of the atom of §… collapses to a
    point, and with it every construction of this paper that rests on ℑ."

  **Model:** the ∞-Cahiers topos. The crisp (global) points of 𝔻 are maps from the point ℝ⁰,
  that is, {ε ∈ ℝ | ε² = 0} = {0}.
- **R is a ℚ-algebra.** It is used for the divisibility of J (card 118). No derivation from the
  other axioms was found: characteristic 0 makes ℤ → R injective, not invertible on positive
  integers. **Model:** C^∞(ℝ) ⊇ ℚ.

**Sign-off (Stage 16 update):** ☒ approved — 2026-11-25
