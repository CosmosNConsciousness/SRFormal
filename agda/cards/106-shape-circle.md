# Card 106 — ʃU(1) ≃ S¹, with the coequalizer R/ℤ identified with U(1) ([Sh] Thm 9.2)

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion` (Agda 2.8.0,
agda/cubical v0.9): no postulates, no unsafe pragmas, no holes. The axioms are crisp module
parameters (card 104); docs/CohesivePlan.md §2 names a model for each. `CoeqSet.agda` uses no
cohesion.

**Paper reference:** P1 eq. (u1-shape), "Π U(1) ≃ 𝐁ℤ", in the setting of P1 §4.1 (U(1) ≃ ℝ/ℤ).
[Sh] = Shulman, arXiv:1509.07584v3:
- Def 9.1: "The topological circle 𝕊¹ is the (homotopy) coequalizer of the pair of maps
  id, +1 : ℝ ⇉ ℝ. We might write this as 𝕊¹ :≡ ℝ/ℤ."
- Thm {UA} 9.2: "Suppose R is a set and f : R ≃ R an equivalence such that for all r : R and
  m, n : Z, if fⁿ(r) = fᵐ(r), then m = n. (In other words, the induced action of Z on R is
  free.) Then the homotopy coequalizer of R ⇉ R (id, f) is also a set."
- Cor {UA} 9.4: "The topological circle 𝕊¹ is a set."
- Thm {R♭} 9.17: "ʃ𝕊¹ = S¹."

Stage 13 brief, target (a), and the Stage 13 review (decision 1: one U(1)).

**Agda files:** `agda/SRFormal/Cohesion/CoeqSet.agda`, `ShapeCircle.agda`, `CircleU1.agda`

## Paper statement (plain language)

The shape of U(1) is the homotopy circle S¹. Here U(1) = R/ℤ, the quotient group of the line by
ℤ·1 (card 107). The proof goes through Shulman's coequalizer R/ℤ: it is a set, it is the quotient
group, and its shape is S¹.

## Agda statements

```agda
-- CoeqSet: [Sh] Thm 9.2, for any set R and equivalence e
data Coeq (f : R → R) : Type where [_] : R → Coeq f ; shift : (r : R) → [ r ] ≡ [ f r ]
fpow : ℤ → R → R                                        -- the ℤ-action fⁿ
shiftPow : (n : ℤ) (r : R) → [ r ] ≡ [ fpow n r ]
P : S¹ → Type                    P base = R ; P (loop i) = ua e i
substP : (n : ℤ) (u : R) → subst P (intLoop n) u ≡ fpow n u
isSetΣP : free → isSet (Σ S¹ P)
ua→-glue : PathP (λ i → ua→ h i (ua-gluePathExt e i a) ≡ h a i) refl refl     -- R a set
fromΣ-toΣ : (c : Coeq f) → fromΣ (toΣ c) ≡ c
isSetCoeq : (free : (r : R) (m n : ℤ) → fpow n r ≡ fpow m r → m ≡ n) → isSet (Coeq f)

-- ShapeCircle: [Sh] Thm 9.17 for the coequalizer
ʃ X = Null (Line Rring) X        isDiscrete X = isNull (Line Rring) X
ʃR-contr : isContr (ʃ R)         S¹-discrete : isDiscrete S¹
R/ℤ = Coeq (λ r → r + 1r)        q : R/ℤ → S¹
ʃR/ℤ≃S¹ : ʃ R/ℤ ≃ S¹             ʃR/ℤ≃S¹-pt : equivFun ʃR/ℤ≃S¹ ∣ [ 0r ] ∣ ≡ base

-- CircleU1: [Sh] Cor 9.4, the identification, and (a1) on U(1)
e+1 : R ≃ R                      fpow-ι : fpow is-set e+1 n r ≡ r + ι n
free : (r : R) (m n : ℤ) → fpow is-set e+1 n r ≡ fpow is-set e+1 m r → m ≡ n   -- char 0
isSetR/ℤ : isSet R/ℤ                                                              -- Cor 9.4
R/ℤ≃U1 : R/ℤ ≃ fst U1                       -- the coequalizer is the quotient group of card 107
ʃU1≃S¹ : ʃ (fst U1) ≃ S¹                    ʃU1≃S¹-pt : equivFun ʃU1≃S¹ ∣ π 0r ∣ ≡ base
```

## Library results used

`Cubical.Foundations.Univalence` (`ua`, `ua→`, `uaβ`, `~uaβ`, `ua-gluePathExt`),
`Cubical.HITs.S1` (`intLoop`, `winding`, `ΩS¹Isoℤ`, `toPropElim2`, `isGroupoidS¹`,
`IsoFunSpaceS¹`), `Cubical.HITs.Nullification` (`NullRecEquiv`, `generatorsConnected`, `rec`,
`elim`), `Cubical.HITs.SetQuotients`; card 107 (`U1`, `ι-inj`, `null-equiv`).

## Differences from the paper

1. **Flattening is used only as a retraction.** [Sh] proves Thm 9.2 through the flattening lemma,
   Coeq ≃ Σ S¹ P. Here only one half is proved: Coeq is a retract of Σ S¹ P (`fromΣ-toΣ`). A
   retract of a set is a set, so that is all Thm 9.2 needs. The square on the path constructor
   (`ua→-glue`) is filled using that R is a set. Freeness is stated with transport along
   `intLoop n` identified with fⁿ (`substP`), as in [Sh]'s proof.
2. **The identification with the quotient group is explicit.** [Sh] Cor 9.4 shows 𝕊¹ is a set.
   Since a set-level coequalizer is the set quotient, R/ℤ ≃ U(1) as types (`R/ℤ≃U1`). So (a1) is
   stated for the U1 of card 107, the same object as in card 108.
3. **The proof of ʃ𝕊¹ = S¹ is [Sh]'s.** ʃ preserves the coequalizer, since it reflects into
   discrete types; ʃR is contractible; and S¹ is discrete. It is stated as an equivalence through
   maps into discrete types (`discrete-yoneda`).
4. **U(1) is R/ℤ.** [My] defines it as the unit complex numbers over R. The two agree given the
   principle of constancy ([My] Rem 3.1.2), which is not assumed here.
5. **It holds from the stated axioms.** These are crisp Id-induction, crisp S¹-induction, the
   line R with characteristic 0, and real cohesion (R♭, the direction discrete ⇒ R-null).
   Kock–Lawvere is not used.

**Sign-off:** ☒ approved — 2026-11-24
