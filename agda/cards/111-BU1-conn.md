# Card 111 — BU(1)_conn → BU(1) is a ʃ-equivalence; ʃBU(1)_conn ≃∙ K(ℤ,2)

**Status:** proved, from the axioms and the data of the form classifiers (card 109). Checked with
`--cubical --safe --guardedness --cohesion`. No postulates.

**Paper reference:** P1 eq. (u1-shape): "Ω^∞ΠÊ_ω ≃ 𝐁(ΠU(1)) ≃ 𝐁²ℤ ≃ K(ℤ,2)", with
Ω^∞Ê_ω ≃ 𝐁U(1)_conn (P1 §2.3: "with Ê_ω the degree-n differential integral cohomology spectrum,
whose underlying object is Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn"). [My] = Myers, arXiv:2106.15390v2, §3.2.
Stage 14 brief, c3.

**Agda file:** `agda/SRFormal/Cohesion/BU1Conn.agda`

## Statement (plain language)

U(1)-bundles with connection have the same shape as U(1)-bundles: forgetting the connection is a
ʃ-equivalence. So ʃBU(1)_conn ≃∙ K(ℤ,2).

## Agda statements

```agda
Λ¹ = LeftModule→Group (FormData.Λ D 0)     BΛ¹ = EM₁ Λ¹
Bd : BU → BΛ¹                              -- delooping of d : U(1) → Λ¹ (d log)
BU1conn = fiber Bd embase                  -- BU(1)_conn
forget : BU1conn → BU                      -- = fst
ʃforget : ʃ BU1conn ≃ ʃ BU                 -- forget is a ʃ-equivalence
ʃBU1conn≃∙K₂ : EM∙ ℤAbGroup 2 ≃∙ ʃBU1conn∙ -- card 108 for BU(1)_conn
```

## Differences from the paper

1. **The definition of BU(1)_conn.** It is fib(Bd : BU(1) → BΛ¹): a U(1)-bundle P with a point of
   the Λ¹-torsor Bd(P), the torsor of connections on P. A gauge transformation u acts on it by
   A ↦ A + du. Equivalently it is the action groupoid Λ¹ // U(1), the usual stack of bundles with
   connection.
   - [My] Def 3.2.1 defines B¹_∇U(1) instead as the pullback B²ℤ ×_{♭B²R} Λ²_cl.
   - The two agree via [My] Remark 3.2.5 (B¹_∇U(1) = BU(1) ×_{BΛ¹_cl} Λ²_cl) and exactness at Λ²,
     but that comparison is **not formalized**. It needs [My] Thm 3.1.6 at n = 2.
2. **Proof.** The fibres of `forget` are merely ΩBΛ¹ ≃ Λ¹. Λ¹ is ʃ-contractible ([My]
   Lemma 3.1.5, card 109), so `forget` has ʃ-connected fibres and is a ʃ-equivalence (NullLemmas).
   Card 108 then gives K(ℤ,2).
3. **What is used from Assumption 1:** only the data, Λ¹ as an R-vector space and d : U(1) → Λ¹ as
   a group homomorphism. Exactness and infinitesimality are not used.
4. **Still restricted: unstable.** This is ʃBU(1)_conn ≃∙ K(ℤ,2) as pointed types, not
   Π Ê_ω ≃ Σ²Hℤ as spectra (card 108's first restriction).

**Sign-off:** ☐ approved ☐ changes requested
