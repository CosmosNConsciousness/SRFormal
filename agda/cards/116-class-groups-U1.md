# Card 116 — The class sequences at U(1) as exact sequences of abelian groups

**Status:** proved, for G = BU(1)_conn (unstable), for every test type X. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. It depends on the form-classifier
data (card 109, a cited hypothesis), as card 111 does.

**Paper reference:** P1 §3.3: classes Being_ω(X) = π₀𝓔_ω(X, Ê_ω), and the hexagon's maps on
classes. These are Stage 6's hypotheses (Lean card 54, `Hexagon` in `SRFormal/Classes/Basic.lean`):
"`exact_left` (im j = ker(θ, A)), `square`, `exact_right`, `ker_q` (ker q = im d, eq. fibq)". [My]
Def 3.2.8 and p. 33: "Though our notation may have suggested that the B^k_∇U(1) form a loop
spectrum, they do not. Indeed, ΩB^k_∇U(1) = ♭B^{k−1}U(1)". Stage 15 brief, item 2.

**Agda files:** `agda/SRFormal/Cohesion/DeloopU1.agda`, `ClassesU1.agda`

## Statement (plain language)

- U(1) and Λ¹ are abelian groups, and d : U(1) → Λ¹ is a homomorphism. So d deloops in every
  degree, and Y k := fib(K(U(1), k) → K(Λ¹, k)) is a tower with Y 1 ≃ BU(1)_conn and
  ΩY(k+1) ≃ Y k. Hence Y 2, Y 3, Y 4, … are crisp deloopings of BU(1)_conn as a higher group.
- For G = BU(1)_conn, take the delooping B(BU(1)_conn) := Ω²Y₄. Then:
  - card 113's six class sets are abelian groups;
  - card 113's six maps are homomorphisms;
  - the four Stage 6 conditions hold for them;
  - Be is Being(X) = π₀(X → BU(1)_conn), with the trivial connection as 0.

## Agda statements

```agda
-- DeloopU1
U1ab = Group→AbGroup U1 U1-comm        Λab = LeftModule→AbGroup (Λ 0)        dab = d₀
Y k = fiber (inducedFun-EM dab k) (inducedFun-EM dab k (0ₖ k))
ΩY : (k : ℕ) → Y (suc k) ≃ Ω (Y (suc (suc k)))                -- K(−,k+1) ≃ ΩK(−,k+2), naturally
Y₁≃BU1conn : Y 1 ≃ BU1conn                                       -- card 111's fib(Bd)
Y-conn : (n : ℕ) → Conn (Y (suc (suc n)))
Ω³Y₄≃BU1conn : Ω³Y₄ ≃ BU1conn          Ω³Y₄≃BU1conn-pt : … refl ↦ (embase , refl)
conn₄ : Conn Y₄    connΩ₄ : Conn ΩY₄    connΩ²₄ : Conn Ω²Y₄

-- ClassesU1, for every X : Type
U1-hexagon : Stage6Hexagon                    -- Agda mirror of Stage 6's Hexagon (HexagonRecord)
Being≃Be : ∥ (X → BU1conn) ∥₂ ≃ fst (Cl X 0 CG.G∙)      Being≃Be-0 : trivial class ↦ unit
-- card 113's maps (hexagon of Ω²Y₄) are the homomorphisms one degree up:
β-θ, β-A, β-q, β-ch, β-d, β-j : β (map₂ f h) ≡ Post X 0 f' (β h)
♭G∞-comm                                       -- card 113's left corner ♭G∞, abelian too
```

## Cross-system correspondence with Stage 6 (not a formal discharge)

Stage 6's Lean cards 54–60 take `H : Hexagon Be Bc F P L D` as a hypothesis. Its fields are
additive groups, homomorphisms θ, A, q, ch, j, d, and `exact_left`, `square`, `exact_right`,
`ker_q`. `HexagonRecord.Stage6Hexagon` restates these fields in Agda, field for field: ∃ is the
propositional truncation, and ↔ is a pair of maps. `U1-hexagon X` is an Agda instance of that
record at U(1):

| Lean field (card 54) | Agda `U1-hexagon X` |
|---|---|
| Be, Bc, F, P, L, D | Cl X 0 of G, ʃG, g, ʃg, fib(d), G∞ in the hexagon of ΩY₄, abelian |
| θ, A, q, ch, j, d | Post X 0 of θ, (−)ʃ, (−)ʃ, ʃθ, π∞ ∘ fst, θ ∘ π∞ |
| exact_left, square, exact_right, ker_q | ClassGroups at n = 0 (card 115) |

It is a correspondence between two systems, not a discharge. Lean does not see the Agda proof,
and the Lean hypotheses stay hypotheses in cards 54–60.

What it shows is that Stage 6's hypotheses hold for [My]'s unstable hexagon at G = BU(1)_conn,
for every test type X. The other Stage 6 hypotheses are not covered:
- divisibility of J (card 55);
- `A_eq` (card 62);
- the Lean instance at C_N (card 61), which is a different, concrete instance.

## Link with card 118 (Stage 16 review)

Card 118 works with BU(1)_conn := fib(Bd) directly. `HexagonLink.agda` gives the crisp pointed
equivalence BU(1)_conn ≃ Ω³Y₄ and carries the left half of the hexagon along it. Card 118's J(X)
is then exactly the image of the homomorphism Post X 0 j♭∙ of this card, under `Being≃Be`
(`J-link`). See card 118.

**Sign-off (Stage 16 review update):** ☒ approved — 2026-11-26

## Differences from the paper

1. **Restricted: unstable,** BU(1)_conn as a higher group, not P1's spectrum Ê_ω.
2. **The delooping of BU(1)_conn is fib(B²d), not a Deligne 2-stack, and Λ² is not used.** The
   brief asked for B²U(1)_conn defined like card 111, using Λ². That object is [My]'s B²_∇U(1),
   the Deligne complex U(1) → Λ¹ → Λ². It is not a delooping of BU(1)_conn: [My] p. 33,
   "ΩB^k_∇U(1) = ♭B^{k−1}U(1)", so ΩB²_∇U(1) = ♭BU(1) ≠ BU(1)_conn.
   - What deloops BU(1)_conn as a group is the complex U(1) → Λ¹ moved up one degree. That is
     Y 2 = fib(K(U(1),2) → K(Λ¹,2)), [My]'s B¹B¹_∇U(1) of Def 3.2.8. The comparison with
     Def 3.2.8's pullback is not formalized, as for card 111 and Def 3.2.1.
   - If the author wants Ê = B²_∇U(1) (P1's n = 2), that needs a separate instance: the hexagon
     at a delooping of B²_∇U(1). That instance uses Λ² and the cited exactness at Λ¹. It is not
     done.
3. **Which delooping.** Card 113 is generic in BG. Here BG := Ω²Y₄, so that Deloop applies with
   literal loop spaces: once for groups (D3, at ΩY₄) and once for commutativity (D4, at Y₄).
   Ω³Y₄ ≃ BU(1)_conn identifies Be with Being(X).
4. **The left corner.** Stage 6's L is taken as fib(d) ≃ ♭G∞ (`top`, card 110), as in
   ClassGroups. Card 113's ♭G∞ is matched separately by `β-j` and `♭G∞-comm`.
5. **Axioms used:** crisp Id-, ♭-, truncation- and S¹-induction; the line R with
   characteristic 0; R♭ in both directions; the form-classifier data (Λ¹ and d as a
   homomorphism). Not exactness or infinitesimality, and not Kock–Lawvere.

**Sign-off:** ☒ approved — 2026-11-25
