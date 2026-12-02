# Card 175 — The SU(2) level: unit quaternions, its classifier, and P3 at a second level (cited-dependent)

**Status:** proved from the cited shape hypothesis (`ClosedManifoldShape`, card 167). Step 10a (a).
Checked with `--cubical --safe --guardedness --cohesion`. No postulates. Cited-dependent: not
counted (it sits with card 167 in "Statements that depend on a cited hypothesis").

**Paper reference:**
- P1 §2.3.1: "It is an equivalence precisely when $c_\omega$ is, that is, precisely when $\pi_1(G)=0$."
- P3 Rem postnikov-staging: "For non-abelian structure groups with multiple non-trivial homotopy
  groups (such as $SU(2)$ or $SO(1,3)$), Theorem~\ref{thm:charge-witness-general} treats one
  Postnikov stage per node: each node extracts one layer, the bottom layer of its own classifier,
  isolating the obstruction class in $\pi_{k}(G)$, … and producing the truncated shape corner
  $K(E,k+1)$ (Corollary~\ref{cor:tower-verification})."
- P3 Thm 4.6 (thm:charge-witness-general): "There is an explicit semantic function:
  $\Phi\colon \mathrm{Charge} \simeq \pi_k(G) \simeq E \longrightarrow \pi_{k+1}(K(E, k+1)) \simeq E$,
  … and it is an isomorphism of groups."

**Agda files:** `agda/SRFormal/Quaternions.agda` (no cited hypothesis),
`agda/SRFormal/Cohesion/SU2Level.agda`

## Paper statement (plain language)

SU(2) is simply connected, so its intrinsic cell is silent. Its bottom homotopy group is
π₃(SU(2)) ≅ ℤ (k = 3, E = ℤ): the Postnikov stage of its classifier is the corner K(ℤ, 4), and
P3's Φ is a group isomorphism Charge ≅ π₃(G) ≅ ℤ → π₄(K(ℤ,4)).

## Agda statements

```agda
-- Quaternions.agda, for every commutative ring R (no hypothesis)
qmul : V → V → V                                   -- the Hamilton product on R⁴
norm-mul : sumSq (qmul p q) ≡ sumSq p · sumSq q     -- the norm is multiplicative
SU2 : Group ℓ-zero ;  SU2-carrier : fst SU2 ≡ Sph R 3   -- the unit quaternions, on the 3-sphere

-- SU2Level.agda (over the line Rring of the cohesive layer)
BSU2 = EM₁ (SU2 Rring) ;  BSU2-conn : Conn BSU2
ΩBSU2≃S³ : (embase ≡ embase) ≃ Sph Rring 3
SU2-silent : ClosedManifoldShape Rring ʃ → (Y : Type) → ηInvertible (cω BSU2 …) (π* (cω BSU2 …) Y)
-- with 𝒞 : ClosedManifoldShape Rring ʃ, X∙ = (ʃ BSU2 , ∣ embase ∣):
π₄≅ℤ : GroupIso (πGr 3 X∙) ℤGroup                   -- π₄(ΠBSU(2)) ≅ π₃(S³) ≅ ℤ
SU2-halting : EM∙ ℤAbGroup 4 ≃∙ hLevelTrunc∙ 6 X∙   -- τ_{≤4} ΠBSU(2) ≃∙ K(ℤ, 4)
Charge = ∥ (S₊ 3 → ʃ (Path BSU2 embase embase)) ∥₂   -- [S³, ΠSU(2)]
Φ-SU2 : Iso Charge (π 4 (EM∙ ℤAbGroup 4))
Φ-SU2-hom : GroupIso (πGr 2 (Ω X∙)) (πGr 3 (EM∙ ℤAbGroup 4))
```

## Proof

1. The Hamilton product's laws (associativity, units, q·q̄ = |q|², multiplicativity of the norm)
   are ring identities, proved by the ring solver. So the unit 3-sphere Sph R 3 is a group.
2. ΩBSU(2) ≃ SU(2) = Sph 3 (`ΩEM₁Iso`). By the cited hypothesis, ʃ(Sph 3) ≃ S³, so
   ʃSU(2) ≃ S³ ([My] Lemma 2.4.1 identifies ʃΩBSU(2) with ΩʃBSU(2)). `SU2-silent` is card 166's
   `S³-silent` at this G.
3. Hence ΠBSU(2) is 3-connected (`conn : isConnected 5`) with π₄ ≅ π₃(S³) ≅ ℤ (`πₙSⁿ≅ℤ`).
   `SU2-halting` is the halting form (card 97) at k = 3.
4. ΩΠBSU(2) is a 2-connected H-space (loop composition) with π₃ ≅ ℤ, so card 100's Φ_G applies.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `SU2`, `BSU2`, `ΩBSU2≃S³` | (b) | SU(2) as the structure group of a level |
| `SU2-silent` | (a) | "precisely when π₁(G)=0", the direction π₁ = 0 ⇒ equivalence, at SU(2) |
| `π₄≅ℤ`, `SU2-halting` | (a) | "producing the truncated shape corner K(E,k+1)", at SU(2): k = 3, E = ℤ |
| `Φ-SU2`, `Φ-SU2-hom` | (a) | Thm 4.6's Φ at G = SU(2), k = 3, E = ℤ |

**Non-vacuity.** SU2 is a group for every commutative ring (e.g. ℤ, where its points are ±1, ±i,
±j, ±k). The cited hypothesis holds in the model (card 167). Under it every conclusion has content:
π₄ ≅ ℤ is not trivial.

## Differences from the paper

1. **Cited-dependent.** Everything after step 1 uses `ClosedManifoldShape` (card 167). Without it
   ʃBSU(2) would be a delooping of S³, which is open in plain HoTT (card 167). So these rows are
   not counted.
2. **SU(2) over the line.** SU(2) is the unit quaternions over the cohesive layer's line `Rring`,
   with the 3-sphere's shape given by the cited hypothesis. Its Lie structure is not used.
3. **Thm 4.6's hypotheses.** The bundle-triviality and the base ΠX ≃ S³ are not formalized: Charge is
   defined as [S³, ΠSU(2)], as in card 100. P3 Thm 3.5 and Thm 4.1 are stated by the paper at U(1)
   only ("Work at the U(1) level", "Let G = U(1)"); their second-level form is Thm 4.6, which this
   card proves at SU(2).
4. **P3 Rem postnikov-staging** stays pending as a whole (it is an author's claim about every node);
   this card proves its SU(2) instance for the bottom stage.

**Sign-off:** ☒ approved — 2026-12-02
