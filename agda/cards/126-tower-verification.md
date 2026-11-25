# Card 126 — Phase (d), items 8 and 9: P3 Cor 4.8 and Constructive Sufficiency

**Status:** proved, structurally (see Differences). Checked with `--cubical --safe --guardedness`
(`TowerVerification.agda`) and `--cohesion` (the U(1) level, `TowerRegulator.agda`). No
postulates.

**Paper reference:** P3 Cor 4.8 (Structural Verification of the Tower): "At every level the
explicit evaluation of the semantic function Φ carries the extracted charge to the class in
π_{k+1}(ΠÊ_ω) that cancels the obstruction produced by the long exact sequence of [P1, §2.4.4],
the corner being ΠÊ_ω ≃ K(E,k+1). The delooping halts at that corner by the halting condition of
[P1, §2.4.4], a condition on the chosen Ê_ω. For every obstruction class the delooping algorithm
produces, Spectral Realization generates the corresponding physical spectrum required to witness
and trivialize it." P3 Cor DCCT-suffices (Constructive Sufficiency): "The Spectral Realization
framework operates within standard Differential Cohesive Homotopy Type Theory (DCCT). It requires
no passage to directed HoTT, because Spectral Realization constructs the missing inverse 2-cells at
each step of the tower, and they are not posited as free background data." CohesivePlan §8,
items 8 and 9.

**Agda files:** `agda/SRFormal/Cohesion/TowerVerification.agda`, `TowerRegulator.agda`

## Agda statements

```agda
record HaltingDatum : corner ; k ; E ; conn : isConnected (2 + k) corner ; π≅E : π_{k+1} corner ≅ E
tower-halts : (level : ℕ → HaltingDatum) (n : ℕ) → K(E n, k n + 1) ≃∙ τ≤(k n + 1) (corner n)
obstruction-group : π_{k+1} (corner n) ≅ E n
U1-level : HaltingDatum            -- corner ʃBU(1), k = 1, E = ℤ (card 108's hypotheses)
inverse-2cell : (ob : Ω² A) → Σ[ σ ∈ Ω² A ] ob ∙ σ ≡ refl        -- item 9, the literal statement
```

## Differences from the paper

1. **Item 8 is structural.** It holds for every tower whose levels carry card 97's halting datum:
   every level halts, and the corner's π_{k+1} is the extracted group. The per-level content P3
   cites is formalized elsewhere:
   - the class equation and cancellation at U(1) (card 85);
   - Φ_G as a group isomorphism for every k (card 100);
   - the general Eilenberg–MacLane stage (card 87).
   Not formalized:
   - "Spectral Realization generates the corresponding physical spectrum" at a general level.
     That needs a hexagon Ê_ω for that level's G, and the layer has one only at U(1)
     (cards 110–118). Non-abelian levels stay out of reach.
   - The ambient "tower of slice ∞-toposes" (risk R4).
2. **Item 9: the literal statement is trivial internally.** Every 2-cell has an inverse
   (`inverse-2cell`). The content is that the class Spectral Realization computes from the causal
   datum is that inverse: P3 Thm type-evaluation, "Its existence is not inferred from the
   non-triviality of this group". At U(1) that is card 85.
   "Operates within standard DCCT … requires no passage to directed HoTT" is a statement about the
   metatheory and has no internal counterpart. The evidence is that the whole layer is carried out
   in a non-directed type theory (`--cohesion --safe`, no directed primitives). The directedness
   itself (End(x) ≅ ℕ, not ℤ) is Lean cards 01 and 101.
3. **Axioms used:** none for the generic statements; those of card 108 for `U1-level`.

**Sign-off:** ☐ approved ☐ changes requested
