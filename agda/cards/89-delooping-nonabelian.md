# Card 89 — The delooping isomorphism at k = 0, for any group

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Lem "The shape corner deloops the obstruction group" (lem:delooping-id) at
k = 0. Its k = 0 case is the one P1 eq. (halting) allows for non-abelian E: "The first delooping
exists for any group E … when E is non-abelian, necessarily with k = 0". Stage 9 brief, item 1.

**Agda file:** `agda/SRFormal/DeloopingNonAbelian.agda`

## Paper statement (plain language)

At k = 0 the iterated-delooping isomorphism is E ≅ π₁(B E). It places the obstruction class in
π₁ of the shape corner B E, for any discrete group E, abelian or not.

## Agda statements

```agda
BE : Pointed ℓ                                   -- EM₁ E , embase  (the delooping B E)
ΩBE≅E : Iso (typ (Ω BE)) (fst E)
π₁BE : GroupIso E (πGr 0 BE)                     -- E ≅ π₁(B E), for any group E
```

## Library results used

`Cubical.HITs.EilenbergMacLane1` (`EM₁`, `emloop`, `emloop-comp`, `emsquash`);
`Cubical.Homotopy.EilenbergMacLane.Properties` (`ΩEM₁Iso`).

## Differences from the paper

1. **Removes card 83's abelian hypothesis at k = 0.** Card 83 states the lemma for abelian E and
   every k. This card covers k = 0 for every group. For k ≥ 1, B^{k+1}E needs E abelian, so
   card 83's hypothesis there is required.
2. **The halting condition is still a hypothesis.** The shape corner is taken to be B E (card 83,
   item 2).

**Sign-off:** ☒ approved — 2026-11-22
