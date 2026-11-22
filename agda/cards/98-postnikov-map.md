# Card 98 — The Postnikov map G → τ_{≤k} G ≃∙ K(π_k G, k)

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm 4.6 (thm:charge-witness-general): "the map G → K(E, k) that the
Postnikov stage supplies", with G "(k−1)-connected and π_k(G) ≃ E". Stage 10 brief, item 1,
milestone (c). It completes card 93.

**Agda file:** `agda/SRFormal/EMCorollaries.agda`

## Paper statement (plain language)

A (k−1)-connected G has a map G → K(π_k G, k), its first Postnikov stage, which is an isomorphism
on π_k.

## Agda statements

```agda
-- G : Pointed ℓ
postnikov₁ : isConnected 2 (typ G) → (EM₁ (πGr 0 G) , embase) ≃∙ hLevelTrunc∙ 3 G   -- k = 1
postnikov-map₁ : isConnected 2 (typ G) → typ G → EM₁ (πGr 0 G)
πAb : (j : ℕ) → AbGroup ℓ                                    -- π_{j+2} G, abelian
postnikov : (j : ℕ) → isConnected (3 + j) (typ G)
  → EM∙ (πAb j) (suc (suc j)) ≃∙ hLevelTrunc∙ (4 + j) G      -- k = j + 2
postnikov-map : (j : ℕ) → isConnected (3 + j) (typ G) → typ G → EM (πAb j) (suc (suc j))
```

## Library results used

`Cubical.Homotopy.Group.Base` (`π-comm`, `πTruncGroupIso`), cards 95–97.

## Differences from the paper

1. **The map is G → τ_{≤k} G followed by the inverse of the recognition equivalence.**
   x ↦ invEq (postnikov …) ∣x∣. τ_{≤k} G is K(π_k G, k) by card 96.
2. **k = 1 allows any π₁** (`postnikov₁`). For k ≥ 2, π_k G is abelian by the library's `π-comm`.
   For a connected H-space G, card 93 also gives π₁ abelian.
3. **G is a pointed type, not a Lie group.** The Lie structure is not used (card 88, item 1).
4. **The naturality argument that uses the map is not formalized.** P3 uses the map in Step 2 of
   Thm 3.5 applied to the k-fold suspension. At U(1) that argument is card 85.

**Sign-off:** ☒ approved — 2026-11-22
