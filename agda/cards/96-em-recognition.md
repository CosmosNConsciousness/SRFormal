# Card 96 — Eilenberg–MacLane recognition for every n

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** the theorem behind P1 eq. (halting), "𝐁^{k+1}E ≃ τ_{≤k+1} Π Ê_ω", for
k ≥ 1 and abelian E ("further ones require E abelian, so k ≥ 1 forces E abelian"). Stage 10
brief, item 1, milestone (b).

**Agda file:** `agda/SRFormal/EMRecognition.agda`

## Statement (plain language)

For n ≥ 1, a pointed, (n−1)-connected, n-truncated X with π_n X ≅ G is K(G, n). G is any group
when n = 1 (card 95), and abelian when n ≥ 2.

## Agda statements

```agda
-- G : AbGroup ℓ
F-raw : (n : ℕ) (X : Pointed ℓ) (ε : EM∙ G (suc n) ≃∙ Ω X) → Susp (EM-raw G (suc n)) → typ X
F : (n : ℕ) (X : Pointed ℓ) → isOfHLevel (4 + n) (typ X) → EM∙ G (suc n) ≃∙ Ω X
  → EM G (suc (suc n)) → typ X                           -- T.rec h (F-raw n X ε)
cong-F : cong (F n X h ε) (EM→ΩEM+1 (suc n) x) ≡ fst (fst ε) x
F-Ω : isEquiv {A = 0ₖ (suc (suc n)) ≡ 0ₖ (suc (suc n))} (cong (F n X h ε))
EM-recognition : (n : ℕ) (X : Pointed ℓ)
  → isConnected (2 + n) (typ X) → isOfHLevel (3 + n) (typ X)
  → GroupIso (πGr n X) (AbGroup→Group G)
  → EM∙ G (suc n) ≃∙ X                                   -- K(G, n+1) ≃∙ X
```

## Library results used

`Cubical.Homotopy.EilenbergMacLane.Base` (`EM`, `EM-raw`, `EM-raw→EM`, `ptEM-raw`),
`Cubical.Homotopy.EilenbergMacLane.Properties` (`EM→ΩEM+1`, `Iso-EM-ΩEM+1`, `isConnectedEM`,
`EM-elim`), `Cubical.Homotopy.Group.Base` (`GrIso-πΩ-π`), `Cubical.Homotopy.Connected`
(`isConnectedPath`), card 95.

## Differences from the paper

1. **A theorem of homotopy theory, proved here because the library lacks it** (card 95, item 1).
2. **Proof by induction on n, through the loop space.** ΩX is (n−2)-connected and (n−1)-truncated,
   with π_{n−1}(ΩX) ≅ π_n X ≅ G, so by induction K(G, n−1) ≃∙ ΩX. That equivalence ε is extended
   to a map K(G, n) = ∥Σ K(G, n−1)∥ → X sending the meridian at a to the loop ε(a). On loop
   spaces this map is ε composed with K(G, n−1) ≃ ΩK(G, n) (`cong-F`), so it is an equivalence on
   loops. Both types are connected, so it is an equivalence (card 95, item 2).
3. **Indexing.** `EM-recognition n` is the case K(G, n+1): connectivity `2 + n` means
   n-connected in the library's convention, and h-level `3 + n` means (n+1)-truncated.

**Sign-off:** ☒ approved — 2026-11-22
