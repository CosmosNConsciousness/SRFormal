# Card 95 — Eilenberg–MacLane recognition at n = 1

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** the theorem behind P1 eq. (halting), "𝐁^{k+1}E ≃ τ_{≤k+1} Π Ê_ω", at k = 0,
which P1 allows for any group: "The first delooping exists for any group E". It is also behind
P3 Thm 4.6, "the map G → K(E, k) that the Postnikov stage supplies". Stage 10 brief, item 1,
milestone (a).

**Agda file:** `agda/SRFormal/EMRecognition.agda`

## Statement (plain language)

A pointed, connected 1-type X with π₁ X ≅ G is K(G, 1). The group G may be non-abelian.

## Agda statements

```agda
Conn : Type ℓ → Type ℓ                                   -- (x y : A) → ∥ x ≡ y ∥₁
isConnected→Conn : (n : ℕ) → isConnected (2 + n) A → Conn A
connected-ΩEquiv→Equiv : isEquiv f                       -- f : A → B, A, B connected,
                                                         -- cong f an equivalence on a₀ ≡ a₀
-- G : Group ℓ, X : Pointed ℓ, conn : isConnected 2 (typ X), gpd : isGroupoid (typ X),
-- e : GroupIso (πGr 0 X) G
φ : fst G → pt X ≡ pt X
φ-hom : φ (g G.· h) ≡ φ g ∙ φ h
φ-isEquiv : isEquiv φ
recog₁ : EM₁ G → typ X                                   -- EM₁.rec' G gpd (pt X) φ φ-hom
EM₁-recognition : (EM₁ G , embase) ≃∙ X
```

## Library results used

`Cubical.HITs.EilenbergMacLane1` (`EM₁.rec'`, `emloop`), `Cubical.Homotopy.EilenbergMacLane.Properties`
(`ΩEM₁Iso`), `Cubical.Homotopy.WhiteheadsLemma` (`congEquiv→Equiv`), `Cubical.Homotopy.Connected`
(`isConnectedSubtr`), `Cubical.HITs.Truncation` (`PathIdTruncIso`, `propTruncTrunc1Iso`).

## Differences from the paper

1. **This is a theorem of homotopy theory, not a paper statement.** The paper cites it as standard.
   It is proved here because agda/cubical v0.9 does not have it (card 93, item 2). It is the
   recognition half of the halting condition (card 97).
2. **The proof avoids Whitehead's theorem for π_n.** A map of connected types is an equivalence
   when it is one on the loop space at the base point (`connected-ΩEquiv→Equiv`). The map
   EM₁ G → X sends `emloop g` to the loop representing g, so on loops it is the inverse of
   ΩEM₁ ≅ G followed by e.
3. **G is any group.** This is the k = 0 case of P1 eq. (halting) for non-abelian E (card 89).

**Sign-off:** ☒ approved — 2026-11-22
