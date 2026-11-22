# Card 92 — The charge group at k = 1: Φ_G is a group isomorphism

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm "Charge-as-Witness, single-stage general case"
(thm:charge-witness-general), proof: "both are isomorphisms of groups, as is the identification of
the charge with π_k(G), so Φ is one too." Stage 9 brief, item 4. Upgrades card 88.

**Agda file:** `agda/SRFormal/ChargeGroup.agda`

## Paper statement (plain language)

The charge [X, G] = π₀(Gau(P)) is a group under pointwise multiplication in G. Its identification
with π_k(G), and with it Φ, is a group isomorphism.

## Agda statements

```agda
conj : x ≡ y → x ≡ x → y ≡ y                                  -- conj Q l = sym Q ∙∙ l ∙∙ Q
conj-∙ : conj Q (X ∙ Y) ≡ conj Q X ∙ conj Q Y
conj-natural : (H : ∀ a → f a ≡ a) → conj (H x) (cong f p) ≡ p
-- G a connected H-space:
EH-H : (a b : e₀ ≡ e₀) → conj (μₗ e₀) (cong₂ μ a b) ≡ a ∙ b     -- Eckmann–Hilton for H-spaces
_⋆_ : ∥ (S¹ → typ G) ∥₂ → ∥ (S¹ → typ G) ∥₂ → ∥ (S¹ → typ G) ∥₂   -- pointwise product on [S¹, G]
χ : Iso ∥ (S¹ → typ G) ∥₂ (π 1 G)                            -- card 88 at k = 1
χ-based : Iso.fun χ ∣ f ∣₂ ≡ ∣ conj p (cong f loop) ∣₂          -- for f with p : f base ≡ e₀
χ-hom : Iso.fun χ (_⋆_ x y) ≡ ·π 0 (Iso.fun χ x) (Iso.fun χ y)  -- a group homomorphism
Φ-G-hom₁ : Iso.fun (Φ-G … E 0 e) (_⋆_ x y) ≡ ·π 1 (Φ-G x) (Φ-G y)
```

## Library results used

`Cubical.Homotopy.HSpace`, `Cubical.Homotopy.Group.Base` (`π'Gr≅πGr`, `IsoSphereMapΩ`,
`Ω→SphereMap`), `Cubical.Foundations.GroupoidLaws` (`cong₂Funct`), `Cubical.Foundations.Path`
(`PathP≡doubleCompPathˡ`).

## Differences from the paper

1. **k = 1 only here**: the one-dimensional causal base, where the series evaluates its
   foundational levels. Card 100 (Stage 10) does every k. There the pointwise product of maps
   S^k → G is matched with the π_k group law through k-fold loops, so Φ_G is a group isomorphism
   for every k.
2. **The group law on [S¹, G] is the pointwise H-space product.** This is the paper's
   multiplication of gauge transformations, with G an H-space in place of a Lie group (card 88).
3. **Eckmann–Hilton for H-spaces** (`EH-H`) is proved here; the library has it only for iterated
   loop spaces.

**Sign-off:** ☒ approved — 2026-11-22
