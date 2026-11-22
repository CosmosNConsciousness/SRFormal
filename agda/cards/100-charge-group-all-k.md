# Card 100 — The charge group for every k: Φ_G is a group isomorphism

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm 4.6 (thm:charge-witness-general), proof: "both are isomorphisms of
groups, as is the identification of the charge with π_k(G), so Φ is one too." Stage 10 brief,
item 2. It completes card 92, which did k = 1.

**Agda file:** `agda/SRFormal/ChargeGroupAll.agda`

## Paper statement (plain language)

The charge [S^k, G] is a group under pointwise multiplication in G. Its identification with
π_k(G), and with it Φ_G : [S^k, G] ≅ π_{k+1}(K(E, k+1)), is a group isomorphism, for every k ≥ 1.

## Agda statements

```agda
conj-2loop : (R Y : typ ((Ω^ 2) A)) → conj R Y ≡ Y          -- Ω² is abelian
K : conj (cong₂ _∙_ a b ∙ sym (rUnit refl)) (cong₂ _∙_ u v) ≡ conj a u ∙ conj b v
-- G a connected H-space:
μ∙ fst∙ snd∙ : (G ×∙ G) →∙ G
Pμ : (m : ℕ) → (Ω^ (suc m)) (G ×∙ G) →∙ (Ω^ (suc m)) G     -- X ↦ Ω^k fst X ∙ Ω^k snd X
Ωμ : fst (Ω^→ (suc m) μ∙) X ≡ fst (Pμ m) X                  -- Eckmann–Hilton at level k
Ωμ∙ : Ω^→ (suc m) μ∙ ≡ Pμ m
nat : SphereMap→Ω (suc m) (h ∘∙ F) ≡ fst (Ω^→ (suc m) h) (SphereMap→Ω (suc m) F)
pair : (S₊∙ (suc m) →∙ G) → (S₊∙ (suc m) →∙ G) → (S₊∙ (suc m) →∙ (G ×∙ G))
pointwise : SphereMap→Ω (suc m) (μ∙ ∘∙ pair F F') ≡ SphereMap→Ω (suc m) F ∙ SphereMap→Ω (suc m) F'
_⋆_ : ∥ (S₊ (suc j) → typ G) ∥₂ → ∥ (S₊ (suc j) → typ G) ∥₂ → ∥ (S₊ (suc j) → typ G) ∥₂
χ : (j : ℕ) → Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc j) G)  -- card 88
χ-based : Iso.fun (χ j) ∣ fst F ∣₂ ≡ ∣ SphereMap→Ω (suc j) F ∣₂
χ-hom : Iso.fun (χ j) (_⋆_ x y) ≡ ·π j (Iso.fun (χ j) x) (Iso.fun (χ j) y)
chargeGr : (j : ℕ) → Group ℓ                               -- [S^k, G] with ⋆
chargeGr≅π : (j : ℕ) → GroupIso (chargeGr j) (πGr j G)
Φ-G-hom-all : Iso.fun (Φ-G G hG conn E j e) (_⋆_ x y) ≡ ·π (suc j) (Φ-G x) (Φ-G y)
Φ-G-grp : GroupIso (chargeGr j) (πGr (suc j) (EM∙ E (suc (suc j))))
Φ-G-grp-fun : Iso.fun (fst Φ-G-grp) x ≡ Iso.fun (Φ-G G hG conn E j e) x   -- refl
Φ-U1-grp : GroupIso (chargeGr (S₊∙ 1) S1-HSpace (Sn-connected 0) 0) (πGr 1 (EM∙ ℤAbGroup 2))
```

## Library results used

`Cubical.Homotopy.Loopspace` (`Ω^→`, `Ω→`, `EH`), `Cubical.Homotopy.Group.Base`
(`Ω^→≈post∘∙`, `IsoSphereMapΩ`, `π'Gr≅πGr`), `Cubical.Foundations.Pointed.Homogeneous`
(`→∙Homogeneous≡`, `isHomogeneousPath`), `Cubical.Algebra.Group.GroupPath`
(`InducedGroupFromPres·`), card 92 (`EH-H`, `conj`).

## Differences from the paper

1. **The route is the one in the brief, with S^k-maps ≅ Ω^k in place of the suspension.** A pair of
   based maps S^k → G is one map ⟨f, g⟩ : S^k → G × G, and the pointwise product is μ ∘ ⟨f, g⟩.
   The library's naturality of S^k-maps ≅ Ω^k (`Ω^→≈post∘∙`) turns μ ∘ ⟨f, g⟩ into Ω^k μ applied to
   the k-loop of ⟨f, g⟩. `Ωμ` shows Ω^k μ is the composite of the two components, by induction on
   k from card 92's Eckmann–Hilton (`EH-H`). The induction step is `K`, which needs
   lUnit refl ≡ rUnit refl up to a 2-loop. The library does not have that, and it is avoided
   with `conj-2loop`.
2. **G is a connected H-space, not a Lie group; X = S^k and P trivial** (card 88, items 1 and 4).
3. **The charge group is built from the bijection.** `chargeGr` puts the pointwise product on
   [S^k, G], with the unit and inverses carried over from π_k(G). The pointwise product is the
   paper's multiplication of gauge transformations.
4. **Upgrades cards 88 and 92.** Card 88's Φ_G is now a group isomorphism for every k
   (`Φ-G-grp-fun` is `refl`), not only at k = 1.

**Sign-off:** ☒ approved — 2026-11-22
