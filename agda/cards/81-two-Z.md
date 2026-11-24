# Card 81 — The suspension identification of the two integer groups

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P1 Lem "Suspension identification of the two integer groups" (lem:two-Z).
Stage 8 brief, item 2.

**Agda files:** `agda/SRFormal/Suspension.agda`; `agda/SRFormal/Delooping.agda` for π₂(K(ℤ,2)) ≅ ℤ

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

π₀(Gau(P)) ≅ H̃¹(S¹; ℤ) ≅(Σ) H̃²(S²; ℤ) ≅ π₂(Π Ê_ω). The middle map is the suspension isomorphism
(ΣS¹ ≃ S²). The last one is the defining property of K(ℤ,2) together with eq. u1-shape.

## Agda statements

```agda
-- reduced cohomology, from the library's Eilenberg–Steenrod structure
susp-H̃ : AbGroupEquiv (coHomRedGroup 2 (S₊∙ 2)) (coHomRedGroup 1 (S₊∙ 1))
susp-H̃-natural : {A B : Pointed ℓ-zero} (f : A →∙ B)
  → fst (Hmap isCohomTheoryZ (pos 2) (suspFun (fst f) , refl)) ∘ invEq (… Suspension … B)
  ≡ invEq (… Suspension … A) ∘ fst (Hmap isCohomTheoryZ (pos 1) f)
-- unreduced cohomology in positive degree, where it computes
_* : (A → B) → coHom n B → coHom n A                       -- pullback
susp-iso : (A : Pointed ℓ-zero) → Iso (coHom 2 (Susp (typ A))) (coHom 1 (typ A))
Σ₁ : (A : Pointed ℓ-zero) → coHom 1 (typ A) → coHom 2 (Susp (typ A))
suspΩ : (A → coHomK 1) → Susp A → coHomK 2               -- north, south ↦ 0; merid a ↦ loop of f a
Σ₁-explicit : Σ₁ A ∣ f ∣₂ ≡ ∣ suspΩ f ∣₂
Σ₁-natural : (f : typ A → typ B) (c : coHom 1 (typ B))
  → (suspFun f)* (Σ₁ B c) ≡ Σ₁ A (f* c)                      -- naturality
χ₁ : GroupIso (coHomGr 1 (S₊ 1)) ℤGroup                    -- the charge
χ₂ : GroupIso (coHomGr 2 (S₊ 2)) ℤGroup
Σ≡suspAx⁻ : (c : coHom 1 (S₊ 1)) → Σ₁ (S₊∙ 1) c ≡ Iso.inv (fst (suspensionAx-Sn 0 0)) c
χ₂-def : (x) → Iso.fun (fst χ₂) x ≡ Iso.fun (fst χ₁) (Iso.fun (fst (suspensionAx-Sn 0 0)) x)
Σ-charge : (c : coHom 1 (S₊ 1)) → Iso.fun (fst χ₂) (Σ₁ (S₊∙ 1) c) ≡ Iso.fun (fst χ₁) c
Σ-GroupIso : GroupIso (coHomGr 1 (S₊ 1)) (coHomGr 2 (S₊ 2))
Σ-GroupIso-is-Σ : (c) → Iso.fun (fst Σ-GroupIso) c ≡ Σ₁ (S₊∙ 1) c
π₂K₂ : GroupIso (πGr 1 (coHomK-ptd 2)) ℤGroup             -- π₂(K(ℤ,2)) ≅ ℤ
H²S²≅π₂K₂ : GroupIso (coHomGr 2 (S₊ 2)) (πGr 1 (coHomK-ptd 2))
two-Z : GroupIso (coHomGr 1 (S₊ 1)) (πGr 1 (coHomK-ptd 2))
two-Z-charge : (c) → Iso.fun (fst π₂K₂) (Iso.fun (fst two-Z) c) ≡ Iso.fun (fst χ₁) c
```

## Library results used

- `Cubical.ZCohomology.EilenbergSteenrodZ`: `isCohomTheoryZ` (the suspension field and its
  naturality) and `suspFunCharac`.
- `Cubical.ZCohomology.Groups.Sn`: `H¹-S¹≅ℤ`, `Hⁿ-Sⁿ≅ℤ`, `suspensionAx-Sn`.
- `Cubical.Homotopy.Group.Base`: `πIso`, `GrIso-πΩ-π`, via card 83.

## Differences from the paper

1. **Two versions of the suspension isomorphism.**
   - The reduced one, with its naturality, is quoted from the library (`susp-H̃`,
     `susp-H̃-natural`). The library defines it by transport, so it does not compute.
   - The computing version is in unreduced cohomology, which agrees with reduced cohomology in
     positive degree. There Σ[f] = [suspΩ f], and its naturality (Σ₁-natural) is proved directly.
   - The library's own H²(S²) ≅ H¹(S¹) is shown to be the inverse of Σ (`Σ≡suspAx⁻`).
2. **"Σ sends n to n" is proved, not assumed.** `Σ-charge` says the composite
   ℤ ≅ H¹(S¹) →Σ H²(S²) ≅ ℤ is the identity, for the library's χ₁ and χ₂. χ₂ is `opaque`, and
   `χ₂-def` is the one lemma that unfolds it.
3. **π₂(Π Ê_ω) is π₂(K(ℤ,2)),** with the shape corner modelled by K(ℤ,2). The identification
   H²(S²) ≅ π₂(K(ℤ,2)) goes through ℤ (`H²S²≅π₂K₂`), not through the paper's
   [S², K(ℤ,2)]_* ≅ H̃²(S²) (the defining property of K(ℤ,2)). Both are isomorphisms with ℤ.
4. **Out of reach:**
   - π₀(Gau(P)) ≅ H̃¹(S¹), since Gau(P) is the smooth gauge group of a principal U(1)-bundle. The
     homotopy form at X = S¹ is card 82.
   - eq. u1-shape (Π Ê_ω ≃ Σ²Hℤ), which needs the shape modality (`docs/Roadmap.md`).

**Sign-off:** ☒ approved — 2026-11-22

## Re-based on ʃU(1) (Stage 13)

**Agda file:** `agda/SRFormal/Cohesion/Rebase.agda` (with `--cohesion`)

```agda
coHomK₂≃∙ʃBU1 : coHomK-ptd 2 ≃∙ ʃBU1∙          -- via K₂-models and card 108
π₂ʃBU1≅ℤ : GroupIso (πGr 1 ʃBU1∙) ℤGroup
two-Z-ʃ : GroupIso (coHomGr 1 (S₊ 1)) (πGr 1 ʃBU1∙)
two-Z-ʃ-charge : Iso.fun (fst π₂ʃBU1≅ℤ) (Iso.fun (fst two-Z-ʃ) c) ≡ Iso.fun (fst χ₁) c
```

- The shape corner is now ʃBU(1), shown to be K(ℤ,2) from the axioms (card 108), not a model.
  Σ still sends n to n.
- **Still restricted:** π₀(Gau(P)) ≅ H̃¹(S¹) needs the smooth gauge group; H²(S²) ≅ π₂ goes
  through ℤ; and ʃBU(1) is BU(1), not Π Ê_ω (card 108's restrictions).
- **Axioms used:** crisp Id-, truncation- and S¹-induction; the line R with characteristic 0; real cohesion in both directions (card 104). Kock–Lawvere is not used.

**Sign-off (re-base):** ☐ approved ☐ changes requested
