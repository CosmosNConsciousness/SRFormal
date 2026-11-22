# Card 88 — Charge-as-Witness, general stage, with G an H-space

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm "Charge-as-Witness, single-stage general case"
(thm:charge-witness-general): the charge [X, G] ≅ π_k(G), "the free and based homotopy sets
agreeing because G is a connected H-space", and Φ on it. Stage 8 review brief, item 3.

**Agda file:** `agda/SRFormal/ChargeWitnessHSpace.agda`

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

Let G be a connected Lie group with π_k(G) ≅ E, the base Π X ≃ S^k, and P trivial. Then the charge
is π₀(Gau(P)) = [X, G] ≅ π_k(G), with free and based homotopy sets agreeing because G is a
connected H-space. The semantic function Φ : π_k(G) ≅ E → π_{k+1}(K(E, k+1)) is a group
isomorphism.

## Agda statements

```agda
-- G : Pointed ℓ with hG : HSpace G and conn : (x : typ G) → ∥ pt G ≡ x ∥₁
leftInv : LeftInvHSpace hG              -- a connected H-space is left-invertible
rebase : (typ A → typ G) → A →∙ G       -- x ↦ μ⁻¹ (f a₀) (f x)
free≅based : (A : Pointed ℓ') → Iso ∥ A →∙ G ∥₂ ∥ (typ A → typ G) ∥₂   -- free = based
charge≅π : (j : ℕ) → Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc j) G)      -- [S^k, G] ≅ π_k(G), k = j+1
-- given E : AbGroup ℓ and e : GroupIso (πGr j G) (AbGroup→Group E)  (π_k(G) ≅ E):
Φ-G : Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc (suc j)) (EM∙ E (suc (suc j))))
Φ-G-hom : GroupIso (πGr j G) (πGr (suc j) (EM∙ E (suc (suc j))))      -- the group part
-- the U(1) check: G = S¹ (library S1-HSpace), k = 1, E = ℤ
Φ-U1 : Iso ∥ (S₊ 1 → S₊ 1) ∥₂ (π 2 (EM∙ ℤAbGroup 2))
```

## Library results used

- `Cubical.Homotopy.HSpace`: `HSpace`, `LeftInvHSpace`, `μ⁻¹`, `μ⁻¹ₗ`, `μ⁻¹ᵣ`, and `→∙HSpace≡`
  (based maps into a homogeneous type are equal when their underlying maps are).
- `Cubical.Homotopy.Group.Base`: `π'Gr≅πGr`.
- `Cubical.Homotopy.Group.PinSn`: `πₙSⁿ≅ℤ`.
- Card 83 (`πEM`).

## Differences from the paper

1. **G is a connected H-space, not a Lie group.** "Connected" here is 0-connected:
   ∥ pt ≡ x ∥₁ for all x. That is what the free = based argument uses. The (k−1)-connectedness of
   G and the Lie structure are not used. A connected H-space is left-invertible, since being an
   equivalence is a proposition and μ(pt) ≃ id, so it is homogeneous. This is proved here.
2. **π_k(G) ≅ E is a hypothesis** (`e`), as in the paper. Card 93 removes it by taking
   E := π_k(G), which is abelian for a connected H-space. The map G → K(E, k) that the Postnikov
   stage supplies is not constructed.
3. **Φ_G is a bijection; its π_k(G) part is a group isomorphism.** At k = 1, card 92 shows that
   the charge identification is a group isomorphism for the pointwise product, and hence so is Φ_G. [S^k, G] is not given the
   pointwise group structure of the H-space. Showing that it matches the π_k group law
   (Eckmann–Hilton) is not done. The isomorphism from π_k(G) on (`Φ-G-hom`) is a group
   isomorphism.
4. **X = S^k and P trivial.** The base is the sphere itself and the charge is [S^k, G]. The
   smooth gauge group Gau(P) and Π X ≃ S^k for a general X are out of reach (`docs/Roadmap.md`).
5. **The U(1) check** (`Φ-U1`) applies the theorem to S¹ with its H-space structure. It recovers
   [S¹, S¹] ≅ π₂(K(ℤ,2)), the content of cards 82 and 86.

**Sign-off:** ☒ approved — 2026-11-22
