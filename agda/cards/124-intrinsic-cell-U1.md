# Card 124 — Phase (d), items 3 and 5 at U(1): the intrinsic cell, and the extracted E

**Status:** proved, partly. The cell's non-invertibility and the non-triviality of E are proved.
**E ≅ ℤ is not proved** (see the last section). Checked with
`--cubical --safe --guardedness --cohesion`. No postulates.

**Paper reference:** P1 §2.3.1, the intrinsic comparison: "It is an equivalence precisely when c_ω
is, that is, precisely when π₁(G)=0. The worked U(1) computation of §… is this cell, with c_ω the
exponential covering." P1 §2.4.4: "The LES returns the topological invariant of the obstruction as
a discrete group E"; "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G}
is the universal obstruction to lifting a G-bundle along ρ; for cyclic π₁(G) this group is π₁(G)".
CohesivePlan §8, items 3 and 5.

**Agda file:** `agda/SRFormal/Cohesion/ExtractE.agda`

## Agda statements

```agda
K = ʃ BU          Kfam _ = K           σ = ∣_∣ : BU → K       -- test object ≃ K(ℤ,2), discrete
K-not-contr : ¬ isContr K
res-σ : res Bπ Kfam σ ≡ (λ _ → y₀)       -- the shape unit restricts to a constant on BR (ʃBR = ∗)
cell-not-invertible : ¬ invertibleAt Bπ Kfam                          -- π₁U(1) ≠ 0
E = ∥ fiber (cell Bπ Kfam) (λ _ → y₀) ∥₂                               -- π₀ hofib(Γη)
e₀ = ∣ const , refl ∣₂      e₁ = ∣ σ , res-σ ∣₂                         -- e₁ is P1's id_{π₁G}
E-nontrivial : ¬ (e₁ ≡ e₀)
```

## What is not formalized

- **E ≅ ℤ = Hom(π₁U(1), π₁U(1)).** The fibre is the pointed self-maps of K(ℤ,2), so this needs
  π₀(K(ℤ,2) →∙ K(ℤ,2)) ≅ Hom(ℤ, ℤ). agda/cubical v0.9 has no classification of maps between
  Eilenberg–MacLane spaces. A route: suspension–loop to K(ℤ,1) →∙ K(ℤ,1), then π₁ on EM₁. The
  estimate is 2–3 days.
- **The converse,** that the cell is invertible when π₁G = 0, is not stated for a general G.
- **The general-k computation** (relative Hurewicz and universal coefficients) stays a cited
  item (risk R7).

## Differences from the paper

1. **Γ is restriction of sections** (cards 121, 123). The test object is the discrete
   K = ʃBU(1), card 108's K(ℤ,2), as a constant family.
2. **The cover** is Bπ : BR → BU(1), with π : R → U(1) = R/ℤ (card 107). That is P1's "c_ω the
   exponential covering", for the U(1) of the layer.
3. **Axioms used:** those of card 108.

**Sign-off:** ☐ approved ☐ changes requested
