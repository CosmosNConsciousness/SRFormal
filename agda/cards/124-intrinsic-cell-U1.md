# Card 124 — Phase (d), items 3 and 5 at U(1): the intrinsic cell, and the extracted E

**Status:** proved. The cell is not invertible, and E ≅ ℤ with the class of the shape unit
(P1's id_{π₁G}) going to 1 (Stage 16 review). Checked with `--cubical --safe --guardedness
--cohesion`. No postulates.

**Paper reference:** P1 §2.3.1, the intrinsic comparison: "It is an equivalence precisely when c_ω
is, that is, precisely when π₁(G)=0. The worked U(1) computation of §… is this cell, with c_ω the
exponential covering." P1 §2.4.4: "The LES returns the topological invariant of the obstruction as
a discrete group E"; "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G}
is the universal obstruction to lifting a G-bundle along ρ; for cyclic π₁(G) this group is π₁(G)".
CohesivePlan §8, items 3 and 5.

**Agda files:** `agda/SRFormal/Cohesion/ExtractE.agda`, `agda/SRFormal/EMMaps.agda` (no cohesion)

## Agda statements

```agda
K = ʃ BU          Kfam _ = K           σ = ∣_∣ : BU → K       -- test object ≃ K(ℤ,2), discrete
K-not-contr : ¬ isContr K
res-σ : res Bπ Kfam σ ≡ (λ _ → y₀)       -- the shape unit restricts to a constant on BR (ʃBR = ∗)
cell-not-invertible : ¬ invertibleAt Bπ Kfam                          -- π₁U(1) ≠ 0
E = ∥ fiber (cell Bπ Kfam) (λ _ → y₀) ∥₂                               -- π₀ hofib(Γη)
e₀ = ∣ const , refl ∣₂      e₁ = ∣ σ , res-σ ∣₂                         -- e₁ is P1's id_{π₁G}
E-nontrivial : ¬ (e₁ ≡ e₀)

-- Stage 16 review: E ≅ ℤ
fib≃ : fiber (cell Bπ Kfam) (λ _ → y₀) ≃ (ʃBU∙ →∙ ʃBU∙)     -- maps factor through ʃ; ʃBR = ∗
E≃ℤ : E ≃ ℤ
e₁↦1 : equivFun E≃ℤ e₁ ≡ pos 1

-- EMMaps (plain HoTT): pointed self-maps of K(ℤ,2)
EM₁→∙≅ : Iso ((EM₁ G , embase) →∙ B) (LoopHom G B gpd)  -- B a pointed 1-type; LoopHom = homs G → ΩB
K₂→∙K₂≅ℤ : Iso (EM∙ ℤ 2 →∙ EM∙ ℤ 2) ℤ
isSetK₂→∙K₂ : isSet (EM∙ ℤ 2 →∙ EM∙ ℤ 2)
id↦1 : Iso.fun K₂→∙K₂≅ℤ (idfun∙ (EM∙ ℤ 2)) ≡ pos 1
```

## How E ≅ ℤ is proved

1. The fibre of the cell over the constant map is Σ[f : BU(1) → K] (f ∘ Bπ ≡ const). Since ʃBR = ∗,
   a map BR → K is fixed by its value at the base point, so the condition is f(∗) ≡ y₀. Since K is
   discrete, f is a map out of ʃBU(1). The fibre is therefore the type of pointed maps
   ʃBU(1) →∙ ʃBU(1) (`fib≃`). Under this, the shape unit goes to the identity.
2. By card 108, ʃBU(1) ≃∙ K(ℤ,2), so the fibre is (K(ℤ,2) →∙ K(ℤ,2)), which is a set. Hence
   E = π₀(fibre) is the fibre itself.
3. `K₂→∙K₂≅ℤ` takes the following steps:
   - K(ℤ,2) = τ_{≤2}ΣK(ℤ,1), and the target is 2-truncated;
   - Σ ⊣ Ω;
   - ΩK(ℤ,2) ≃∙ K(ℤ,1);
   - pointed maps K(ℤ,1) →∙ K(ℤ,1) are homomorphisms ℤ → ΩK(ℤ,1) ≅ ℤ (`EM₁→∙≅`, for any group and
     pointed 1-type);
   - Hom(ℤ, ℤ) ≅ ℤ by evaluation at 1 (agda/cubical's `characGroupHomℤ`).

   The identity goes to 1 (`id↦1`).

This is P1's "E ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G)" at G = U(1), through the middle term's
pointed-maps form π₀(K(ℤ,2) →∙ K(ℤ,2)), with id_{π₁G} ↦ 1. The H² form (cohomology of K(ℤ,2)) is
not stated separately. For K(ℤ,2) the two are the same type up to π₀, since unpointed and pointed
classes agree into a connected homogeneous target, but that step is not formalized.

## What is not formalized

- **The H²(ΠBG; π₁G) form** of the middle term, as cohomology (see above).
- **E as a group.** E ≃ ℤ is a bijection taking id to 1. The group structure on E, which the LES
  would provide, is not stated.
- **The converse,** that the cell is invertible when π₁G = 0, is not stated for a general G.
- **The general-k computation** (relative Hurewicz and universal coefficients) stays a cited
  item (risk R7).

## Fidelity audit (Stage 16 review)

Classes:
- **(a) content:** proves something beyond unfolding definitions.
- **(b) specification:** defines the paper's object faithfully but proves nothing about it.
- **(c) restatement:** true by definition, or by a generic library fact.

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `K`, `Kfam`, `σ` | (b) | §2.4.4: "test object X_G" |
| `K-not-contr` | (a): π₁ of K(ℤ,1) is ℤ | (supporting) |
| `res-σ` | (a): uses ʃBR = ∗ (card 108) | (supporting) |
| `cell-not-invertible` | (a) | §2.3.1: "It is an equivalence precisely when c_ω is, that is, precisely when π₁(G)=0. The worked U(1) computation of §… is this cell, with c_ω the exponential covering." (the U(1) direction: π₁ ≠ 0, not invertible) |
| `E`, `e₀`, `e₁` | (b) | §2.4.4: "E = π₀ hofib(Γη_{X_G})"; "whose element id_{π₁G} …" |
| `E-nontrivial` | (a) | (implied by the next) |
| `E≃ℤ`, `e₁↦1` | (a) | §2.4.4: "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is the universal obstruction to lifting a G-bundle along ρ; for cyclic π₁(G) this group is π₁(G)" (at G = U(1); the H² form is not stated) |
| `EM₁→∙≅`, `K₂→∙K₂≅ℤ`, `id↦1` | (a) | (supporting; P1's "≅ Hom(π₁G, π₁G)") |

**Verdict:** **content.** P1 §2.3.1's intrinsic cell at U(1), and §2.4.4's E ≅ Hom(π₁G, π₁G)
with id ↦ 1, at U(1).

## Differences from the paper

1. **Γ is restriction of sections** (cards 121, 123). The test object is the discrete
   K = ʃBU(1), card 108's K(ℤ,2), as a constant family.
2. **The cover** is Bπ : BR → BU(1), with π : R → U(1) = R/ℤ (card 107). That is P1's "c_ω the
   exponential covering", for the U(1) of the layer.
3. **Axioms used:** those of card 108.

**Beyond U(1)** (Step 2 of 3 December): card 188 proves the general form, for every comparison
with ʃBG̃ 2-connected and ʃBG 1-connected; `U1-E≅π₂` and `U1-π₀hofib≅Hom` are its U(1) instance.

**Sign-off:** ☒ approved — 2026-11-26
