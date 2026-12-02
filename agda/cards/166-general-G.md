# Card 166 — The intrinsic cell for every crisp structure group G

**Status:** proved from the stated axioms of the cohesive layer. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. Class (a). Step 4 of the build order
(L-G).

**Paper reference:**
- P1 §2.3.1: "It is an equivalence precisely when $c_\omega$ is, that is, precisely when
  $\pi_1(G)=0$."
- P1 Rem rem:classifying-objects-status: "Every obstruction forces a promotion, and the
  specification respects this: a classifier that is not simply connected cannot enter with its
  intrinsic cell silent."
- P1 Rem rem:shape-corner-identification: "For $G$ a smooth group, the shape modality returns
  $\Pi\,\mathbf{B}G_{\mathrm{conn}}\simeq\mathbf{B}(\Pi G)$, which agrees with the discrete
  $\mathbf{B}^{k+1}E$ only when $\Pi G$ is itself an Eilenberg--MacLane space $K(E,k)$".

**Agda file:** `agda/SRFormal/Cohesion/GeneralG.agda`

## Agda statements

```agda
-- for crisp BG, b₀, conn : Conn BG;  G = b₀ ≡ b₀
cω : BG̃ → BG                                   -- card 165's cover at X = ʃBG, u = ∣_∣
intrinsic-cell≃π₂ : Conn (Ω ʃBG) → ((Y : Type) → ηInvertible cω (π* cω Y)) ≃ isContr π₂(ʃBG)
ʃG≃ΩʃBG : ʃ G ≃ Path (ʃ BG) ∣ b₀ ∣ ∣ b₀ ∣         -- [My] Lemma 2.4.1
intrinsic-cell≃π₁ : Conn (ʃ G) → ((Y : Type) → ηInvertible cω (π* cω Y)) ≃ isContr π₁ʃG
not-simply-connected→not-silent : Conn (ʃ G) → ¬ isContr π₁ʃG → ¬ (cell invertible)
shape-corner-only-when : EM∙ E (suc k) ≃∙ (ʃ BG , ∣ b₀ ∣) → ʃ G ≃ EM E k
Instances.u1-not-silent : ¬ (cell of BU(1)'s cover invertible)       -- π₂ʃBU(1) ≅ ℤ
Instances.R-silent : cell of BR's cover invertible                     -- ʃBR ≃ 1
manifold-cell≃π₁, S³-silent                                            -- card 167
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `intrinsic-cell≃π₁` | (a) | "precisely when π₁(G) = 0", π₁(G) being π₁(ʃG) (G connected: ʃG connected) |
| `not-simply-connected→not-silent` | (a) | Rem classifying-objects-status |
| `ʃG≃ΩʃBG`, `shape-corner-only-when` | (a) | Rem shape-corner-identification, with BG for BG_conn |
| `u1-not-silent`, `R-silent` | (a): instances | "The worked U(1) computation … is this cell"; Lem compactness (iii) / Principle boundary-realization: "A non-compact G that is simply connected generates no intrinsic obstruction" |

## Non-vacuity

Both directions are realized: U(1) is not silent (π₂ʃBU(1) ≅ π₂K(ℤ,2) ≅ ℤ, card 108), and the
additive line is silent (ʃBR contractible, card 108).

## Differences from the paper

1. **π₁(G) is π₁(ʃG)**, the internal form of the topological π₁. For closed manifolds the two are
   identified by the cited Layer 2 hypothesis (card 167). P1's π₁(G) means the topological one.
2. **BG for BG_conn** in Rem shape-corner-identification. At U(1) they have the same shape
   (card 111). For non-abelian G, BG_conn needs 𝔤-valued form classifiers, which are not stated.
3. **E ≅ Hom(π₁G, π₁G)** (§2.4.4) stays at U(1) (card 124).

**Sign-off:** ☒ approved — 2026-12-02
