# Card 155 — P1 Def "Mechanisms of Obstruction Generation"

**Status:** stated (definition), with one identification proved. Checked with `--cubical --safe
--guardedness`. No postulates, no axioms. Class (b) specification: a faithful definition is
recorded as specified (Stage 26 review, decision 1). Step 2 of the build order (L-T).

**Paper reference:** P1 Def def:mech-obs-gen: "For a map $q\colon D'\to D$ of classifying objects,
with $c_q\colon\mathcal{E}_{dSt}/D'\to\mathcal{E}_{dSt}/D$ the étale geometric morphism it induces,
the \emph{cell of} $q$ is the unit $\eta_q\colon\mathrm{id}\Longrightarrow(c_q)_{*}\,c_q^{*}$. On
sections at a datum $X$ of $\mathcal{E}_{dSt}/D$ it is the restriction map
$\Gamma_{/D}(X)\to\Gamma_{/D'}(q^{*}X)$, and it is invertible at $X$ exactly when every section of $X$
over $D'$ extends uniquely over $D$." Mechanism 1: "The resulting 2-cell, written $\etacov$, is the
cell of the universal cover, evaluated on $\pi_\omega^{*}$. Its class is computed from the classifying
object $A_\omega$ alone." Mechanism 2: "the cell of a map $q$ that compares the classifier of the data
the tower has accumulated with the classifier the product requires of them. … Three kinds occur in
this series: the base-point section $s$ …; a covering or an inclusion of a structure group that the
data carry …; and the quotient by a discrete group that acts on the data. A relational cell is
displayed by the accumulated data $X_1$ of $\mathcal{E}_{\omega_1}$ and $X_2$ of
$\mathcal{E}_{\omega_2}$ that it compares on the product, $\etarel_{X}\colon
\pi_{\mathbb{A}}^{*}X_2\Longrightarrow\pi_{\mathbb{S}}^{*}X_1$." Test objects: "$X_G:=\mathrm{Disc}\,
K(\pi_1(G),2)$"; the class "$[\eta]\in\pi_0(\mathrm{hofib}(\Gamma\eta_X))$".

**Agda file:** `agda/SRFormal/Cohesion/TowerMechanisms.agda` (on card 121's families and card 123's
`cell`)

## Agda statements

```agda
η q X : Hom/ X (Πq q (q* q X))          -- the unit of q* ⊣ Π_q: the transpose of id under q*⊣Π
ΓΠ q P : Γ/ (Πq q P) ≃ Γ/ P
η-on-sections : equivFun (ΓΠ (q* q X)) (λ d → η X d (σ d)) ≡ res q X σ
ηInvertible q X = (d : D) → isEquiv (η q X d)
obstruction-classes q X σ = ∥ fiber (cell q X) σ ∥₂          -- [η] ∈ π₀(hofib(Γη_X))
π* q Y = λ _ → Y ;  ηcov q Y = η q (π* q Y)                  -- whiskered by π_ω^*
Cmp X₁ X₂ (a₁ , a₂) = X₂ a₂ → X₁ a₁                          -- the object of comparisons
sections-are-comparisons : Γ/ (Cmp X₁ X₂) ≡ Hom/ (π𝔸* X₂) (π𝕊* X₁)
ηrel a₂ X₁ X₂ = cell (s a₂) (Cmp X₁ X₂)
data NodeMap = basepoint A₁ A₂ a₂ | covering BH BG i | quotient BΓ b F ;  nodeMap
testObject E = λ _ → EM E 2
```

## Fidelity audit

| Formal statement | Class | Paper sentence (P1 Def mech-obs-gen) |
|---|---|---|
| `η` | (b) | "the cell of q is the unit η_q : id ⇒ (c_q)_* c_q^*" (c_q^* = q*, (c_q)_* = Π_q, card 121) |
| `ΓΠ`, `η-on-sections` | (c): unfolding the unit and contracting the fibre | "On sections at a datum X of 𝓔_dSt/D it is the restriction map Γ_{/D}(X) → Γ_{/D′}(q^*X)" |
| `extends-uniquely` (card 123) | (c) | "and it is invertible at X exactly when every section of X over D′ extends uniquely over D" |
| `ηcov` | (b) | Mechanism 1: "the cell of the universal cover, evaluated on π_ω^*" |
| `Cmp`, `sections-are-comparisons`, `ηrel` | (b) | Mechanism 2: "η_rel_X : π_𝔸^* X₂ ⇒ π_𝕊^* X₁"; and after the definition, "For q = s the cell is read on the object of such comparisons: its sections over the product are the comparisons compatible with both symmetries, and its sections along s are the comparisons with the new symmetry forgotten." |
| `NodeMap`, `nodeMap` | (b) | "Three kinds occur in this series" |
| `obstruction-classes` | (b) | "[η] ∈ π₀(hofib(Γη_X))" |
| `testObject` | (b) | "X_G := Disc K(π₁(G), 2)" |

The content claims of the definition's surroundings are on cards 156 ("It is an equivalence
precisely when c_ω is") and 157 (Prop mu-eta).

## Non-vacuity

Both mechanisms produce non-invertible cells (card 157):
- `cover-not-invertible`: the intrinsic cell of 1 → S¹, the shape of the universal cover ℝ → U(1);
- `helix-not-invertible`: the relational cell of s : 1 → 1 × S¹ on the comparisons between the
  helix and constant ℤ.

Both also produce invertible ones: `passive-invertible`, and `equiv→η-invertible`.

## Differences from the paper

1. **Slices as families.** 𝓔_dSt/D is the type of families over D (card 121). The unit is a
   fibrewise map; "invertible at X" is `ηInvertible` (in the slice) or `invertibleAt` (on
   sections, card 123), as the sentence requires.
2. **Disc** in the test object is the cohesive layer's. Here the constant family of K(E, 2) is
   given. At U(1) the cell is read at the crisp discrete K(ℤ,2) (cards 124, 128).
3. **The quotient kind** is the map F(b) → Σ BΓ F of an action of Γ = ΩBΓ on F(b), the homotopy
   quotient.

**Sign-off:** ☒ approved — 2026-12-01
