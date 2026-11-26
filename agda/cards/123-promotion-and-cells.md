# Card 123 — Phase (d), items 4 and 3: promotion, and obstruction cells as failures of base change

**Status:** specified (Stage 16 audit: the paper sentences are matched by classes (b) and (c); the
one content statement is generic). Checked with `--cubical --safe --guardedness`. No postulates,
no axioms. The U(1) instance of the intrinsic cell is card 124.

**Paper reference:** P1 Def minimal-resolving: "The minimal resolving classifier of the pair
(ω₁,ω₂) is the product A_{ω₁} × A_{ω₂} … The promotion datum is the relational obstruction …: the
homotopy fiber of the relational cell at the data the tower has accumulated, an object of
𝓔_dSt." "When the accumulated data extend over the product, the promotion datum is trivial". P1
§2.3.1: "η_q : id ⇒ (c_q)_* c_q^*. On sections at a datum X of 𝓔_dSt/D it is the restriction map
Γ_{/D}(X) → Γ_{/D′}(q^*X), and it is invertible at X exactly when every section of X over D′
extends uniquely over D." Rem classifying-objects-status: "Every obstruction forces a promotion,
and the specification respects this". CohesivePlan §8, items 3 and 4.

**Agda file:** `agda/SRFormal/Cohesion/TowerCells.agda`

## Agda statements

```agda
cell q X = res q X : Γ/ X → Γ/ (q* q X)            invertibleAt q X = isEquiv (cell q X)
extends-uniquely : invertibleAt q X ≃ ((s' : Γ/ (q* q X)) → isContr (fiber (cell q X) s'))
equiv→cell-invertible : (e : D' ≃ D) → invertibleAt (equivFun e) X
cell-invertible-all→equiv : ((X : Fam D) → invertibleAt q X) → isEquiv q      -- Yoneda
product-universal : ((C → A₁) × (C → A₂)) ≃ (C → A₁ × A₂)       -- minimal resolving classifier
s a = a , a₂                                                      -- the base-point section
promotion-datum X σ = fiber (cell s X) σ
datum-trivial : ((σ : _) → isContr (promotion-datum X σ)) ≃ invertibleAt s X
record TowerSpec Disk : letter, promotes, inForce, input, obstructs, forces
```

## Fidelity audit (Stage 16 review)

Classes:
- **(a) content:** proves something beyond unfolding definitions.
- **(b) specification:** defines the paper's object faithfully but proves nothing about it.
- **(c) restatement:** true by definition, or by a generic library fact.

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `cell`, `invertibleAt` | (b) | §2.3.1: "On sections at a datum X of 𝓔_dSt/D it is the restriction map Γ_{/D}(X) → Γ_{/D′}(q^*X)" |
| `extends-uniquely` | (c): cubical's definition of isEquiv (contractible fibres) | §2.3.1: "and it is invertible at X exactly when every section of X over D′ extends uniquely over D." |
| `equiv→cell-invertible` | (c): univalence (EquivJ) | (the converse half of the next line) |
| `cell-invertible-all→equiv` | (a), but generic: the Yoneda argument | §2.3.1, the intrinsic cell: "It is an equivalence precisely when c_ω is". Here the cell is invertible at **every** family X; P1 speaks of one cell, at its test object. The U(1) case of P1's sentence is card 124. |
| `product-universal` | (c): universal property of × | Def minimal-resolving: "The minimal resolving classifier of the pair (ω₁,ω₂) is the product A_{ω₁} × A_{ω₂}" |
| `s`, `promotion-datum` | (b) | Def minimal-resolving: "The promotion datum is the relational obstruction …: the homotopy fiber of the relational cell at the data the tower has accumulated, an object of 𝓔_dSt." |
| `datum-trivial` | (c): `extends-uniquely`, inverted | "When the accumulated data extend over the product, the promotion datum is trivial" |
| `TowerSpec` (field `forces`) | (b) | Rem classifying-objects-status: "Every obstruction forces a promotion, and the specification respects this" |

**Verdict:** the paper sentences of this card are matched by (b) and (c) only. The one (a), the
Yoneda statement, is generic and does not prove P1's sentence about a particular cell. The card is
a **specification**.

## Differences from the paper

1. **The cell is its components.** P1's η_q is a 2-cell between functors of ∞-toposes (a mate).
   Internally only its components at families are visible, the restriction maps, which is the
   form P1 uses ("On sections at a datum X …").
2. **"Exactly when every section extends uniquely"** is `extends-uniquely`, an equivalence of
   propositions.
3. **"Every obstruction forces a promotion"** is a rule of the model, so it is a field (`forces`)
   of `TowerSpec`, not a theorem. "Silent" promotions ([P5] §4) are not in P1–P3.
4. **The relational cell** is the cell of s : A₁ → A₁ × A₂, read on families over the product.
   The other two kinds P1 lists (coverings, quotients by a discrete group) are instances of `cell`
   at other q.

**Sign-off:** ☐ approved ☐ changes requested
(Not ticked: the Stage 16 audit classes this card as a specification; see the audit section.)
