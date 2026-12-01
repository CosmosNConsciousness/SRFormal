# Card 158 — The tower of P1 §2, stated internally

**Status:** stated (definitions). Two small lemmas are proved: indices concatenate, and base change
is strictly functorial. Checked with `--cubical --safe --guardedness`. No postulates. Class (b)
specification, recorded as specified (Stage 26 review, decision 1). This card gives internal
forms to the Lean rows of cards 10–14. Those rows used slices of a 1-category V (gap M). Step 2
of the build order (L-T).

**Paper reference:**
- P1 §2.1: "a tower chooses at each step one such map $\mathbb{D}\to A$, into a classifying object
  $A$ of the base topos …, the classifier in force at that step. … A run of consecutive passes has
  as its \emph{index} $\omega$ the word of the classifiers that enter during it, and a run
  $\omega_1$ followed by a run $\omega_2$ has the concatenated index $\omega_1\otimes\omega_2$. We
  write $A_\omega$ for the product of the classifiers of $\omega$ …; the classifier in force at
  pass $n$ is $A_\omega$ for the run of the first $n$ passes, and the empty word gives the base."
- P1 eq. (laxator): "The comparison is an equivalence … the projection onto the classifier reached
  is the tower map".
- P1 §2.2: "these morphisms form a tower of slice $\infty$-toposes over the discrete causal index";
  "Successive levels form a type telescope over $\mathcal{E}_{dSt}$:
  $\mathcal{E}_{\omega_{n+1}}\simeq\mathcal{E}_{\omega_n}/A'$".
- P1 Rem 2.1.1 (rem:classifying-objects-status): "Every obstruction forces a promotion, and the
  specification respects this … A classifier may also enter silently, its cells equivalences on
  the data reached."

**Agda file:** `agda/SRFormal/Cohesion/TowerInternal.agda` (on card 121)

## Agda statements

```agda
run k n : List Type             -- classifiers entering at passes k+1, …, k+n (`entry : ℕ → Maybe Type`)
run-concat : run k (n + m) ≡ run k n ++ run (k + n) m
inForce n = A[ run 0 n ] ;  inForce-base : inForce 0 ≡ Unit
μrun k n m : (A[ run k n ] × A[ run (k + n) m ]) ≃ A[ run k (n + m) ]
towerMap n m : inForce (n + m) → inForce n               -- projection onto the classifier reached
record Tower Disk : entry, input : (n : ℕ) → Disk → inForce n
pullback-id : q* (idfun D) X ≡ X ;  pullback-comp : q* r (q* q X) ≡ q* (q ∘ r) X
sliceΣ q (X , f) = X , q ∘ f ;  sliceΣ-comp : sliceΣ q (sliceΣ r Z) ≡ sliceΣ (q ∘ r) Z
iterated-slice : Fam (Σ A A′) ≃ ((a : A) → Fam (A′ a))          -- card 121's telescope
record TowerObstructions Disk : tower, node, datum, forces
  obstructs n = ¬ invertibleAt (nodeMap (node n)) (datum n)
  promotes n = Σ[ A ∈ Type ] entry (suc n) ≡ just A
```

## Fidelity audit

| Formal statement | Class | Paper sentence | Lean row it gives an internal form to |
|---|---|---|---|
| `Tower` (`input` typed in `inForce n`) | (b) | "a tower chooses at each step one such map 𝔻 → A, into … the classifier in force at that step" | §2.1 the input (card 10); §2.1 each step lands in the classifier active (card 12): here a typing, not chosen data |
| `run`, `run-concat` | (b), (c) | "a run ω₁ followed by a run ω₂ has the concatenated index ω₁ ⊗ ω₂" | §2.1 runs and indices (card 11) |
| `inForce`, `inForce-base` | (b) | "the classifier in force at pass n is A_ω for the run of the first n passes, and the empty word gives the base" | card 12 |
| `μrun` | (c): card 121's μ, transported along `run-concat` | eq. (laxator) "The comparison is an equivalence" | eq. (laxator), Def 2.4 (card 12): an equivalence of types, not an isomorphism in a 1-category |
| `towerMap` | (b) | "the projection onto the classifier reached is the tower map" | §2.4.3 tower map (card 13) |
| `pullback-id`, `pullback-comp`, `sliceΣ-comp` | (c): definitional | "these morphisms form a tower of slice ∞-toposes" | §2.2 tower of slices (card 14): coherence for pullback, missing in Lean, holds on the nose |
| `iterated-slice` | (c) | "𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′" | §2.4.3 iterated slice (card 14) |
| `TowerObstructions` (`obstructs` computed, `forces`) | (b) | Rem 2.1.1: "Every obstruction forces a promotion … A classifier may also enter silently" | Rem 2.1.1, §2.4.3 (card 12, `Valid`): the obstruction is no longer an arbitrary predicate but the failure of a cell |

## Non-vacuity

`Example.example` is a tower with S¹ entering at pass 1. At pass 0 the node's cell is the relational
cell between the helix and constant ℤ, so the obstruction is present (`obstructed`, from
`helix-not-invertible`, card 157), and `forces 0` names the entering classifier. At later passes
the cells are invertible (`passive-invertible`), so `forces` is vacuous there. The inputs are
typed in the classifier in force (`point`).

## Differences from the paper

1. **Slices as families** (card 121). The tower of slice ∞-toposes is the sequence of types
   `inForce n` with `towerMap`, and the slice over each is `Fam`.
2. **`entry : ℕ → Maybe Type`.** A pass either adds a classifier to the word or adds nothing;
   `inForce` is the product over the word.
3. **The tower-map composition laws** (Lean `towerMap_comp`) are not restated here. They hold in
   the Lean (card 13) for the same products.

**Sign-off:** ☒ approved — 2026-12-01
