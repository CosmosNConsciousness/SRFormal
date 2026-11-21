# Card 16 — The pass graph C_N, its incidence matrix and its Laplacians

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.3, eq. (incidence-CN), (LCN), (LCN-explicit); P2 §6.2 (Δ₁ = d dᵀ).
Stage 3 brief, item a.

**Lean file:** `SRFormal/U1/PassGraph.lean`

Conventions for all U(1) cards (16–31): `N` is a natural number with `0 < N`, written
`[NeZero N]`. Vertices and edges are `Fin N`, with `+` and `−` taken mod N. Edge j runs from
vertex j to vertex j+1.

## Paper statement (plain language)

The signed incidence matrix d of C_N has rows indexed by edges and columns by vertices. Its
entry is +1 when k = j+1 mod N, −1 when k = j, and 0 otherwise, so (dφ)_j = φ_{j+1} − φ_j. The
graph Laplacian is Δ₀ = dᵀd = 2I − Adj, and explicitly (Δ₀φ)_j = 2φ_j − φ_{j−1} − φ_{j+1}. On
1-cochains, Δ₁ = d dᵀ.

## Lean statements

```lean
variable (N : ℕ) [NeZero N] (R : Type*) [CommRing R]

def incidence : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k => (if k = j + 1 then 1 else 0) - (if k = j then 1 else 0)
def adjacency : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k => (if k = j + 1 then 1 else 0) + (if k = j - 1 then 1 else 0)
def lap0 := (incidence N R)ᵀ * incidence N R
def lap1 := incidence N R * (incidence N R)ᵀ

theorem incidence_apply_of_two_le (hN : 2 ≤ N) (j k : Fin N) :
    incidence N R j k = if k = j + 1 then 1 else if k = j then -1 else 0
theorem incidence_mulVec (φ) : incidence N R *ᵥ φ = fun j => φ (j + 1) - φ j
theorem incidence_transpose_mulVec (ψ) : (incidence N R)ᵀ *ᵥ ψ = fun k => ψ (k - 1) - ψ k
theorem lap0_mulVec (φ) : lap0 N R *ᵥ φ = fun j => 2 * φ j - φ (j - 1) - φ (j + 1)
theorem lap0_eq_two_sub_adjacency : lap0 N R = 2 • 1 - adjacency N R
theorem lap1_mulVec (ψ) : lap1 N R *ᵥ ψ = fun j => 2 * ψ j - ψ (j - 1) - ψ (j + 1)
theorem lap1_eq_lap0 : lap1 N R = lap0 N R
```

## Differences from the paper

1. **The incidence matrix is defined as a difference, [k = j+1] − [k = j].** For N ≥ 2 this
   is exactly the case form of eq. (incidence-CN) (`incidence_apply_of_two_le`). For N = 1 the
   paper's cases overlap: k = j+1 and k = j are the same vertex, so the entry would be both +1
   and −1. The difference form gives 0 there, which is what (dφ)_j = φ_{j+1} − φ_j requires.
2. **Any commutative ring.** The paper works over ℝ. These identities hold over every
   commutative ring, which is used later to take R = ℂ for the spectrum.
3. **The adjacency matrix is a sum of indicators.** For N = 2 the two neighbours of a vertex
   coincide, and Adj has entry 2 there (C₂ has a double edge). The identity Δ₀ = 2I − Adj holds
   for every N ≥ 1 with this definition.
4. **An extra fact.** On C_N, Δ₁ and Δ₀ have the same matrix (`lap1_eq_lap0`). The paper does
   not state this, and nothing later depends on it.

**Sign-off:** ☐ approved ☐ changes requested
