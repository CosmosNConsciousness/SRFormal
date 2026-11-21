# Card 23 — The background field and the holonomy of the winding sectors

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.4, eq. (flat-connection-CN), (holonomy), (background-field); P2
Prop 6.12, first part (Hol(A(t)) = e^{iNt}). Stage 3 brief, item e.

**Lean file:** `SRFormal/U1/Gauge.lean`

Conventions for all U(1) cards (16–31): `N` is a natural number with `0 < N`, written
`[NeZero N]`. Vertices and edges are `Fin N`, with `+` and `−` taken mod N. Edge j runs from
vertex j to vertex j+1.

## Paper statement (plain language)

The winding-n flat connection is A⁽ⁿ⁾_j = (2πn/N)·i on every edge. Its holonomy is
Hol(A⁽ⁿ⁾) = exp(Σ_j A⁽ⁿ⁾_j) = e^{2πni} = 1. On the lifted interval j = 0, …, N, the background
field φ⁽ⁿ⁾_j = 2πnj/N has increments A⁽ⁿ⁾_j = i(φ_{j+1} − φ_j) and total φ_N − φ_0 = 2πn. More
generally, the harmonic connection A(t) = it·𝟙 has holonomy e^{iNt}.

## Lean statements

```lean
noncomputable def hol (a : Fin N → ℝ) : Circle := Circle.exp (∑ j, a j)     -- Hol(A) = e^{iΣa_j}
noncomputable def backgroundField (N : ℕ) (n : ℤ) (j : Fin (N + 1)) : ℝ := 2 * π * n * j / N

theorem hol_add (a b) : hol (a + b) = hol a * hol b
theorem hol_const (t : ℝ) : hol (const N t) = Circle.exp (N * t)             -- Hol(A(t)) = e^{iNt}
theorem hol_windingConn (n : ℤ) : hol (windingConn N n) = 1
theorem backgroundField_increment (n) (j : Fin N) :
    backgroundField N n j.succ - backgroundField N n j.castSucc = windingConn N n j
theorem backgroundField_last_sub_zero (n) :
    backgroundField N n (Fin.last N) - backgroundField N n 0 = 2 * π * n
```

## Differences from the paper

1. **U(1) is Mathlib's `Circle`**, the unit complex numbers, and `Circle.exp t = e^{it}`. So
   Hol(A) = exp(Σ_j A_j) with A = i·a is `Circle.exp (Σ_j a_j)`.
2. **The lift lives on `Fin (N+1)`.** Vertices 0, …, N of the interval, with edge j from
   `j.castSucc` to `j.succ`. No identification of the endpoints is made, which is the point of
   the lift.

**Sign-off:** ☐ approved ☐ changes requested
