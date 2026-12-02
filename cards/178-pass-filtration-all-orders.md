# Card 178 — The pass filtration with brackets of every arity

**Status:** proved. Built with Lean 4 and Mathlib. No `sorry`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Step 10a (b). It completes cards 47 and 48. Those cards' rows
stay where they are: the tree expansion is still not formalized.

**Paper reference:** P2 Thm "The n-th pass contributes at filtration degree n" (thm:pass-filtration).
It reads: "where $\delta(x):=\sum_{k\geq2}\frac{\varkappa^{k-1}}{k!}\,\ell_{k}(x,\dots,x)$. Then
$\mathcal{O}_{n+1}-\mathcal{O}_{n} \in F^{\,n+1}$, and the $\varkappa^{n+1}$-coefficient of this
increment is built from $\ell_{2}$ alone."

**Lean file:** `SRFormal/HPL/AllOrders.lean`

## Lean statements

```lean
-- the κ^m-coefficient of κ^{k−1} ℓ_k(x, …, x): Σ_{t₁+…+t_k = m−(k−1)} ℓ_k(x_{t₁}, …, x_{t_k})
def kappaPow (k) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (x : ℕ → V) (m : ℕ) : V
def higherPart (ℓ : (k : ℕ) → MultilinearMap …) (c : ℕ → R) : (ℕ → V) → (ℕ → V)   -- Σ_{k≥3} c_k κ^{k−1} ℓ_k
theorem higherPart_raises2 : Raises2 (higherPart ℓ c)            -- card 48's estimates
def deltaAll ℓ₂ ℓ c x := (c 2 • cauchyKappa ℓ₂) x x + higherPart ℓ c x
def factWeights R [Algebra ℚ R] : ℕ → R := fun k => 1/k! ;  def deltaFact ℓ₂ ℓ := deltaAll ℓ₂ ℓ (factWeights R)
theorem PassChain.pass_increment_all_orders :
  O S (deltaAll ℓ₂ ℓ c) a (n+1) - O S (deltaAll ℓ₂ ℓ c) a n ∈ Fil R V (n+1)
theorem PassChain.ell2_alone_all_orders :
  (increment for deltaAll) - (increment for c₂ κ ℓ₂ alone) ∈ Fil R V (n+2)
theorem PassChain.pass_increment_fact [Algebra ℚ R] : … deltaFact …
```

## Proof

The κ^m-coefficient of κ^{k−1}ℓ_k(x, …, x) is a finite sum over the compositions of m − (k − 1)
into k parts (`Finset.Nat.antidiagonalTuple`). It vanishes for k > m + 1, so δ is well defined
coefficientwise. If x and y agree below M, every index t_j is at most m − (k − 1). So the
coefficients agree below M + k − 1 ≥ M + 2. These are card 48's estimates, and cards 47 and 48
then apply.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `higherPart`, `deltaAll`, `deltaFact` | (b) | "δ(x) := Σ_{k≥2} (κ^{k−1}/k!) ℓ_k(x, …, x)" |
| `pass_increment_all_orders`, `pass_increment_fact` | (a) | "O_{n+1} − O_n ∈ F^{n+1}" for this δ |
| `ell2_alone_all_orders` | (a) | "the κ^{n+1}-coefficient of this increment is built from ℓ₂ alone" |

**Non-vacuity.** The family ℓ is arbitrary: any multilinear maps of every arity, e.g. the
lattice master action's brackets (cards 140, 141). The estimates are proved, not assumed.

## Differences from the paper

1. **ℓ₂ is bilinear, ℓ_k (k ≥ 3) multilinear.** ℓ₂ enters through card 48's `cauchyKappa`. The
   ℓ_k are unconstrained: the L∞ relations are not needed for this theorem.
2. **"Built from ℓ₂ alone"** is formalized as before (card 48): the increment agrees modulo F^{n+2}
   with the increment of the chain for κℓ₂ alone. The tree expansion is not formalized.

**Sign-off:** ☒ approved — 2026-12-02
