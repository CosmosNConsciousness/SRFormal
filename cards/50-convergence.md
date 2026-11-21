# Card 50 — Convergence of the intra-node chain (= P1 Prop 2.5)

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.7, Prop "Convergence of the intra-node chain" (prop:convergence) and
Rem "Convergence of the chain" (rem:no-termination); P1 Prop 2.5 (prop:convergence), which restates
it. Stage 5 brief, item e.

**Lean file:** `SRFormal/HPL/PassChain.lean`

Setting for cards 46–52: `V⟦κ⟧` is modelled as sequences `ℕ → V` (the m-th term is the
κ^m-coefficient), `F^m` (`Fil R V m`) is the sequences whose coefficients below m vanish. The
SDR S lives on such sequence modules (for instance `SDR.ext`, the κ-linear extension of an SDR
on V), and its homotopy K preserves F (`RaisesBy S.K 0`).

## Paper statement (plain language)

(i) Every κ-coefficient of every pass is a finite sum. (ii) O_{n+1} − O_n ∈ F^{n+1}, so {O_n} is
Cauchy. (iii) {O_n} converges in the completion to the unique solution O_∞ = T_a(O_∞).
(iv) O_∞ ≠ O_n for every n exactly when infinitely many increments are non-zero, and the chain is
constant when δ = 0. (v) p(O_∞) = a and O_∞ − i(a) ∈ im K (and the same for every O_n). In the
linear case the stages are the partial sums of i_δ.

## Lean statements

```lean
theorem coeff_stable (m n) (h : m ≤ n) : O S δ a n m = O S δ a m m            -- (i)
theorem cauchy (m n k) (hn : m ≤ n) (hk : m ≤ k) : O n - O k ∈ Fil R V m       -- (ii)
def Olim (S δ a) : ℕ → V := fun m => O S δ a m m                                 -- O_∞
theorem tendsto (n) : Olim S δ a - O S δ a n ∈ Fil R V n                         -- (iii)
theorem Olim_fixed : T S δ a (Olim S δ a) = Olim S δ a
theorem fixed_unique (x y) (hx : T x = x) (hy : T y = y) : x = y
theorem nonattainment :                                                           -- (iv)
    (∀ n, Olim S δ a ≠ O S δ a n) ↔ ∀ N, ∃ n ≥ N, O S δ a (n+1) ≠ O S δ a n
theorem constant_of_zero (hz : ∀ x, δ x = 0) (n) : O S δ a n = O S δ a 0
theorem Olim_gauge_fixed : S.p (Olim S δ a) = a ∧ Olim S δ a - S.i a ∈ range S.K   -- (v)
theorem O_gauge_fixed (n) : S.p (O S δ a n) = a ∧ O S δ a n - S.i a ∈ range S.K
theorem iLin_tendsto_iδ (hK hδ sq b) :                                            -- linear case
    let iδ := (filteredPerturbation S hK δ hδ sq).iδ
    (iδ b = S.i b - S.K (δ (iδ b))) ∧ ∀ n, iδ b - iLin S δ n b ∈ Fil R V n
```

## Differences from the paper

1. **(i) is stated as coefficient stabilization**, as the brief asks: the κ^m-coefficient of O_n is
   the same for all n ≥ m. So each coefficient is determined after m passes, a finite computation.
2. **Convergence is κ-adic.** "O_n → O_∞" is stated as O_∞ − O_n ∈ F^n. The completion is the
   sequence space itself, and O_∞ is defined coefficientwise by its stable coefficients.
3. **P1 Prop 2.5** is the same statement, with L^κ for A^κ. Its parts (i)–(iv) are the theorems
   above. P1 Prop 2.5 has no part (v).
4. **The tree-formula reading** of (v) (O_∞ − i(a) is the tree expansion of the transferred
   inclusion) is not formalized. In the linear case, the limit is shown to be i_δ(a), the HPL
   inclusion (`iLin_tendsto_iδ`, card 52).
5. **Rem no-termination**: the symmetric-degree argument for the lifted linear data depends on the
   symmetric coalgebra, which is not formalized (card 53).

**Sign-off:** ☐ approved ☐ changes requested
