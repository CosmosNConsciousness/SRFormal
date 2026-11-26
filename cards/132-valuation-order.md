# Card 132 — Causal time is the valuation: the exact order of each increment

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P2 §6.7, Cor "Causal time is the valuation" (cor:valuation): "By Theorem
pass-filtration the increment contributed by the n-th pass has ϰ-adic order at least n, so the pass
index is a lower bound for the filtration degree. The order equals n exactly when the
ϰⁿ-coefficient of O_n − O_{n−1}, which is built from ℓ₂ alone, is non-zero, and exceeds n
otherwise." Stage 17, item (d). The action and δ = 0 parts are card 49.

**Lean file:** `SRFormal/HPL/Valuation.lean`

## Lean statements

```lean
def HasOrder (x : ℕ → V) (m : ℕ) : Prop := x ∈ Fil R V m ∧ x ∉ Fil R V (m + 1)
theorem hasOrder_iff (hx : x ∈ Fil R V m) : HasOrder x m ↔ x m ≠ 0
-- δ = B(x,x) + E(x), B bilinear raising by 1 (ℓ₂), E raising by 2 (the k ≥ 3 terms)
theorem increment_coeff_ell2 (n) :
    (O_δ (n+1) − O_δ n) (n+1) = (O_{B} (n+1) − O_{B} n) (n+1)   -- the coefficient is ℓ₂'s
theorem order_eq_iff_ell2 (n) :
    HasOrder (O_δ (n+1) − O_δ n) (n+1) ↔ (O_{B} (n+1) − O_{B} n) (n+1) ≠ 0
theorem order_gt_iff_ell2 (n) :
    O_δ (n+1) − O_δ n ∈ F^{n+2} ↔ (O_{B} (n+1) − O_{B} n) (n+1) = 0       -- "exceeds n otherwise"
```

## Non-vacuity

- **The order is decided by the ℓ₂-only chain,** a different chain from the one whose increment is
  measured. This uses card 48's `ell2_alone`: the two increments agree modulo F^{n+2}. That is a
  statement about two iterations with different δ, proved by induction with the bilinear
  estimate.
- **The bound uses card 47's `increment`:** the increment lies in F^{n+1}.
- **It fails without either:**
  - if E had order 1 (not `Raises2`), the ϰ^{n+1}-coefficient would also get contributions from
    E, so `increment_coeff_ell2` fails;
  - without `hK` (K preserving the filtration), the increment need not lie in F^{n+1}.

## Differences from the paper

1. **Indexing:** the n-th pass is the increment O_{n+1} − O_n (0-indexed). Its order is n + 1,
   P2's "n".
2. **ℓ_k for k ≥ 3** enter only as an abstract E of order ≥ 2 (P2's δ = Σ ϰ^{k−1}ℓ_k/k!, with
   k ≥ 3 terms of order ≥ 2).
3. **"A^ϰ free and complete over k[[ϰ]]":** the filtration is Hausdorff (card 46) and the chain
   converges (card 50). The k[[ϰ]]-module structure is not stated.

**Sign-off:** ☐ approved ☐ changes requested
