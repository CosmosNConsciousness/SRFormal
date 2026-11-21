# Card 47 — The n-th pass contributes at filtration degree n

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.7, Thm "The n-th pass contributes at filtration degree n"
(thm:pass-filtration), eq. (pass-increment), and its linear closed form. Stage 5 brief, item c.

**Lean file:** `SRFormal/HPL/PassChain.lean`

Setting for cards 46–52: `V⟦κ⟧` is modelled as sequences `ℕ → V` (the m-th term is the
κ^m-coefficient), `F^m` (`Fil R V m`) is the sequences whose coefficients below m vanish. The
SDR S lives on such sequence modules (for instance `SDR.ext`, the κ-linear extension of an SDR
on V), and its homotopy K preserves F (`RaisesBy S.K 0`).

## Paper statement (plain language)

For a ∈ B, put O₀ := i(a), O_{n+1} := T_a(O_n) with T_a(x) := i(a) − K^BV δ(x). Then
O_{n+1} − O_n ∈ F^{n+1}. For the linear lifted data, i^(0) := i, i^(n+1) := i − K^BV δ i^(n) has
the closed form i^(n+1) − i^(n) = (−K^BV δ)^{n+1} i ∈ F^{n+1}.

## Lean statements

```lean
structure Raises1 (δ : (ℕ → V) → (ℕ → V)) : Prop where     -- the hypotheses on a non-linear δ
  into : ∀ x, δ x ∈ Fil R V 1
  lip : ∀ m x y, x - y ∈ Fil R V m → δ x - δ y ∈ Fil R V (m + 1)

def T (S δ a) (x) := S.i a - S.K (δ x);    def O (S δ a) (n) := (T S δ a)^[n] (S.i a)
theorem T_sub (m x y) (h : x - y ∈ Fil m) : T x - T y ∈ Fil (m + 1)
theorem increment (n) : O (n + 1) - O n ∈ Fil R V (n + 1)          -- eq. (pass-increment)

def iLin (S δ) : ℕ → (ℕ → W) →ₗ[R] (ℕ → V)                        -- linear δ
theorem iLin_closed (n) : iLin (n+1) - iLin n = ((−(K * δ))^(n+1)) ∘ₗ S.i
theorem iLin_increment (hK) (hδ : RaisesBy δ 1) (n b) : iLin (n+1) b - iLin n b ∈ Fil (n+1)
theorem iLin_eq_O (a n) : iLin S δ n a = O S δ a n
```

## Differences from the paper

1. **A non-linear δ with only the two estimates.** As the brief asks, δ is any map with δ(x) ∈ F¹ and
   the estimate "x − y ∈ F^m ⇒ δx − δy ∈ F^{m+1}". This is what the paper's multilinearity identity
   gives for δ(x) = Σ κ^{k−1} ℓ_k(x, …, x)/k!. The brackets themselves are not constructed.
2. **The input may have higher coefficients.** a ranges over B⟦κ⟧ rather than B. That is more
   general and changes nothing.
3. **The second sentence** ("the κ^{n+1}-coefficient … is built from ℓ₂ alone") is card 48.

**Sign-off:** ☐ approved ☐ changes requested
