# Card 51 — "Pass n finishes edge n", and the forward propagator

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.7, the paragraph after Cor "Causal time is the valuation" ("Precisely,
let the cells of the base carry a pass index τ, let δ be local in τ, and let K be strictly forward
…"). Stage 5 brief, item f.

**Lean file:** `SRFormal/HPL/Causality.lean`

## Paper statement (plain language)

Let the cells carry a pass index τ, let δ be local in τ, and let K be strictly forward: Ky on the
cells with τ ≤ j depends only on y on the cells with τ < j. Then T_a(x) on τ ≤ j depends only on x
on τ < j. By induction, O_n and O_m agree on τ ≤ n for every m ≥ n. On a base of N steps the chain
is stationary from pass N on. The forward propagator of §6.5 is of this kind in the gauge sector
once the harmonic datum a is fixed.

## Lean statements

```lean
def AgreeLe (τ) (j) (x y : σ → W) := ∀ c, τ c ≤ j → x c = y c
def AgreeLt (τ) (j) (x y) := ∀ c, τ c < j → x c = y c
def LocalIn (τ) (δ) := ∀ j x y, AgreeLe τ j x y → AgreeLe τ j (δ x) (δ y)
def StrictlyForward (τ) (K) := ∀ j y y', AgreeLt τ j y y' → AgreeLe τ j (K y) (K y')

theorem Tc_forward (hK : StrictlyForward τ K) (hδ : LocalIn τ δ) (j x x') :
    AgreeLt τ j x x' → AgreeLe τ j (Tc i0 K δ x) (Tc i0 K δ x')
theorem Oc_agree (hK) (hK0 : K 0 = 0) (hδ) : ∀ n m, n ≤ m → AgreeLe τ n (Oc m) (Oc n)
theorem Oc_stationary (hK) (hK0) (hδ) (N) (hN : ∀ c, τ c ≤ N) (m) (hm : N ≤ m) : Oc m = Oc N

-- the forward propagator of card 41 (τ(e_i) = i, τ(v_j) = j)
theorem fwdK_not_strictlyForward (hN : 2 ≤ N) :
    ∃ A A', (∀ i < 1, A i = A' i) ∧ (fwdK N A) 1 ≠ (fwdK N A') 1
def fwdKc (c : ℝ) (A : Fin N → ℝ) (j) : ℝ := ∑ i ∈ univ.filter (· < j), (A i - c)
theorem fwdK_eq_fwdKc (A j) : (fwdK N A) j = fwdKc (meanE A) A j
theorem fwdKc_strictlyForward (c j A A') (h : ∀ i < j, A i = A' i) (v) (hv : v ≤ j) :
    fwdKc c A v = fwdKc c A' v
theorem fwdK_forward_of_mean (A A' j) (h : ∀ i < j, A i = A' i) (hm : meanE A = meanE A') (v)
    (hv : v ≤ j) : (fwdK N A) v = (fwdK N A') v
```

## Differences from the paper

1. **An extra hypothesis, K(0) = 0, for the first step.** At n = 0 one needs O_m = i(a) on the cells
   with τ = 0. There K δ(O_{m−1}) depends on nothing, so it equals K(0), and K(0) = 0 is needed. It
   holds for every linear K. With it, the statement is proved exactly as the paper gives it.
2. **The forward propagator is not strictly forward (false as stated).** (KA)_j = Σ_{i<j}(A_i − Ā)
   involves the mean Ā, and Ā depends on every edge. For every N ≥ 2, the field that is 1 on the
   last edge and 0 elsewhere agrees with A = 0 on edge 0, but (KA)_{v₁} differs (−1/N against 0).
3. **What is true: strict forwardness with Ā as fixed data.** For each fixed c, K_c(A)_j =
   Σ_{i<j}(A_i − c) is strictly forward, and K = K_{Ā}. Equivalently, K is strictly forward among
   fields with the same mean (`fwdK_forward_of_mean`). This is the form P2 indicates ("the closure
   entering as an identification of data").
4. **What this does and does not give for the chain.** In T_a(x) = i(a) − Kδ(x), K is applied to
   δ(x), not to x. "Fixing the harmonic datum a" fixes p(O_n) = a (card 50), but not the mean of
   δ(O_n). So the abstract theorem applies to the forward propagator only when the fields δ(O_n)
   all have the same mean. This is not automatic, and it is not proved. On C_N itself δ = 0 on
   fields, and the chain is constant anyway.
5. **Not addressed:** the antifield component K† of the doubled forward propagator. Being a
   transpose, it looks backward. The paper's claim is about the gauge (field) sector only.

**Sign-off:** ☐ approved ☐ changes requested
