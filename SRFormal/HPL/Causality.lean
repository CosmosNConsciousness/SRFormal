/-
# "Pass n finishes edge n" (P2 §6.7, the paragraph after Cor "Causal time is the valuation")

Abstract form. States are functions `x : σ → W` on the cells of the base, each cell carrying a
pass index `τ : σ → ℕ`. `δ` is *local in `τ`* (agreement on the cells with `τ ≤ j` is preserved),
and `K` is *strictly forward* (`Ky` on the cells with `τ ≤ j` depends only on `y` on the cells
with `τ < j`) with `K 0 = 0`. Then

* `T_a(x) = i(a) − Kδ(x)` on the cells with `τ ≤ j` depends only on `x` on the cells with `τ < j`;
* the stages `O_n` and `O_m` agree on the cells with `τ ≤ n` for every `m ≥ n`;
* on a base whose cells all have `τ ≤ N`, the chain is stationary from pass `N` on.

The forward propagator of card 41 is **not** strictly forward: `(KA)_j` involves the mean `Ā`,
which depends on every edge (`fwdK_not_strictlyForward`, for `N ≥ 2`). It **is** strictly forward
once the mean is fixed data: `K_c(A)_j = Σ_{i<j}(A_i − c)` is strictly forward for each `c`, and
`K A = K_{Ā} A` (`fwdKc_strictlyForward`, `fwdK_eq_fwdKc`, `fwdK_forward_of_mean`).
-/
import SRFormal.SDR.Forward

namespace SRFormal

section Abstract

variable {σ W : Type*} [AddCommGroup W] (τ : σ → ℕ)

/-- `x` and `y` agree on the cells with `τ ≤ j`. -/
def AgreeLe (j : ℕ) (x y : σ → W) : Prop := ∀ c, τ c ≤ j → x c = y c

/-- `x` and `y` agree on the cells with `τ < j`. -/
def AgreeLt (j : ℕ) (x y : σ → W) : Prop := ∀ c, τ c < j → x c = y c

/-- `δ` is local in `τ`. -/
def LocalIn (δ : (σ → W) → (σ → W)) : Prop :=
  ∀ j x y, AgreeLe τ j x y → AgreeLe τ j (δ x) (δ y)

/-- `K` is strictly forward. -/
def StrictlyForward (K : (σ → W) → (σ → W)) : Prop :=
  ∀ j y y', AgreeLt τ j y y' → AgreeLe τ j (K y) (K y')

variable {τ}

omit [AddCommGroup W] in
theorem LocalIn.lt {δ : (σ → W) → (σ → W)} (hδ : LocalIn τ δ) (j : ℕ) (x y : σ → W)
    (h : AgreeLt τ j x y) : AgreeLt τ j (δ x) (δ y) := by
  intro c hc
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact hδ k x y (fun c' hc' => h c' (by omega)) c (by omega)

variable (i0 : σ → W) (K δ : (σ → W) → (σ → W))

/-- The pass operator `T(x) = i(a) − Kδ(x)`, with `i0 = i(a)`. -/
def Tc (x : σ → W) : σ → W := i0 - K (δ x)

/-- The chain `O₀ = i(a)`, `O_{n+1} = T(O_n)`. -/
def Oc (n : ℕ) : σ → W := (Tc i0 K δ)^[n] i0

theorem Oc_succ (n : ℕ) : Oc i0 K δ (n + 1) = Tc i0 K δ (Oc i0 K δ n) :=
  Function.iterate_succ_apply' _ _ _

variable {i0 K δ}

/-- `T(x)` on `τ ≤ j` depends only on `x` on `τ < j`. -/
theorem Tc_forward (hK : StrictlyForward τ K) (hδ : LocalIn τ δ) (j : ℕ) (x x' : σ → W)
    (h : AgreeLt τ j x x') : AgreeLe τ j (Tc i0 K δ x) (Tc i0 K δ x') := by
  intro c hc
  simp only [Tc, Pi.sub_apply]
  rw [hK j _ _ (hδ.lt j x x' h) c hc]

/-- **Pass `n` finishes the cells with `τ ≤ n`**: `O_m` and `O_n` agree there for `m ≥ n`. -/
theorem Oc_agree (hK : StrictlyForward τ K) (hK0 : K 0 = 0) (hδ : LocalIn τ δ) :
    ∀ n m, n ≤ m → AgreeLe τ n (Oc i0 K δ m) (Oc i0 K δ n) := by
  intro n
  induction n with
  | zero =>
    intro m _ c hc
    cases m with
    | zero => rfl
    | succ k =>
      rw [Oc_succ]
      simp only [Tc, Pi.sub_apply, Oc, Function.iterate_zero, id]
      rw [hK 0 _ 0 (fun c' hc' => absurd hc' (Nat.not_lt_zero _)) c hc, hK0]
      simp
  | succ n ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Oc_succ, Oc_succ]
    exact Tc_forward hK hδ (n + 1) _ _ (fun c hc => ih k (by omega) c (by omega))

/-- **On a base of `N` steps the chain is stationary from pass `N` on.** -/
theorem Oc_stationary (hK : StrictlyForward τ K) (hK0 : K 0 = 0) (hδ : LocalIn τ δ) (N : ℕ)
    (hN : ∀ c, τ c ≤ N) (m : ℕ) (hm : N ≤ m) : Oc i0 K δ m = Oc i0 K δ N :=
  funext fun c => Oc_agree hK hK0 hδ N m hm c (hN c)

end Abstract

/-! ### The forward propagator of card 41 -/

namespace DEC

open FinGraph

variable {N : ℕ} [NeZero N]

/-- The forward propagator with the mean replaced by fixed data `c`:
`K_c(A)_j = Σ_{i<j} (A_i − c)`. -/
def fwdKc (c : ℝ) (A : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < j), (A i - c)

/-- `K = K_{Ā}`: the forward propagator is `K_c` at `c = Ā`. -/
theorem fwdK_eq_fwdKc (A : (cycle N).Omega1) (j : Fin N) :
    (fwdK N A : (cycle N).Omega0) j = fwdKc (meanE A) (fun i => A i) j := rfl

omit [NeZero N] in
/-- **With the mean as fixed data, the forward propagator is strictly forward**: with the pass
index `τ(e_i) = i` on edges and `τ(v_j) = j` on vertices, `K_c(A)` on the vertices `v ≤ j`
depends only on the edges `i < j`. -/
theorem fwdKc_strictlyForward (c : ℝ) (j : Fin N) (A A' : Fin N → ℝ)
    (h : ∀ i : Fin N, i < j → A i = A' i) (v : Fin N) (hv : v ≤ j) :
    fwdKc c A v = fwdKc c A' v := by
  unfold fwdKc
  exact Finset.sum_congr rfl fun i hi => by
    rw [h i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hv)]

/-- The forward propagator is strictly forward among fields with the same mean. -/
theorem fwdK_forward_of_mean (A A' : (cycle N).Omega1) (j : Fin N)
    (h : ∀ i : Fin N, i < j → A i = A' i) (hm : meanE A = meanE A') (v : Fin N) (hv : v ≤ j) :
    (fwdK N A : (cycle N).Omega0) v = (fwdK N A' : (cycle N).Omega0) v := by
  rw [fwdK_eq_fwdKc, fwdK_eq_fwdKc, hm]
  exact fwdKc_strictlyForward _ j _ _ h v hv

/-- **The forward propagator itself is not strictly forward** (for `N ≥ 2`): the field `A'` that is
`1` on the last edge and `0` elsewhere agrees with `A = 0` on edge `0`, but `(KA')_{v₁} = −1/N`
while `(KA)_{v₁} = 0`. The mean `Ā` sees every edge. -/
theorem fwdK_not_strictlyForward (hN : 2 ≤ N) :
    ∃ A A' : (cycle N).Omega1, (∀ i : Fin N, i < 1 → A i = A' i) ∧
      (fwdK N A : (cycle N).Omega0) 1 ≠ (fwdK N A' : (cycle N).Omega0) 1 := by
  have h1 : ((1 : Fin N) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let last : Fin N := ⟨N - 1, by omega⟩
  let A' : (cycle N).Omega1 := WithLp.toLp 2 (fun i : Fin N => if i = last then (1 : ℝ) else 0)
  refine ⟨0, A', ?_, ?_⟩
  · intro i hi
    have hi0 : (i : ℕ) = 0 := by
      have : (i : ℕ) < ((1 : Fin N) : ℕ) := hi
      omega
    have hne : i ≠ last := by
      intro h; have := congrArg Fin.val h; simp [last] at this; omega
    simp [A', hne]
  · have hfilter : Finset.univ.filter (fun i : Fin N => i < 1) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        apply Fin.ext
        have : (i : ℕ) < ((1 : Fin N) : ℕ) := h
        rw [h1] at this
        rw [Fin.val_zero]; omega
      · rintro rfl; show ((0 : Fin N) : ℕ) < ((1 : Fin N) : ℕ); rw [h1]; simp
    have hne0 : (0 : Fin N) ≠ last := by
      intro h; have := congrArg Fin.val h; simp [last] at this; omega
    have hmean : meanE A' = 1 / N := by
      simp [meanE, U1.mean, A']
    rw [fwdK_apply, fwdK_apply, hfilter, Finset.sum_singleton, Finset.sum_singleton, hmean]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hm0 : meanE (0 : (cycle N).Omega1) = 0 := by simp [meanE, U1.mean]
    simp [A', hne0, hm0, hN0]

end DEC

end SRFormal
