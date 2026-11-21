/-
# The pass chain (P2 Thm "The n-th pass contributes at filtration degree n", Cor "Causal time is
the valuation", Prop "Convergence of the intra-node chain" = P1 Prop 2.5)

The setting is an SDR `S` on sequence modules `A = ℕ → V`, `B = ℕ → W` (e.g. `SDR.ext`) whose
homotopy `K` preserves the filtration, and a possibly non-linear perturbation `δ : A → A` with

* (H1) `δ x ∈ F¹` for all `x`, and
* (H2) `x − y ∈ F^m → δx − δy ∈ F^{m+1}` (the multilinearity estimate of the proof).

For an input `a ∈ B`: `T_a(x) = i(a) − Kδ(x)`, `O₀ = i(a)`, `O_{n+1} = T_a(O_n)`.
-/
import SRFormal.HPL.Filtration

namespace SRFormal

open LinearMap Module

variable {R : Type*} [CommRing R]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}

/-- The hypotheses (H1), (H2) on a non-linear perturbation. -/
structure Raises1 (δ : (ℕ → V) → (ℕ → V)) : Prop where
  into : ∀ x, δ x ∈ Fil R V 1
  lip : ∀ m x y, x - y ∈ Fil R V m → δ x - δ y ∈ Fil R V (m + 1)

namespace PassChain

variable (S : SDR dA dB) (δ : (ℕ → V) → (ℕ → V)) (a : ℕ → W)

/-- The pass operator `T_a(x) = i(a) − Kδ(x)`. -/
def T (x : ℕ → V) : ℕ → V := S.i a - S.K (δ x)

/-- The chain `O₀ = i(a)`, `O_{n+1} = T_a(O_n)`. -/
def O (n : ℕ) : ℕ → V := (T S δ a)^[n] (S.i a)

theorem O_zero : O S δ a 0 = S.i a := rfl
theorem O_succ (n : ℕ) : O S δ a (n + 1) = T S δ a (O S δ a n) :=
  Function.iterate_succ_apply' _ _ _

/-- The limit `O_∞`, coefficientwise: `(O_∞)_m = (O_m)_m`. -/
def Olim : ℕ → V := fun m => O S δ a m m

variable {S δ}
variable (hK : RaisesBy S.K 0) (hδ : Raises1 (R := R) δ)
include hK hδ

/-- `x − y ∈ F^m → T_a x − T_a y ∈ F^{m+1}`. -/
theorem T_sub (m : ℕ) (x y : ℕ → V) (h : x - y ∈ Fil R V m) :
    T S δ a x - T S δ a y ∈ Fil R V (m + 1) := by
  have : T S δ a x - T S δ a y = -S.K (δ x - δ y) := by simp [T, map_sub]
  rw [this]
  exact Submodule.neg_mem _ (by simpa using hK _ _ (hδ.lip m x y h))

/-- **P2 Thm "The n-th pass contributes at filtration degree n"**, eq. (pass-increment):
`O_{n+1} − O_n ∈ F^{n+1}`. -/
theorem increment (n : ℕ) : O S δ a (n + 1) - O S δ a n ∈ Fil R V (n + 1) := by
  induction n with
  | zero =>
    rw [O_succ, O_zero]
    have : T S δ a (S.i a) - S.i a = -S.K (δ (S.i a)) := by simp [T]
    rw [this]
    exact Submodule.neg_mem _ (by simpa using hK _ _ (hδ.into (S.i a)))
  | succ n ih =>
    have := T_sub a hK hδ (n + 1) _ _ ih
    rwa [← O_succ, ← O_succ] at this

/-! ### Convergence (P2 Prop "Convergence of the intra-node chain", P1 Prop 2.5) -/

/-- **(i) Per-pass finiteness.** The `κ^m`-coefficient of `O_n` is the same for all `n ≥ m`. -/
theorem coeff_stable (m n : ℕ) (h : m ≤ n) : O S δ a n m = O S δ a m m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    exact sub_eq_zero.mp ((increment a hK hδ n) m (by omega))

/-- **(ii) Cauchy.** `O_n − O_k ∈ F^m` for `n, k ≥ m`. -/
theorem cauchy (m n k : ℕ) (hn : m ≤ n) (hk : m ≤ k) : O S δ a n - O S δ a k ∈ Fil R V m := by
  rw [sub_mem_Fil_iff]
  intro j hj
  rw [coeff_stable a hK hδ j n (by omega), coeff_stable a hK hδ j k (by omega)]

/-- **(iii) Convergence.** `O_n → O_∞` in the `κ`-adic topology: `O_∞ − O_n ∈ F^n`. -/
theorem tendsto (n : ℕ) : Olim S δ a - O S δ a n ∈ Fil R V n := by
  rw [sub_mem_Fil_iff]
  intro j hj
  exact (coeff_stable a hK hδ j n hj.le).symm

/-- **(iii)** `O_∞` is a fixed point: `O_∞ = T_a(O_∞)`. -/
theorem Olim_fixed : T S δ a (Olim S δ a) = Olim S δ a := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_Fil (R := R)
  intro n
  have h1 := T_sub a hK hδ n _ _ (tendsto a hK hδ n)
  rw [← O_succ] at h1
  have h2 := tendsto a hK hδ (n + 1)
  have : T S δ a (Olim S δ a) - Olim S δ a =
      (T S δ a (Olim S δ a) - O S δ a (n + 1)) - (Olim S δ a - O S δ a (n + 1)) := by abel
  rw [this]
  exact Fil_mono (Nat.le_succ n) (Submodule.sub_mem _ h1 h2)

/-- **(iii)** `T_a` has at most one fixed point. -/
theorem fixed_unique (x y : ℕ → V) (hx : T S δ a x = x) (hy : T S δ a y = y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_Fil (R := R)
  intro m
  induction m with
  | zero => exact Fil_zero _
  | succ m ih =>
    have := T_sub a hK hδ m x y ih
    rwa [hx, hy] at this

/-- **(iv) Non-attainment.** `O_∞ ≠ O_n` for every `n` exactly when infinitely many increments are
non-zero. -/
theorem nonattainment :
    (∀ n, Olim S δ a ≠ O S δ a n) ↔ ∀ N, ∃ n ≥ N, O S δ a (n + 1) ≠ O S δ a n := by
  constructor
  · intro h N
    by_contra hcon
    push Not at hcon
    have hconst : ∀ k, O S δ a (N + k) = O S δ a N := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [← add_assoc, hcon (N + k) (by omega), ih]
    apply h N
    funext m
    rcases le_or_gt N m with hm | hm
    · change O S δ a m m = _
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [hconst]
    · exact (coeff_stable a hK hδ m N hm.le).symm
  · rintro h n hn
    have hfix : T S δ a (O S δ a n) = O S δ a n := by
      rw [← hn]; exact Olim_fixed a hK hδ
    obtain ⟨k, hk, hne⟩ := h n
    apply hne
    have : ∀ j, O S δ a (n + j) = O S δ a n := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [← add_assoc, O_succ, ih, hfix]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [O_succ, this, hfix]

omit hK hδ in
/-- **(iv)** When `δ = 0` the chain is constant. -/
theorem constant_of_zero (hz : ∀ x, δ x = 0) (n : ℕ) : O S δ a n = O S δ a 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [O_succ, ih]; simp [T, hz, O_zero]

/-- **(v) The limit is gauge-fixed.** `p(O_∞) = a` and `O_∞ − i(a) ∈ im K`. -/
theorem Olim_gauge_fixed :
    S.p (Olim S δ a) = a ∧ Olim S δ a - S.i a ∈ LinearMap.range S.K := by
  have hfix := Olim_fixed a hK hδ
  constructor
  · rw [← hfix, T, map_sub, S.p_i_apply, S.p_K_apply, sub_zero]
  · refine ⟨-δ (Olim S δ a), ?_⟩
    conv_rhs => rw [← hfix]
    simp [T]

omit hK hδ in
/-- **(v)** Every stage lies over `a`: `p(O_n) = a` and `O_n − i(a) ∈ im K`. -/
theorem O_gauge_fixed (n : ℕ) :
    S.p (O S δ a n) = a ∧ O S δ a n - S.i a ∈ LinearMap.range S.K := by
  cases n with
  | zero => exact ⟨S.p_i_apply a, ⟨0, by simp [O_zero]⟩⟩
  | succ n =>
    rw [O_succ]
    refine ⟨by rw [T, map_sub, S.p_i_apply, S.p_K_apply, sub_zero], ⟨-δ (O S δ a n), ?_⟩⟩
    simp [T]

end PassChain

/-! ### The action of the pass monoid (P2 Cor "Causal time is the valuation") -/

namespace PassChain

variable (S : SDR dA dB) (δ : (ℕ → V) → (ℕ → V)) (a : ℕ → W)

/-- **P2 Cor "Causal time is the valuation"**: `(ℕ, +, 0)` acts on states by `n · x = T_aⁿ(x)`. -/
abbrev passAction : AddAction ℕ (ℕ → V) where
  vadd n x := (T S δ a)^[n] x
  zero_vadd _ := rfl
  add_vadd m n x := by
    change (T S δ a)^[m + n] x = (T S δ a)^[m] ((T S δ a)^[n] x)
    rw [Function.iterate_add_apply]

/-- `O_n = n · O_0`. -/
theorem O_eq_vadd (n : ℕ) :
    O S δ a n = (passAction S δ a).toVAdd.vadd n (O S δ a 0) := rfl

/-- When `δ = 0` causal time advances while the state stays static. -/
theorem vadd_const_of_zero (hz : ∀ x, δ x = 0) (n : ℕ) :
    (passAction S δ a).toVAdd.vadd n (O S δ a 0) = O S δ a 0 :=
  constant_of_zero a hz n

end PassChain

/-! ### The linear chain and its closed form -/

namespace PassChain

variable (S : SDR dA dB) (δ : (ℕ → V) →ₗ[R] (ℕ → V))

/-- The linear recursion `i^{(0)} = i`, `i^{(n+1)} = i − Kδ i^{(n)}`. -/
def iLin : ℕ → (ℕ → W) →ₗ[R] (ℕ → V)
  | 0 => S.i
  | n + 1 => S.i - S.K ∘ₗ δ ∘ₗ iLin n

/-- **The linear closed form** `i^{(n+1)} − i^{(n)} = (−Kδ)^{n+1} i`. -/
theorem iLin_closed (n : ℕ) :
    iLin S δ (n + 1) - iLin S δ n =
      (((-((S.K : End R (ℕ → V)) * δ)) ^ (n + 1) : End R (ℕ → V)) : _ →ₗ[R] _) ∘ₗ S.i := by
  induction n with
  | zero =>
    refine LinearMap.ext fun b => ?_
    simp [iLin]
  | succ n ih =>
    have e : iLin S δ (n + 2) - iLin S δ (n + 1) =
        -(S.K ∘ₗ δ ∘ₗ (iLin S δ (n + 1) - iLin S δ n)) := by
      simp only [iLin, LinearMap.comp_sub]; abel
    rw [e, ih]
    refine LinearMap.ext fun b => ?_
    rw [pow_succ' _ (n + 1)]
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, mul_apply_eq_comp]

/-- The linear chain is the pass chain of the linear perturbation: `i^{(n)}(a) = O_n`. -/
theorem iLin_eq_O (a : ℕ → W) (n : ℕ) : iLin S δ n a = O S (fun x => δ x) a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [O_succ, ← ih]; simp [iLin, T]

/-- A linear perturbation raising degree by one satisfies (H1) and (H2). -/
theorem raises1_of_linear (hδ : RaisesBy δ 1) : Raises1 (R := R) (fun x => δ x) where
  into x := hδ 0 x (Fil_zero x)
  lip m x y h := by rw [← map_sub]; exact hδ m _ h

/-- **The linear increments lie in `F^{n+1}`.** -/
theorem iLin_increment (hK : RaisesBy S.K 0) (hδ : RaisesBy δ 1) (n : ℕ) (b : ℕ → W) :
    iLin S δ (n + 1) b - iLin S δ n b ∈ Fil R V (n + 1) := by
  rw [iLin_eq_O, iLin_eq_O]
  exact increment b hK (raises1_of_linear δ hδ) n

/-- **In the linear case `i^{(n)}` converges to `i_δ`**, the inclusion of the filtered HPL, and
`i_δ = i − Kδ i_δ`. -/
theorem iLin_tendsto_iδ (hK : RaisesBy S.K 0) (hδ : RaisesBy δ 1)
    (sq : (dA + δ) ∘ₗ (dA + δ) = 0) (b : ℕ → W) :
    let iδ := (filteredPerturbation S hK δ hδ sq).iδ
    (iδ b = S.i b - S.K (δ (iδ b))) ∧ ∀ n, iδ b - iLin S δ n b ∈ Fil R V n := by
  intro iδ
  set P := filteredPerturbation S hK δ hδ sq
  have hfix : iδ b = S.i b - S.K (δ (iδ b)) := by
    change P.iδ b = S.i b - S.K (P.δ (P.iδ b))
    have := P.iδ_inverse_form b
    rw [← this]; abel
  refine ⟨hfix, fun n => ?_⟩
  have hR := raises1_of_linear δ hδ
  have hlim : iδ b = Olim S (fun x => δ x) b :=
    fixed_unique b hK hR _ _ hfix.symm (Olim_fixed b hK hR)
  rw [hlim, iLin_eq_O]
  exact tendsto b hK hR n

end PassChain

end SRFormal
