/-
# The forward propagator on C_N (P2 §6.5, the paragraph after Thm "Antifield-Doubled DEC-Level SDR")

On `C_N` (edges `j : v_j → v_{j+1}`), take the ghosts based at `v₀`, `c(v₀) = 0`, and
`(KA)_j = Σ_{i<j} (A_i − Ā)` with `Ā = (1/N) Σ_i A_i`. Then `dK = id − ip` on fields,
`Kd = id` on based ghosts and `Ki = 0`, so `(i, p, K)` is an SDR onto `B = ℋ¹`. Extended to the
antifields by its transpose it is an SDR of the doubled complex with based ghosts onto `B^BV`.
`(KA)_j` depends only on the `A_i` with `i < j` and on `Ā`, and on `A⁽ⁿ⁾ + dφ` it returns
`φ_j − φ_0` (real-coefficient convention of Stage 3).
-/
import SRFormal.SDR.Graph
import SRFormal.U1.Action

namespace SRFormal.DEC

open LinearMap InnerProductSpace FinGraph
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

/-! ### `C_N` in the Euclidean setting -/

theorem cycle_d_apply (φ : (cycle N).Omega0) (j : Fin N) :
    (cycle N).d φ j = φ (j + 1) - φ j := d_apply φ j

theorem cycle_dstar_ofLp (A : (cycle N).Omega1) :
    WithLp.ofLp ((cycle N).dstar A) = (U1.incidence N ℝ).transpose.mulVec (WithLp.ofLp A) := by
  rw [dstar_eq_transpose, cycle_incidence]; rfl

theorem cycle_mem_H1_iff (A : (cycle N).Omega1) :
    A ∈ (cycle N).H1 ↔ ∃ c, WithLp.ofLp A = U1.const N c := by
  rw [H1, LinearMap.mem_ker, ← U1.incidence_transpose_mulVec_eq_zero_iff, ← cycle_dstar_ofLp]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact WithLp.ofLp_injective 2 (by rw [h]; rfl)

/-- On `C_N` the harmonic projection is the mean: `pr_ℋ¹ A = Ā·𝟙`. -/
theorem cycle_pr1 (A : (cycle N).Omega1) :
    (cycle N).pr1 A = WithLp.toLp 2 (U1.const N (U1.mean (WithLp.ofLp A))) := by
  rw [pr1_eq]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [cycle_mem_H1_iff]; exact ⟨_, rfl⟩
  · intro w hw
    obtain ⟨c, hc⟩ := (cycle_mem_H1_iff w).mp hw
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hw' : ∀ i, w i = c := fun i => congrFun hc i
    simp only [hw', U1.mean]
    rw [← Finset.mul_sum]
    simp only [PiLp.sub_apply, U1.const]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hN, sub_self, mul_zero]

/-! ### Partial sums over `i < k` -/

/-- `Σ_{i.val < k} f i`. -/
def psum (f : Fin N → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < k), f i

omit [NeZero N] in
theorem psum_zero (f : Fin N → ℝ) : psum f 0 = 0 := by simp [psum]

omit [NeZero N] in
theorem psum_succ (f : Fin N → ℝ) (k : ℕ) (hk : k < N) : psum f (k + 1) = psum f k + f ⟨k, hk⟩ := by
  have : Finset.univ.filter (fun i : Fin N => (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin N => (i : ℕ) < k)) := by
    ext i; simp [Fin.ext_iff]; omega
  rw [psum, this, Finset.sum_insert (by simp), psum, add_comm]

omit [NeZero N] in
theorem psum_N (f : Fin N → ℝ) : psum f N = ∑ i, f i := by
  simp [psum, Fin.is_lt]

theorem fin_add_one_val (j : Fin N) (h : (j : ℕ) + 1 < N) : ((j + 1 : Fin N) : ℕ) = j + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt h]

theorem fin_add_one_eq_zero (j : Fin N) (h : (j : ℕ) + 1 = N) : j + 1 = 0 := by
  ext; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, h, Nat.mod_self]; rfl

/-- Telescoping: `Σ_{i<k} (h_{i+1} − h_i) = h_k − h_0`. -/
theorem psum_telescope (h : Fin N → ℝ) :
    ∀ k (hk : k < N), psum (fun i => h (i + 1) - h i) k = h ⟨k, hk⟩ - h 0 := by
  intro k
  induction k with
  | zero => intro hk; simp [psum_zero]
  | succ k ih =>
    intro hk
    rw [psum_succ _ k (by omega), ih (by omega)]
    have : (⟨k, by omega⟩ + 1 : Fin N) = ⟨k + 1, hk⟩ := by
      ext; exact fin_add_one_val _ (by simpa using hk)
    simp only [this]; ring

/-! ### The forward propagator -/

/-- The ghosts based at `v₀`: `c(v₀) = 0`. -/
def based (N : ℕ) [NeZero N] : Submodule ℝ (cycle N).Omega0 where
  carrier := {c | c 0 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro r a ha; simp_all

/-- `Ā = (1/N) Σ_i A_i`. -/
noncomputable def meanE (A : (cycle N).Omega1) : ℝ := U1.mean (WithLp.ofLp A)

/-- `(KA)_j = Σ_{i<j} (A_i − Ā)`. -/
noncomputable def fwdVal (A : (cycle N).Omega1) (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < j), (A i - meanE A)

theorem fwdVal_eq_psum (A : (cycle N).Omega1) (j : Fin N) :
    fwdVal A j = psum (fun i => A i - meanE A) j := rfl

theorem meanE_add (A B : (cycle N).Omega1) : meanE (A + B) = meanE A + meanE B := by
  simp [meanE, U1.mean, Finset.sum_add_distrib, add_div]

theorem meanE_smul (r : ℝ) (A : (cycle N).Omega1) : meanE (r • A) = r * meanE A := by
  simp [meanE, U1.mean, ← Finset.mul_sum, mul_div_assoc]

/-- The forward propagator `K : Ω¹ → Ω⁰_based`. -/
noncomputable def fwdK (N : ℕ) [NeZero N] : (cycle N).Omega1 →ₗ[ℝ] based N where
  toFun A := ⟨WithLp.toLp 2 (fun j => fwdVal A j), by
    change fwdVal A 0 = 0
    simp [fwdVal]⟩
  map_add' A B := by
    apply Subtype.ext; ext j
    change fwdVal (A + B) j = fwdVal A j + fwdVal B j
    simp only [fwdVal, meanE_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.add_apply]; ring
  map_smul' r A := by
    apply Subtype.ext; ext j
    change fwdVal (r • A) j = r • fwdVal A j
    simp only [fwdVal, meanE_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring

theorem fwdK_apply (A : (cycle N).Omega1) (j : Fin N) :
    (fwdK N A : (cycle N).Omega0) j = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < j),
      (A i - meanE A) := rfl

theorem sum_sub_meanE (A : (cycle N).Omega1) : ∑ i, (A i - meanE A) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    meanE, U1.mean]
  field_simp
  simp

theorem fwdVal_add_one (A : (cycle N).Omega1) (j : Fin N) :
    fwdVal A (j + 1) - fwdVal A j = A j - meanE A := by
  rw [fwdVal_eq_psum, fwdVal_eq_psum]
  rcases Nat.lt_or_ge ((j : ℕ) + 1) N with h | h
  · rw [fin_add_one_val j h, psum_succ _ _ j.is_lt]; ring
  · have hj : (j : ℕ) + 1 = N := by have := j.is_lt; omega
    rw [fin_add_one_eq_zero j hj, Fin.val_zero, psum_zero]
    have h2 := psum_succ (fun i => A i - meanE A) j j.is_lt
    rw [hj, psum_N, sum_sub_meanE] at h2
    simp only at h2
    linarith

/-- **`dK = id − ip` on fields.** -/
theorem d_fwdK (A : (cycle N).Omega1) :
    (cycle N).d (fwdK N A) = A - (cycle N).H1.starProjection A := by
  have hp : (cycle N).H1.starProjection A = (cycle N).pr1 A := rfl
  ext j
  rw [hp, cycle_pr1, cycle_d_apply, PiLp.sub_apply, PiLp.toLp_apply]
  exact fwdVal_add_one A j

theorem meanE_d (φ : (cycle N).Omega0) : meanE ((cycle N).d φ) = 0 := by
  have : ∑ i, (cycle N).d φ i = 0 := by
    simp only [cycle_d_apply, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  simp [meanE, U1.mean]
  left; simpa using this

/-- **`Kd = id` on based ghosts.** -/
theorem fwdK_d (c : based N) : fwdK N ((cycle N).d c) = c := by
  apply Subtype.ext; ext j
  change fwdVal _ j = _
  rw [fwdVal_eq_psum, meanE_d]
  simp only [sub_zero, cycle_d_apply]
  rw [psum_telescope (fun i => (c : (cycle N).Omega0) i) j j.is_lt]
  have h0 : (c : (cycle N).Omega0) 0 = 0 := c.2
  simp [h0]

/-- **`Ki = 0`.** -/
theorem fwdK_harm (h : (cycle N).Omega1) (hh : h ∈ (cycle N).H1) : fwdK N h = 0 := by
  obtain ⟨c, hc⟩ := (cycle_mem_H1_iff h).mp hh
  have hi : ∀ i, h i = c := fun i => congrFun hc i
  have hm : meanE h = c := by rw [meanE, hc, U1.mean_const]
  apply Subtype.ext; ext j
  change fwdVal h j = 0
  simp [fwdVal, hi, hm]

/-- **The forward retract** on `C_N`: ghosts based at `v₀`, fields `Ω¹`, harmonic `ℋ¹`. -/
noncomputable def fwdRetract (N : ℕ) [NeZero N] : TwoTermRetract (based N) (cycle N).Omega1 where
  d := (cycle N).d ∘ₗ (based N).subtype
  H := (cycle N).H1
  K := fwdK N
  dK A := d_fwdK A
  Kd c := fwdK_d c
  KH h hh := fwdK_harm h hh
  prd c := harm_adjoint_T (T := (cycle N).d) c

/-- The forward propagator gives an SDR of `Ω⁰_based ⊕ Ω¹` onto `ℋ¹`. -/
noncomputable def fwdSDR (N : ℕ) [NeZero N] := (fwdRetract N).sdr
/-- Extended by its transpose, an SDR of the doubled complex with based ghosts onto `B^BV`. -/
noncomputable def fwdSDRBV (N : ℕ) [NeZero N] := (fwdRetract N).sdrBV

/-- **Causality.** `(KA)_j` depends only on the `A_i` with `i < j` and on the mean `Ā`. -/
theorem fwdK_causal (A A' : (cycle N).Omega1) (j : Fin N) (h : ∀ i < j, A i = A' i)
    (hm : meanE A = meanE A') :
    (fwdK N A : (cycle N).Omega0) j = (fwdK N A' : (cycle N).Omega0) j := by
  rw [fwdK_apply, fwdK_apply, hm]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_filter.mp hi).2]

/-- **The background field.** On `A⁽ⁿ⁾ + dφ` the forward propagator returns `φ_j − φ_0`. -/
theorem fwdK_windingConn_add_d (n : ℤ) (φ : (cycle N).Omega0) (j : Fin N) :
    (fwdK N (WithLp.toLp 2 (U1.windingConn N n) + (cycle N).d φ) : (cycle N).Omega0) j =
      φ j - φ 0 := by
  have hm : meanE (WithLp.toLp 2 (U1.windingConn N n) + (cycle N).d φ) =
      2 * Real.pi * n / N := by
    rw [meanE_add, meanE_d, add_zero, meanE, U1.windingConn]
    exact U1.mean_const _
  change fwdVal _ j = _
  rw [fwdVal_eq_psum, hm]
  have : (fun i => (WithLp.toLp 2 (U1.windingConn N n) + (cycle N).d φ) i -
      2 * Real.pi * n / N) = fun i => φ (i + 1) - φ i := by
    funext i
    simp [U1.windingConn, U1.const, cycle_d_apply]
  rw [this, psum_telescope (fun i => φ i) j j.is_lt]

end SRFormal.DEC

namespace SRFormal.DEC

open FinGraph
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

/-- With based ghosts, the transpose of `d|based` is `d*` with its `v₀` entry removed: the last
component of `Q_BV` on the doubled complex with based ghosts is
`(d*A‡)_v` for `v ≠ v₀` and `0` at `v₀`. -/
theorem fwd_adjd_apply (A : (cycle N).Omega1) (v : Fin N) :
    ((fwdRetract N).d.adjoint A : (cycle N).Omega0) v =
      if v = 0 then 0 else (cycle N).dstar A v := by
  have hw : WithLp.toLp 2 (fun v : Fin N => if v = 0 then 0 else (cycle N).dstar A v) ∈ based N := by
    change (if (0 : Fin N) = 0 then (0 : ℝ) else (cycle N).dstar A 0) = 0
    simp
  have h0c : ∀ c : based N, (c : (cycle N).Omega0) 0 = 0 := fun c => c.2
  have h : (fwdRetract N).d.adjoint A = ⟨_, hw⟩ := by
    symm
    refine ext_inner_right ℝ fun c => ?_
    rw [LinearMap.adjoint_inner_left, Submodule.coe_inner]
    change ⟪WithLp.toLp 2 (fun v : Fin N => if v = 0 then 0 else (cycle N).dstar A v),
      (c : (cycle N).Omega0)⟫_ℝ = ⟪A, (cycle N).d c⟫_ℝ
    rw [← LinearMap.adjoint_inner_left, ← dstar]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = 0
    · subst hv; simp [h0c c]
    · simp [hv]
  rw [h]

/-! ### The transpose runs backward (P2 §6.7, text of 2 December) -/

/-- The backward partial sums `Σ_{j>i} c_j`. -/
noncomputable def bwdVal (c : (cycle N).Omega0) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), c j

/-- **The transpose of the forward propagator**: `⟨K A, c⟩ = ⟨A, Kᵀ c⟩` with
`(Kᵀ c)_i = Σ_{j>i} c_j − mean_k Σ_{j>k} c_j`. -/
theorem fwdK_transpose (A : (cycle N).Omega1) (c : (cycle N).Omega0) :
    ∑ j, (fwdK N A : (cycle N).Omega0) j * c j =
      ∑ i, A i * (bwdVal c i - U1.mean (bwdVal c)) := by
  have h1 : ∑ j, (fwdK N A : (cycle N).Omega0) j * c j =
      ∑ i, (A i - meanE A) * bwdVal c i := by
    simp only [fwdK_apply, bwdVal, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [meanE, U1.mean, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  field_simp

/-- **The transpose runs backward**: once `mean_k Σ_{j>k} c_j` is fixed, `(Kᵀ c)_i` depends only
on the `c_j` with `j > i`. -/
theorem fwdKt_backward (c c' : (cycle N).Omega0) (i : Fin N) (h : ∀ j, i < j → c j = c' j)
    (hm : U1.mean (bwdVal c) = U1.mean (bwdVal c')) :
    bwdVal c i - U1.mean (bwdVal c) = bwdVal c' i - U1.mean (bwdVal c') := by
  rw [hm, bwdVal, bwdVal]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h j (Finset.mem_filter.mp hj).2

end SRFormal.DEC
