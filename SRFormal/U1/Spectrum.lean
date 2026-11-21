/-
# The spectrum of Δ₀ on C_N (P1 §4.4, eq. LCN-eigenvalues, eq. continuum-limit-spectrum)

Over `ℂ`, `ψ_k(j) = N^{-1/2} e^{2πijk/N}` is an eigenvector of `Δ₀` with eigenvalue
`λ_k = 4 sin²(πk/N)`. The `ψ_k` (`k = 0, …, N−1`) are orthonormal and complete, so these are
all the eigenvalues: each is real and lies in `[0, 4]`. For fixed `k`,
`(N/2π)² · 4 sin²(πk/N) → k²` as `N → ∞`.

The vertex index `j` is `j.val ∈ {0, …, N−1}`, and the mode index `k` is an integer
(the modes depend on `k` only mod `N`).
-/
import SRFormal.U1.Hodge

namespace SRFormal.U1

open Matrix Complex Filter Topology

variable {N : ℕ} [NeZero N]

/-- `χ(x) = e^{2πix/N}` for an integer `x`. -/
noncomputable def chi (N : ℕ) (x : ℤ) : ℂ := Complex.exp (2 * Real.pi * I * x / N)

theorem natCast_ne_zero_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

omit [NeZero N] in
theorem chi_add (x y : ℤ) : chi N (x + y) = chi N x * chi N y := by
  rw [chi, chi, chi, ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [NeZero N] in
theorem chi_zero : chi N 0 = 1 := by simp [chi]

theorem chi_eq_one_iff (x : ℤ) : chi N x = 1 ↔ (N : ℤ) ∣ x := by
  rw [chi, Complex.exp_eq_one_iff]
  have hN := natCast_ne_zero_C (N := N)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (x : ℂ) = (N * n : ℤ) := by
      push_cast
      field_simp at hn
      linear_combination hn
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

theorem chi_modEq {x y : ℤ} (h : x ≡ y [ZMOD N]) : chi N x = chi N y := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.mp h)
  have : y = x + N * t := by omega
  rw [this, chi_add, (chi_eq_one_iff _).mpr ⟨t, rfl⟩, mul_one]

omit [NeZero N] in
theorem chi_neg_mul (x : ℤ) : chi N (-x) * chi N x = 1 := by
  rw [← chi_add, neg_add_cancel, chi_zero]

omit [NeZero N] in
theorem star_chi (x : ℤ) : star (chi N x) = chi N (-x) := by
  rw [chi, chi, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_intCast, map_natCast, map_ofNat]
  push_cast
  ring

omit [NeZero N] in
theorem chi_natCast_mul (j : ℕ) (x : ℤ) : chi N (j * x) = chi N x ^ j := by
  rw [chi, chi, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `(j + 1).val ≡ j.val + 1 (mod N)`. -/
theorem val_add_one_modEq (j : Fin N) :
    (((j + 1 : Fin N) : ℕ) : ℤ) ≡ (j : ℕ) + 1 [ZMOD N] := by
  rw [Fin.val_add]
  push_cast
  refine (Int.mod_modEq _ _).trans (Int.ModEq.add_left _ ?_)
  rw [Fin.val_one']
  push_cast
  exact Int.mod_modEq _ _

/-- The Fourier mode `ψ_k(j) = N^{-1/2} e^{2πijk/N}`. -/
noncomputable def psi (k : ℤ) (j : Fin N) : ℂ := ((Real.sqrt N)⁻¹ : ℝ) * chi N ((j : ℕ) * k)

/-- The eigenvalue `λ_k = 4 sin²(πk/N)`. -/
noncomputable def eigenvalue (N : ℕ) (k : ℤ) : ℝ := 4 * Real.sin (Real.pi * k / N) ^ 2

theorem psi_add_one (k : ℤ) (j : Fin N) : psi k (j + 1) = chi N k * psi k j := by
  rw [psi, psi, chi_modEq (Int.ModEq.mul_right k (val_add_one_modEq j)), add_mul, one_mul,
    chi_add]
  ring

theorem psi_sub_one (k : ℤ) (j : Fin N) : psi k (j - 1) = chi N (-k) * psi k j := by
  have h := psi_add_one k (j - 1)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, chi_neg_mul, one_mul]

theorem two_sub_chi (k : ℤ) : 2 - chi N (-k) - chi N k = (eigenvalue N k : ℂ) := by
  have hN := natCast_ne_zero_C (N := N)
  set θ : ℝ := Real.pi * k / N with hθ
  have h1 : chi N k = Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [chi]; congr 1; rw [hθ]; push_cast; field_simp
  have h2 : chi N (-k) = Complex.exp (-(((2 * θ : ℝ) : ℂ) * I)) := by
    rw [chi]; congr 1; rw [hθ]; push_cast; field_simp
  have hcos : Complex.exp (((2 * θ : ℝ) : ℂ) * I) + Complex.exp (-(((2 * θ : ℝ) : ℂ) * I)) =
      2 * (Real.cos (2 * θ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ two_ne_zero, neg_mul]
  have : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hc : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by exact_mod_cast this
  rw [h1, h2, eigenvalue, ← hθ,
    show ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 4 * (Real.sin θ : ℂ) ^ 2 by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]]
  linear_combination -hcos - 2 * hc

/-- **P1 eq. (LCN-eigenvalues).** `Δ₀ ψ_k = 4 sin²(πk/N) ψ_k`. -/
theorem lap0_psi (k : ℤ) : lap0 N ℂ *ᵥ psi k = (eigenvalue N k : ℂ) • psi k := by
  funext j
  rw [lap0_mulVec]
  dsimp only
  rw [psi_sub_one, psi_add_one, Pi.smul_apply, smul_eq_mul, ← two_sub_chi]
  ring

/-- The modes depend on `k` only mod `N`. -/
theorem psi_modEq {k l : ℤ} (h : k ≡ l [ZMOD N]) : psi (N := N) k = psi l := by
  funext j
  rw [psi, psi, chi_modEq (Int.ModEq.mul_left _ h)]

/-- The Hermitian pairing `⟨u, v⟩ = Σ_j conj(u_j) v_j`. -/
def herm (u v : Fin N → ℂ) : ℂ := ∑ j, star (u j) * v j

omit [NeZero N] in
theorem sqrt_inv_sq : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  push_cast; rfl

/-- **Orthonormality.** `⟨ψ_k, ψ_l⟩ = 1` if `k ≡ l (mod N)` and `0` otherwise. -/
theorem herm_psi (k l : ℤ) :
    herm (psi (N := N) k) (psi l) = if k ≡ l [ZMOD N] then 1 else 0 := by
  have hterm : ∀ j : Fin N, star (psi k j) * psi l j = (N : ℂ)⁻¹ * chi N (l - k) ^ (j : ℕ) := by
    intro j
    rw [psi, psi, star_mul', star_chi, Complex.star_def, Complex.conj_ofReal,
      ← chi_natCast_mul]
    rw [show (((j : ℕ) : ℤ) * (l - k)) = -((j : ℕ) * k) + (j : ℕ) * l by ring, chi_add,
      ← sqrt_inv_sq]
    ring
  rw [herm, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => chi N (l - k) ^ j) N]
  have hN := natCast_ne_zero_C (N := N)
  split_ifs with h
  · have h1 : chi N (l - k) = 1 := (chi_eq_one_iff _).mpr (Int.ModEq.dvd h)
    simp [h1, hN]
  · have h1 : chi N (l - k) ≠ 1 := fun h1 => h (Int.modEq_iff_dvd.mpr ((chi_eq_one_iff _).mp h1))
    rw [geom_sum_eq h1, ← chi_natCast_mul, (chi_eq_one_iff _).mpr ⟨l - k, rfl⟩]
    simp

/-- Orthonormality for `k, l ∈ {0, …, N−1}`. -/
theorem herm_psi_fin (k l : Fin N) :
    herm (psi (N := N) (k : ℕ)) (psi (l : ℕ)) = if k = l then 1 else 0 := by
  rw [herm_psi]
  congr 1
  apply propext
  have hk : (((k : ℕ) : ℤ)) < N := by exact_mod_cast k.isLt
  have hl : (((l : ℕ) : ℤ)) < N := by exact_mod_cast l.isLt
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt (by positivity) hk, Int.emod_eq_of_lt (by positivity) hl, Nat.cast_inj,
    Fin.val_inj]

omit [NeZero N] in
theorem psi_symm (j k : Fin N) : psi (N := N) (k : ℕ) j = psi (j : ℕ) k := by
  rw [psi, psi, mul_comm ((j : ℕ) : ℤ)]

/-- **Completeness.** `Σ_k conj(ψ_k(i)) ψ_k(j) = δ_{ij}`. -/
theorem sum_psi (i j : Fin N) :
    ∑ k : Fin N, star (psi (k : ℕ) i) * psi (k : ℕ) j = if i = j then 1 else 0 := by
  simp_rw [psi_symm i, psi_symm j]
  exact herm_psi_fin i j

/-- **Fourier inversion.** `v = Σ_k ⟨ψ_k, v⟩ ψ_k`. -/
theorem fourier_inversion (v : Fin N → ℂ) (j : Fin N) :
    v j = ∑ k : Fin N, herm (psi (k : ℕ)) v * psi (k : ℕ) j := by
  have : ∀ i : Fin N, ∑ k : Fin N, star (psi (k : ℕ) i) * v i * psi (k : ℕ) j =
      v i * if i = j then 1 else 0 := by
    intro i
    rw [← sum_psi i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  symm
  calc ∑ k : Fin N, herm (psi (k : ℕ)) v * psi (k : ℕ) j
      = ∑ k : Fin N, ∑ i, star (psi (k : ℕ) i) * v i * psi (k : ℕ) j := by
        simp only [herm, Finset.sum_mul]
    _ = ∑ i, ∑ k : Fin N, star (psi (k : ℕ) i) * v i * psi (k : ℕ) j := Finset.sum_comm
    _ = ∑ i, v i * if i = j then 1 else 0 := Finset.sum_congr rfl fun i _ => this i
    _ = v j := by simp

/-- `Δ₀` commutes with complex conjugation (its entries are real). -/
theorem star_lap0_mulVec (u : Fin N → ℂ) : star (lap0 N ℂ *ᵥ u) = lap0 N ℂ *ᵥ star u := by
  funext j
  simp [lap0_mulVec]

/-- `Δ₀` is Hermitian: `⟨u, Δ₀ v⟩ = ⟨Δ₀ u, v⟩`. -/
theorem herm_lap0 (u v : Fin N → ℂ) : herm u (lap0 N ℂ *ᵥ v) = herm (lap0 N ℂ *ᵥ u) v := by
  have h1 : herm u (lap0 N ℂ *ᵥ v) = star u ⬝ᵥ (lap0 N ℂ *ᵥ v) := rfl
  have h2 : herm (lap0 N ℂ *ᵥ u) v = (lap0 N ℂ *ᵥ star u) ⬝ᵥ v := by
    rw [← star_lap0_mulVec]; rfl
  have hsymm : (lap0 N ℂ)ᵀ = lap0 N ℂ := by
    rw [lap0, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]

theorem psi_ne_zero (k : ℤ) : psi (N := N) k ≠ 0 := by
  intro h
  have := congrFun h 0
  simp only [psi, Fin.val_zero, Nat.cast_zero, zero_mul, chi_zero, mul_one, Pi.zero_apply,
    Complex.ofReal_eq_zero, inv_eq_zero] at this
  rw [Real.sqrt_eq_zero (Nat.cast_nonneg N)] at this
  exact (Nat.cast_ne_zero.mpr (NeZero.ne N)) this

/-- **The spectrum of `Δ₀`.** `μ` is an eigenvalue of `Δ₀` over `ℂ` iff `μ = 4 sin²(πk/N)` for
some `k ∈ {0, …, N−1}`. -/
theorem lap0_eigenvalue_iff (μ : ℂ) :
    (∃ v : Fin N → ℂ, v ≠ 0 ∧ lap0 N ℂ *ᵥ v = μ • v) ↔
      ∃ k : Fin N, μ = (eigenvalue N (k : ℕ) : ℂ) := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    by_contra hne
    push Not at hne
    have hc : ∀ k : Fin N, herm (psi (k : ℕ)) v = 0 := by
      intro k
      have e1 : herm (psi (k : ℕ)) (lap0 N ℂ *ᵥ v) = μ * herm (psi (k : ℕ)) v := by
        rw [hv, herm, herm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by simp; ring
      have e2 : herm (psi (k : ℕ)) (lap0 N ℂ *ᵥ v) =
          (eigenvalue N (k : ℕ) : ℂ) * herm (psi (k : ℕ)) v := by
        rw [herm_lap0, lap0_psi, herm, herm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp [star_mul', Complex.conj_ofReal]
        ring
      have := e1.symm.trans e2
      have h' : (μ - eigenvalue N (k : ℕ)) * herm (psi (k : ℕ)) v = 0 := by
        rw [sub_mul, this, sub_self]
      exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (hne k))
    apply hv0
    funext j
    rw [fourier_inversion v j]
    simp [hc]
  · rintro ⟨k, rfl⟩
    exact ⟨psi (k : ℕ), psi_ne_zero _, lap0_psi _⟩

theorem eigenvalue_nonneg (N : ℕ) (k : ℤ) : 0 ≤ eigenvalue N k := by
  unfold eigenvalue; positivity

theorem eigenvalue_le_four (N : ℕ) (k : ℤ) : eigenvalue N k ≤ 4 := by
  unfold eigenvalue
  nlinarith [Real.sin_sq_le_one (Real.pi * k / N)]

/-- Every eigenvalue of `Δ₀` is real and lies in `[0, 4]`. -/
theorem lap0_eigenvalue_real_bounds (μ : ℂ) (h : ∃ v : Fin N → ℂ, v ≠ 0 ∧ lap0 N ℂ *ᵥ v = μ • v) :
    ∃ r : ℝ, μ = r ∧ 0 ≤ r ∧ r ≤ 4 := by
  obtain ⟨k, rfl⟩ := (lap0_eigenvalue_iff μ).mp h
  exact ⟨_, rfl, eigenvalue_nonneg _ _, eigenvalue_le_four _ _⟩

/-- **P1 eq. (continuum-limit-spectrum).** For each fixed `k`,
`(N/2π)² · 4 sin²(πk/N) → k²` as `N → ∞`. -/
theorem tendsto_eigenvalue_rescaled (k : ℤ) :
    Tendsto (fun N : ℕ => ((N : ℝ) / (2 * Real.pi)) ^ 2 * eigenvalue N k) atTop
      (𝓝 ((k : ℝ) ^ 2)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [eigenvalue]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  set x : ℕ → ℝ := fun N => Real.pi * k / N with hx
  have hx0 : Tendsto x atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (Real.pi * k)
      simpa [hx, div_eq_mul_inv] using this
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by positivity
      simp [hx, Real.pi_ne_zero, hk', this]
  have hlim := ((Real.tendsto_sin_div_nhdsNE_zero.comp hx0).pow 2).const_mul ((k : ℝ) ^ 2)
  rw [one_pow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN : (N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, hx, eigenvalue]
  field_simp
  ring

end SRFormal.U1
