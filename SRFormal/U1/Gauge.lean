/-
# Windings, holonomy and large gauge transformations on C_N
(P1 §4.3–4.5, P2 §6.3, P1 Lem large-gauge-charge at `X = C_N`, P1 Lem pairing (i))

Connections are recorded by their real coefficient, as in `SRFormal.U1.Action`.
The holonomy `Hol(A) = exp(Σ_j A_j) = e^{iΣ_j a_j}` takes values in `Circle` (Mathlib's `U(1)`).

* The background field `φ⁽ⁿ⁾_j = 2πnj/N` on the interval `0..N` (P1 eq. background-field).
* `Hol(A⁽ⁿ⁾) = 1` (P1 eq. holonomy) and `Hol(A(t)) = e^{iNt}` (P2 Prop 6.12).
* Lifted gauge transformations `θ : ℤ → ℝ` with `θ_{j+N} = θ_j + 2πw` (P2 Def 6.9), the winding
  number, and its completeness (P2 Prop 6.10, P1 Lem large-gauge-charge at `C_N`).
* Holonomy is invariant under every gauge transformation (P2 Prop 6.12).
* Harmonic-preserving gauge transformations (P2 Prop 6.11).
* The large gauge exact sequence `0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1` (P2 Thm 6.13) and the
  discretization by large gauge equivalence (P2 Cor 6.14).
* `g⁽ᵐ⁾ = √N ψ_m`, depending on `m` only mod `N` (P1 Lem pairing (i)).
-/
import SRFormal.U1.Action
import SRFormal.U1.Spectrum

namespace SRFormal.U1

open Matrix

variable {N : ℕ} [NeZero N]

theorem natCast_pos_R : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

/-! ### Holonomy -/

/-- The holonomy `Hol(A) = exp(Σ_j A_j) = e^{i Σ_j a_j}` of a connection `A = i a`. -/
noncomputable def hol (a : Fin N → ℝ) : Circle := Circle.exp (∑ j, a j)

omit [NeZero N] in
theorem hol_add (a b : Fin N → ℝ) : hol (a + b) = hol a * hol b := by
  simp [hol, Finset.sum_add_distrib, Circle.exp_add]

omit [NeZero N] in
/-- `Hol(A(t)) = e^{iNt}` for the harmonic connection `A(t) = it·𝟙` (P2 Prop 6.12). -/
theorem hol_const (t : ℝ) : hol (const N t) = Circle.exp (N * t) := by
  simp [hol, const]

/-- **P1 eq. (holonomy).** `Hol(A⁽ⁿ⁾) = 1`. -/
theorem hol_windingConn (n : ℤ) : hol (windingConn N n) = 1 := by
  rw [windingConn, hol_const]
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  rw [show (N : ℝ) * (2 * Real.pi * n / N) = n * (2 * Real.pi) by field_simp]
  exact Circle.exp_int_mul_two_pi n

/-! ### The background field (P1 eq. background-field) -/

/-- The background field `φ⁽ⁿ⁾_j = 2πnj/N` on the lifted interval `j = 0, …, N`. -/
noncomputable def backgroundField (N : ℕ) (n : ℤ) (j : Fin (N + 1)) : ℝ :=
  2 * Real.pi * n * (j : ℕ) / N

omit [NeZero N] in
/-- `A⁽ⁿ⁾_j = φ⁽ⁿ⁾_{j+1} − φ⁽ⁿ⁾_j` on each edge of the interval. -/
theorem backgroundField_increment (n : ℤ) (j : Fin N) :
    backgroundField N n j.succ - backgroundField N n j.castSucc = windingConn N n j := by
  simp only [backgroundField, Fin.val_succ, Fin.val_castSucc, windingConn, const]
  push_cast
  ring

/-- `φ⁽ⁿ⁾_N − φ⁽ⁿ⁾_0 = 2πn`. -/
theorem backgroundField_last_sub_zero (n : ℤ) :
    backgroundField N n (Fin.last N) - backgroundField N n 0 = 2 * Real.pi * n := by
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  simp only [backgroundField, Fin.val_last, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    sub_zero]
  field_simp

omit [NeZero N] in
/-- P1 Lem pairing (ii), in terms of the lift: `½ Σ_j (φ⁽ⁿ⁾_{j+1} − φ⁽ⁿ⁾_j)² = S[A⁽ⁿ⁾]`. -/
theorem backgroundField_action (n : ℤ) :
    (1 / 2) * ∑ j : Fin N, (backgroundField N n j.succ - backgroundField N n j.castSucc) ^ 2 =
      action (windingConn N n) := by
  simp only [backgroundField_increment, action]

/-! ### Lifted gauge transformations (P2 Def 6.9) -/

/-- The lifted gauge transformations: maps `θ : ℤ → ℝ` with `θ_{j+N} = θ_j + 2πw` for some
`w ∈ ℤ`, a group under pointwise addition. -/
def gaugeGroup (N : ℕ) : AddSubgroup (ℤ → ℝ) where
  carrier := {θ | ∃ w : ℤ, ∀ j : ℤ, θ (j + N) = θ j + 2 * Real.pi * w}
  add_mem' := by
    rintro θ θ' ⟨w, hw⟩ ⟨w', hw'⟩
    exact ⟨w + w', fun j => by simp only [Pi.add_apply, hw, hw']; push_cast; ring⟩
  zero_mem' := ⟨0, fun j => by simp⟩
  neg_mem' := by
    rintro θ ⟨w, hw⟩
    exact ⟨-w, fun j => by simp only [Pi.neg_apply, hw]; push_cast; ring⟩

omit [NeZero N] in
/-- The integer `w` in the periodicity condition is unique. -/
theorem periodicity_unique {θ : ℤ → ℝ} {w w' : ℤ}
    (hw : ∀ j : ℤ, θ (j + N) = θ j + 2 * Real.pi * w)
    (hw' : ∀ j : ℤ, θ (j + N) = θ j + 2 * Real.pi * w') : w = w' := by
  have h := (hw 0).symm.trans (hw' 0)
  have : (w : ℝ) = w' := by
    have hpi := Real.pi_pos
    nlinarith [h]
  exact_mod_cast this

/-- The winding number `w(θ)` of a lifted gauge transformation. -/
noncomputable def winding (θ : gaugeGroup N) : ℤ := θ.2.choose

omit [NeZero N] in
theorem winding_spec (θ : gaugeGroup N) (j : ℤ) :
    (θ : ℤ → ℝ) (j + N) = (θ : ℤ → ℝ) j + 2 * Real.pi * winding θ :=
  θ.2.choose_spec j

omit [NeZero N] in
theorem winding_eq_of {θ : gaugeGroup N} {w : ℤ}
    (hw : ∀ j : ℤ, (θ : ℤ → ℝ) (j + N) = (θ : ℤ → ℝ) j + 2 * Real.pi * w) : winding θ = w :=
  periodicity_unique (winding_spec θ) hw

omit [NeZero N] in
/-- **P2 Def 6.9.** `w(θ) = (θ_N − θ_0)/2π`, an integer. -/
theorem winding_eq_div (θ : gaugeGroup N) :
    (winding θ : ℝ) = ((θ : ℤ → ℝ) N - (θ : ℤ → ℝ) 0) / (2 * Real.pi) := by
  have h := winding_spec θ 0
  rw [zero_add] at h
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

/-- The winding number as a group homomorphism `𝒢 → ℤ`. -/
noncomputable def windingHom (N : ℕ) : gaugeGroup N →+ ℤ where
  toFun := winding
  map_zero' := winding_eq_of (θ := 0) (fun j => by simp)
  map_add' θ θ' := winding_eq_of fun j => by
    rw [AddSubgroup.coe_add, Pi.add_apply, Pi.add_apply, winding_spec θ, winding_spec θ']
    push_cast
    ring

omit [NeZero N] in
@[simp] theorem windingHom_apply (θ : gaugeGroup N) : windingHom N θ = winding θ := rfl

/-- The small gauge transformations: `𝒢_small = ker w`. -/
noncomputable def smallGauge (N : ℕ) : AddSubgroup (gaugeGroup N) := (windingHom N).ker

omit [NeZero N] in
/-- `θ_{j + tN} = θ_j + 2πwt` for every integer `t`. -/
theorem gauge_add_mul (θ : gaugeGroup N) (j t : ℤ) :
    (θ : ℤ → ℝ) (j + t * N) = (θ : ℤ → ℝ) j + 2 * Real.pi * winding θ * t := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show j + (t + 1) * N = j + t * N + N by ring, winding_spec, ih]
    push_cast; ring
  | pred t ih =>
    have h := winding_spec θ (j + (-t - 1) * N)
    rw [show j + (-t - 1) * N + N = j + -t * N by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- The winding-`m` lift `θ⁽ᵐ⁾_j = 2πmj/N`. -/
noncomputable def thetaM (N : ℕ) (m : ℤ) : ℤ → ℝ := fun j => 2 * Real.pi * m * j / N

theorem thetaM_periodic (m j : ℤ) :
    thetaM N m (j + N) = thetaM N m j + 2 * Real.pi * m := by
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  simp only [thetaM]
  push_cast
  field_simp

theorem thetaM_mem (m : ℤ) : thetaM N m ∈ gaugeGroup N := ⟨m, thetaM_periodic m⟩

/-- The splitting `ℤ → 𝒢`, `m ↦ θ⁽ᵐ⁾`. -/
noncomputable def thetaHom (N : ℕ) [NeZero N] : ℤ →+ gaugeGroup N where
  toFun m := ⟨thetaM N m, thetaM_mem m⟩
  map_zero' := by ext j; simp [thetaM]
  map_add' m m' := by ext j; simp only [thetaM, AddSubgroup.coe_add, Pi.add_apply]; push_cast; ring

theorem winding_thetaHom (m : ℤ) : winding (thetaHom N m) = m :=
  winding_eq_of (thetaM_periodic m)

/-- **P2 Prop 6.10 (surjectivity).** -/
theorem windingHom_surjective : Function.Surjective (windingHom N) :=
  fun m => ⟨thetaHom N m, winding_thetaHom m⟩

omit [NeZero N] in
/-- **P2 Prop 6.10.** Two gauge transformations differ by a small one iff they have the same
winding number. -/
theorem sub_mem_small_iff (θ θ' : gaugeGroup N) :
    θ - θ' ∈ smallGauge N ↔ winding θ = winding θ' := by
  rw [smallGauge, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  rfl

/-- **P2 Prop 6.10, P1 Lem large-gauge-charge at `X = C_N`.** `𝒢/𝒢_small ≅ ℤ` by the winding. -/
noncomputable def gaugeQuotientEquiv (N : ℕ) [NeZero N] : gaugeGroup N ⧸ smallGauge N ≃+ ℤ :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ windingHom_surjective

theorem gaugeQuotientEquiv_mk (θ : gaugeGroup N) :
    gaugeQuotientEquiv N (QuotientAddGroup.mk θ) = winding θ := rfl

/-- The class of `θ⁽ⁿ⁾` goes to `n`: the winding sectors are the elements of `𝒢/𝒢_small`. -/
theorem gaugeQuotientEquiv_thetaHom (n : ℤ) :
    gaugeQuotientEquiv N (QuotientAddGroup.mk (thetaHom N n)) = n := winding_thetaHom n

/-! ### The action on connections -/

/-- The increments `θ_{j+1} − θ_j` of a lift on the edges `j = 0, …, N−1`. -/
def incr (N : ℕ) (θ : ℤ → ℝ) : Fin N → ℝ := fun j => θ ((j : ℕ) + 1) - θ (j : ℕ)

/-- The gauge action `A_j ↦ A_j + i(θ_{j+1} − θ_j)`. -/
def gaugeAct (θ : ℤ → ℝ) (a : Fin N → ℝ) : Fin N → ℝ := a + incr N θ

omit [NeZero N] in
theorem sum_incr (θ : ℤ → ℝ) : ∑ j, incr N θ j = θ N - θ 0 := by
  simp only [incr]
  rw [Fin.sum_univ_eq_sum_range (fun i => θ ((i : ℤ) + 1) - θ i) N]
  have := Finset.sum_range_sub (fun i : ℕ => θ (i : ℤ)) N
  simpa using this

omit [NeZero N] in
theorem sum_incr_gauge (θ : gaugeGroup N) : ∑ j, incr N θ j = 2 * Real.pi * winding θ := by
  rw [sum_incr]
  have h := winding_spec θ 0
  rw [zero_add] at h
  rw [h]; ring

omit [NeZero N] in
/-- **P2 Prop 6.12.** Holonomy is invariant under every gauge transformation, small or large. -/
theorem hol_gaugeAct (θ : gaugeGroup N) (a : Fin N → ℝ) : hol (gaugeAct θ a) = hol a := by
  have h1 : hol (incr N θ) = 1 := by
    rw [hol, sum_incr_gauge, Circle.exp_two_pi_mul_int]
  rw [gaugeAct, hol_add, h1, mul_one]

/-- A small gauge transformation acts by an exact cochain `dφ`, with `φ_j = θ_j`. -/
theorem incr_small (θ : gaugeGroup N) (hθ : winding θ = 0) :
    incr N θ = incidence N ℝ *ᵥ fun j => (θ : ℤ → ℝ) (j : ℕ) := by
  rw [incidence_mulVec]
  funext j
  simp only [incr]
  congr 1
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (val_add_one_modEq j)
  have h := gauge_add_mul θ (((j + 1 : Fin N) : ℕ) : ℤ) t
  rw [hθ] at h
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at h
  rw [← h, show ((j : ℕ) : ℤ) + 1 = (((j + 1 : Fin N) : ℕ) : ℤ) + t * N by linarith]

@[simp] theorem coe_thetaHom (m : ℤ) : ((thetaHom N m : gaugeGroup N) : ℤ → ℝ) = thetaM N m := rfl

omit [NeZero N] in
theorem incr_thetaM (m : ℤ) : incr N (thetaM N m) = windingConn N m := by
  funext j
  simp only [incr, thetaM, windingConn, const]
  push_cast
  ring

/-- Every gauge transformation shifts the harmonic part of a connection by the winding
background: `θ · a = a + dφ + A⁽ʷ⁾` for some `φ`, with `w = w(θ)`. -/
theorem incr_eq_exact_add (θ : gaugeGroup N) :
    ∃ φ, incr N θ = incidence N ℝ *ᵥ φ + windingConn N (winding θ) := by
  set θ₀ : gaugeGroup N := θ - thetaHom N (winding θ)
  have h0 : winding θ₀ = 0 := by
    change windingHom N (θ - thetaHom N (winding θ)) = 0
    rw [map_sub, windingHom_apply, windingHom_apply, winding_thetaHom, sub_self]
  refine ⟨fun j => (θ₀ : ℤ → ℝ) (j : ℕ), ?_⟩
  rw [← incr_small θ₀ h0, ← incr_thetaM]
  funext j
  simp only [incr, θ₀, AddSubgroup.coe_sub, Pi.sub_apply, Pi.add_apply, coe_thetaHom]
  ring

/-- The harmonic part shifts by the winding background: `pr(θ·a) = pr(a) + A⁽ʷ⁽θ⁾⁾`. -/
theorem harmonicProj_gaugeAct (θ : gaugeGroup N) (a : Fin N → ℝ) :
    harmonicProj (gaugeAct θ a) = harmonicProj a + windingConn N (winding θ) := by
  obtain ⟨φ, hφ⟩ := incr_eq_exact_add θ
  rw [gaugeAct, hφ, map_add, map_add]
  have hex : harmonicProj (incidence N ℝ *ᵥ φ) = 0 := by
    rw [harmonicProj_apply]; funext j
    simp [const, mean, sum_incidence_mulVec]
  rw [hex, zero_add, windingConn, harmonicProj_apply (const N _), mean_const]

/-- Small gauge transformations do not move the harmonic part (P2 Rem 6.15). -/
theorem harmonicProj_gaugeAct_small (θ : gaugeGroup N) (hθ : winding θ = 0) (a : Fin N → ℝ) :
    harmonicProj (gaugeAct θ a) = harmonicProj a := by
  rw [harmonicProj_gaugeAct, hθ]
  funext j
  simp [windingConn, const]

/-! ### Harmonic-preserving gauge transformations (P2 Prop 6.11) -/

/-- The increments of a lift are periodic: `θ_{m+1} − θ_m` depends only on `m mod N`. -/
theorem increment_eq_incr (θ : gaugeGroup N) (m : ℤ) :
    (θ : ℤ → ℝ) (m + 1) - (θ : ℤ → ℝ) m =
      incr N θ ⟨(m % N).toNat, by
        have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
        have := Int.emod_nonneg m (Int.natCast_ne_zero.mpr (NeZero.ne N))
        omega⟩ := by
  have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr (NeZero.ne N))
  simp only [incr]
  rw [Int.toNat_of_nonneg hnn]
  have hm : m = m % N + (m / N) * N := (Int.emod_add_ediv_mul m N).symm
  have h1 := gauge_add_mul θ (m % N) (m / N)
  have h2 := gauge_add_mul θ (m % N + 1) (m / N)
  rw [← hm] at h1
  rw [show m % N + 1 + m / N * N = m + 1 by omega] at h2
  rw [h1, h2]; ring

theorem harmonic_iff_const (a : Fin N → ℝ) :
    (incidence N ℝ)ᵀ *ᵥ a = 0 ↔ ∃ c, a = const N c :=
  incidence_transpose_mulVec_eq_zero_iff a

/-- **P2 Prop 6.11.** A gauge transformation maps every harmonic connection `A(t)` to a harmonic
connection iff its increments are constant, i.e. `θ_j = θ_0 + jδ` for a fixed `δ`. -/
theorem harmonic_preserving_iff (θ : gaugeGroup N) :
    (∀ t : ℝ, (incidence N ℝ)ᵀ *ᵥ gaugeAct θ (const N t) = 0) ↔
      ∃ δ : ℝ, ∀ j : ℤ, (θ : ℤ → ℝ) j = (θ : ℤ → ℝ) 0 + j * δ := by
  simp_rw [harmonic_iff_const]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h 0
    have hinc : ∀ j : Fin N, incr N θ j = c := by
      intro j
      have := congrFun hc j
      simpa [gaugeAct, const] using this
    have hstep : ∀ m : ℤ, (θ : ℤ → ℝ) (m + 1) = (θ : ℤ → ℝ) m + c := by
      intro m
      have := increment_eq_incr θ m
      rw [hinc] at this
      linarith
    refine ⟨c, fun j => ?_⟩
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hstep, ih]; push_cast; ring
    | pred i ih =>
      have := hstep (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih] at this
      push_cast at this ⊢; linarith
  · rintro ⟨δ, hδ⟩ t
    refine ⟨t + δ, funext fun j => ?_⟩
    simp only [gaugeAct, incr, const, Pi.add_apply]
    rw [hδ (((j : ℕ) : ℤ) + 1), hδ ((j : ℕ) : ℤ)]
    push_cast; ring

/-- **P2 Prop 6.11, the increment.** If `θ_j = θ_0 + jδ` then `δ = 2πw(θ)/N`. -/
theorem harmonic_preserving_delta (θ : gaugeGroup N) {δ : ℝ}
    (hδ : ∀ j : ℤ, (θ : ℤ → ℝ) j = (θ : ℤ → ℝ) 0 + j * δ) :
    δ = 2 * Real.pi * winding θ / N := by
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  have h := winding_spec θ 0
  rw [zero_add, hδ N] at h
  push_cast at h
  field_simp
  linarith

/-- **P2 Prop 6.11, eq. (gauge-action).** `θ · A(t) = A(t + 2πw(θ)/N)`. -/
theorem harmonic_preserving_act (θ : gaugeGroup N) {δ : ℝ}
    (hδ : ∀ j : ℤ, (θ : ℤ → ℝ) j = (θ : ℤ → ℝ) 0 + j * δ) (t : ℝ) :
    gaugeAct θ (const N t) = const N (t + 2 * Real.pi * winding θ / N) := by
  rw [← harmonic_preserving_delta θ hδ]
  funext j
  simp only [gaugeAct, incr, const, Pi.add_apply]
  rw [hδ (((j : ℕ) : ℤ) + 1), hδ ((j : ℕ) : ℤ)]
  push_cast; ring

omit [NeZero N] in
/-- **P2 Prop 6.11, the family.** `θ⁽ᵐ⁾` is harmonic-preserving with winding `m`, and
`m ↦ θ⁽ᵐ⁾` is an injective homomorphism splitting `w`. -/
theorem thetaM_harmonic_preserving (m : ℤ) :
    ∀ j : ℤ, thetaM N m j = thetaM N m 0 + j * (2 * Real.pi * m / N) := by
  intro j; simp only [thetaM]; ring

theorem thetaHom_injective : Function.Injective (thetaHom N) := by
  intro m m' h
  rw [← winding_thetaHom (N := N) m, ← winding_thetaHom (N := N) m', h]

theorem windingHom_comp_thetaHom : (windingHom N).comp (thetaHom N) = AddMonoidHom.id ℤ := by
  ext; simp [winding_thetaHom]

theorem thetaM_act_const (m : ℤ) (t : ℝ) :
    gaugeAct (thetaM N m) (const N t) = const N (t + 2 * Real.pi * m / N) := by
  have := harmonic_preserving_act (thetaHom N m) (thetaM_harmonic_preserving m) t
  rwa [winding_thetaHom] at this

/-! ### The large gauge exact sequence (P2 Thm 6.13) -/

/-- `ℤ → ℋ¹⊗𝔲(1) ≅ ℝ`, `n ↦ A⁽ⁿ⁾`, i.e. `n ↦ 2πn/N`. -/
noncomputable def sectorHom (N : ℕ) : ℤ →+ ℝ :=
  (AddMonoidHom.mulRight (2 * Real.pi / N)).comp (Int.castAddHom ℝ)

omit [NeZero N] in
theorem sectorHom_apply (n : ℤ) : sectorHom N n = 2 * Real.pi * n / N := by
  simp [sectorHom]; ring

omit [NeZero N] in
theorem const_sectorHom (n : ℤ) : const N (sectorHom N n) = windingConn N n := by
  rw [sectorHom_apply]; rfl

/-- `Hol : ℋ¹⊗𝔲(1) ≅ ℝ → U(1)`, `t ↦ e^{iNt}`. -/
noncomputable def holHom (N : ℕ) : ℝ →+ Additive Circle :=
  Circle.expHom.comp (AddMonoidHom.mulLeft (N : ℝ))

omit [NeZero N] in
theorem holHom_apply (t : ℝ) : Additive.toMul (holHom N t) = Circle.exp (N * t) := rfl

omit [NeZero N] in
theorem holHom_eq_hol (t : ℝ) : Additive.toMul (holHom N t) = hol (const N t) := by
  rw [holHom_apply, hol_const]

theorem holHom_eq_zero_iff (t : ℝ) : holHom N t = 0 ↔ ∃ n : ℤ, t = sectorHom N n := by
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  change Circle.exp (N * t) = 1 ↔ _
  rw [Circle.exp_eq_one]
  refine exists_congr fun n => ?_
  rw [sectorHom_apply]
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

theorem sectorHom_injective : Function.Injective (sectorHom N) := by
  intro m n h
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  rw [sectorHom_apply, sectorHom_apply] at h
  have : (m : ℝ) = n := by
    field_simp at h
    nlinarith [Real.pi_pos]
  exact_mod_cast this

theorem holHom_surjective : Function.Surjective (holHom N) := by
  intro z
  obtain ⟨s, hs⟩ := Circle.exp_surjective (Additive.toMul z)
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  refine ⟨s / N, ?_⟩
  apply Additive.toMul.injective
  rw [holHom_apply, mul_div_cancel₀ _ hN, hs]

/-- **P2 Thm 6.13 (Large Gauge Exact Sequence).** `0 → ℤ → ℋ¹⊗𝔲(1) → U(1) → 1` is exact:
`n ↦ A⁽ⁿ⁾` is injective, its image is `ker Hol`, and `Hol` is surjective. -/
theorem large_gauge_exact :
    Function.Injective (sectorHom N) ∧ (sectorHom N).range = (holHom N).ker ∧
      Function.Surjective (holHom N) := by
  refine ⟨sectorHom_injective, ?_, holHom_surjective⟩
  ext t
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, holHom_eq_zero_iff]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

omit [NeZero N] in
/-- **P2 Thm 6.13, the covering sequence.** Under `τ = Nt/2π`, `Hol(t) = exp_{2π}(τ) = e^{2πiτ}`,
and `A⁽ⁿ⁾` has `τ = n`. -/
theorem holHom_covering (t : ℝ) :
    Additive.toMul (holHom N t) = Circle.exp (2 * Real.pi * (N * t / (2 * Real.pi))) := by
  rw [holHom_apply, mul_div_cancel₀ _ (by positivity)]

theorem tau_sectorHom (n : ℤ) : (N : ℝ) * sectorHom N n / (2 * Real.pi) = n := by
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  rw [sectorHom_apply]
  field_simp

/-- In terms of harmonic connections: a harmonic connection has trivial holonomy iff it is a
winding background `A⁽ⁿ⁾`. -/
theorem hol_eq_one_iff_windingConn (t : ℝ) :
    hol (const N t) = 1 ↔ ∃ n : ℤ, const N t = windingConn N n := by
  rw [← holHom_eq_hol]
  change holHom N t = 0 ↔ _
  rw [holHom_eq_zero_iff]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, const_sectorHom n⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrFun hn 0
    rw [← const_sectorHom] at this
    exact this

/-! ### Discretization by large gauge equivalence (P2 Cor 6.14) -/

theorem ker_holHom : (holHom N).ker = AddSubgroup.zmultiples (2 * Real.pi / N) := by
  ext t
  rw [AddMonoidHom.mem_ker, holHom_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun n => ?_
  rw [sectorHom_apply, zsmul_eq_mul]
  constructor
  · intro h; rw [h]; ring
  · intro h; rw [← h]; ring

/-- **P2 Cor 6.14.** The quotient of `ℋ¹⊗𝔲(1) ≅ ℝ` by the translations `t ↦ t + 2πm/N` of the
harmonic-preserving subgroup `{θ⁽ᵐ⁾}` is `U(1)`, by the holonomy. -/
noncomputable def harmonicQuotientEquiv (N : ℕ) [NeZero N] :
    ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi / N) ≃+ Additive Circle :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_holHom.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ holHom_surjective)

/-- Two harmonic connections lie in the same orbit of `{θ⁽ᵐ⁾}` iff they have the same holonomy. -/
theorem same_orbit_iff_hol (s t : ℝ) :
    (∃ m : ℤ, gaugeAct (thetaM N m) (const N s) = const N t) ↔
      hol (const N s) = hol (const N t) := by
  have hN : (N : ℝ) ≠ 0 := natCast_pos_R.ne'
  simp_rw [thetaM_act_const]
  rw [hol_const, hol_const, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have := congrFun hm 0
    simp only [const] at this
    refine ⟨-m, ?_⟩
    rw [← this]; push_cast; field_simp; ring
  · rintro ⟨m, hm⟩
    refine ⟨-m, funext fun _ => ?_⟩
    simp only [const]
    have : t = s - 2 * Real.pi * m / N := by
      field_simp; linarith
    rw [this]; push_cast; ring

/-- The orbit of the trivial connection `A⁽⁰⁾ = 0` under `{θ⁽ᵐ⁾}` is the set of winding sectors
`A⁽ⁿ⁾`, which is `ker Hol` on harmonic connections. -/
theorem orbit_zero_iff (t : ℝ) :
    (∃ m : ℤ, gaugeAct (thetaM N m) (const N 0) = const N t) ↔
      ∃ n : ℤ, const N t = windingConn N n := by
  rw [same_orbit_iff_hol, hol_const, mul_zero, Circle.exp_zero, eq_comm,
    hol_eq_one_iff_windingConn]

/-- The flat `U(1)` moduli `Hom(ℤ, U(1)) ≅ U(1)` (with `π₁ ≅ ℤ`). -/
noncomputable def flatModuliEquiv : (Multiplicative ℤ →* Circle) ≃ Circle :=
  (zpowersHom Circle).symm

/-! ### P1 Lem pairing (i) -/

/-- The vertex values `g⁽ᵐ⁾_j = e^{iθ⁽ᵐ⁾_j}` of the winding-`m` lift. -/
noncomputable def gM (N : ℕ) (m : ℤ) (j : Fin N) : ℂ :=
  Complex.exp ((thetaM N m (j : ℕ) : ℝ) * Complex.I)

/-- **P1 Lem pairing (i).** `g⁽ᵐ⁾ = √N ψ_m`. -/
theorem gM_eq_sqrt_mul_psi (m : ℤ) : gM N m = fun j => (Real.sqrt N : ℂ) * psi m j := by
  funext j
  have hN : (N : ℂ) ≠ 0 := natCast_ne_zero_C
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact natCast_pos_R
  rw [gM, psi, chi, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  congr 1
  simp only [thetaM]
  push_cast
  ring

/-- `g⁽ᵐ⁾` depends on `m` only modulo `N`: `g⁽ᵐ⁾ = g⁽ᵐ'⁾` iff `m ≡ m' (mod N)`. -/
theorem gM_eq_iff (m m' : ℤ) : gM N m = gM N m' ↔ m ≡ m' [ZMOD N] := by
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact natCast_pos_R
  have hpsi : gM N m = gM N m' ↔ psi (N := N) m = psi m' := by
    rw [gM_eq_sqrt_mul_psi, gM_eq_sqrt_mul_psi]
    constructor
    · intro h; funext j
      exact mul_left_cancel₀ hs (congrFun h j)
    · intro h; rw [h]
  rw [hpsi]
  constructor
  · intro h
    have h1 := herm_psi (N := N) m m'
    rw [← h, herm_psi] at h1
    by_contra hne
    simp [hne] at h1
  · exact psi_modEq

/-- The pairing is faithful on `|m| < N/2`. -/
theorem gM_injective_of_abs_lt {m m' : ℤ} (hm : 2 * |m| < N) (hm' : 2 * |m'| < N)
    (h : gM N m = gM N m') : m = m' := by
  have hd := Int.ModEq.dvd ((gM_eq_iff m m').mp h)
  have : m' - m = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
    have := abs_sub m' m
    rw [abs_lt]; constructor <;> cases abs_cases m <;> cases abs_cases m' <;> omega)
  omega

end SRFormal.U1
