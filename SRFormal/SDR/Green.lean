/-
# Finite Green's operators (P2 Lem "Finite Green's Operators", Lem "Commutation")

For a linear map `T : X → Y` between finite-dimensional real inner product spaces, put
`Δ = T†T`, `ℋ = ker T` and `pr` the orthogonal projection onto `ℋ`. Then `Δ + pr` is invertible
and the Green's operator `G := (Δ + pr)⁻¹ − pr` is symmetric with `GΔ = ΔG = id − pr`.
Moreover `T G_T = G_{T†} T`, where `G_{T†}` is built from `Δ' = T T†` and `ker T†`.

On a graph, `T = d` gives `G₀` (with `Δ₀ = d*d`, `ℋ⁰ = ker d`) and `T = d*` gives `G₁`
(with `Δ₁ = dd*`, `ℋ¹ = ker d*`); see `SRFormal.SDR.Graph`.
-/
import Mathlib

namespace SRFormal.DEC

open LinearMap
open scoped InnerProductSpace

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (T : X →ₗ[ℝ] Y)

/-- The Laplacian `Δ = T†T`. -/
noncomputable def lap : X →ₗ[ℝ] X := T.adjoint ∘ₗ T

/-- The orthogonal projection onto the harmonic space `ker T`, as an endomorphism. -/
noncomputable def harm : X →ₗ[ℝ] X := (LinearMap.ker T).starProjection.toLinearMap

variable {T}

omit [FiniteDimensional ℝ Y] in
theorem harm_apply_mem (x : X) : harm T x ∈ LinearMap.ker T :=
  (LinearMap.ker T).starProjection_apply_mem x

omit [FiniteDimensional ℝ Y] in
theorem T_harm (x : X) : T (harm T x) = 0 := harm_apply_mem x

omit [FiniteDimensional ℝ Y] in
theorem harm_eq_self {x : X} (hx : T x = 0) : harm T x = x :=
  (Submodule.starProjection_eq_self_iff).mpr hx

omit [FiniteDimensional ℝ Y] in
theorem harm_harm (x : X) : harm T (harm T x) = harm T x := harm_eq_self (T_harm x)

/-- `T†y ⟂ ker T`. -/
theorem adjoint_mem_orthogonal (y : Y) : T.adjoint y ∈ (LinearMap.ker T)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  rw [LinearMap.adjoint_inner_left, LinearMap.mem_ker.mp hu, inner_zero_right]

theorem harm_adjoint (y : Y) : harm T (T.adjoint y) = 0 :=
  ((LinearMap.ker T).starProjection_apply_eq_zero_iff).mpr (adjoint_mem_orthogonal y)

theorem lap_harm (x : X) : lap T (harm T x) = 0 := by
  simp [lap, T_harm]

theorem harm_lap (x : X) : harm T (lap T x) = 0 := harm_adjoint (T x)

theorem inner_lap_self (x : X) : ⟪lap T x, x⟫_ℝ = ‖T x‖ ^ 2 := by
  rw [lap, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

theorem lap_eq_zero_iff (x : X) : lap T x = 0 ↔ T x = 0 := by
  constructor
  · intro h
    have := inner_lap_self (T := T) x
    rw [h, inner_zero_left] at this
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T x)])
  · intro h; simp [lap, h]

/-- `ker Δ = ker T`. -/
theorem ker_lap : LinearMap.ker (lap T) = LinearMap.ker T := by
  ext x; exact lap_eq_zero_iff x

theorem lap_isSymmetric : (lap T).IsSymmetric := by
  intro x y
  rw [lap, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

omit [FiniteDimensional ℝ Y] in
theorem harm_isSymmetric : (harm T).IsSymmetric :=
  (LinearMap.ker T).starProjection_isSymmetric

theorem lapHarm_injective : Function.Injective (lap T + harm T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : harm T x = 0 := by
    have := congrArg (harm T) hx
    simpa [harm_lap, harm_harm] using this
  have h2 : lap T x = 0 := by simpa [h1] using hx
  rw [← harm_eq_self ((lap_eq_zero_iff x).mp h2), h1]

/-- `Δ + pr` is invertible. -/
noncomputable def lapHarmEquiv (T : X →ₗ[ℝ] Y) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofInjectiveEndo (lap T + harm T) lapHarm_injective

theorem lapHarmEquiv_apply (x : X) : lapHarmEquiv T x = lap T x + harm T x := rfl

/-- The **Green's operator** `G = (Δ + pr)⁻¹ − pr`. -/
noncomputable def green (T : X →ₗ[ℝ] Y) : X →ₗ[ℝ] X :=
  (lapHarmEquiv T).symm.toLinearMap - harm T

theorem green_apply (x : X) : green T x = (lapHarmEquiv T).symm x - harm T x := rfl

theorem inv_harm (x : X) : (lapHarmEquiv T).symm (harm T x) = harm T x := by
  rw [LinearEquiv.symm_apply_eq, lapHarmEquiv_apply, lap_harm, harm_harm, zero_add]

theorem harm_inv (x : X) : harm T ((lapHarmEquiv T).symm x) = harm T x := by
  conv_rhs => rw [← (lapHarmEquiv T).apply_symm_apply x]
  rw [lapHarmEquiv_apply, map_add, harm_lap, harm_harm, zero_add]

theorem lap_eq (x : X) : lap T x = lapHarmEquiv T x - harm T x := by
  rw [lapHarmEquiv_apply]; abel

/-- **P2 Lem "Finite Green's Operators"**: `GΔ = id − pr`. -/
theorem green_lap (x : X) : green T (lap T x) = x - harm T x := by
  rw [green_apply, lap_eq, map_sub, LinearEquiv.symm_apply_apply, inv_harm, map_sub,
    harm_harm, lapHarmEquiv_apply, map_add, harm_lap, harm_harm, zero_add]
  abel

/-- **P2 Lem "Finite Green's Operators"**: `ΔG = id − pr`. -/
theorem lap_green (x : X) : lap T (green T x) = x - harm T x := by
  rw [lap_eq, green_apply, map_sub, LinearEquiv.apply_symm_apply, map_sub, harm_inv, harm_harm,
    lapHarmEquiv_apply (harm T x), lap_harm, zero_add, harm_harm]
  abel

theorem harm_green (x : X) : harm T (green T x) = 0 := by
  rw [green_apply, map_sub, harm_inv, harm_harm, sub_self]

theorem green_harm (x : X) : green T (harm T x) = 0 := by
  rw [green_apply, inv_harm, harm_harm, sub_self]

theorem inv_isSymmetric : ((lapHarmEquiv T).symm.toLinearMap).IsSymmetric := by
  intro x y
  have hM : (lap T + harm T).IsSymmetric := lap_isSymmetric.add harm_isSymmetric
  set u := (lapHarmEquiv T).symm x
  set v := (lapHarmEquiv T).symm y
  have hx : x = (lap T + harm T) u := ((lapHarmEquiv T).apply_symm_apply x).symm
  have hy : y = (lap T + harm T) v := ((lapHarmEquiv T).apply_symm_apply y).symm
  change ⟪u, y⟫_ℝ = ⟪x, v⟫_ℝ
  rw [hx, hy, hM u v]

/-- **P2 Lem "Finite Green's Operators"**: `G` is symmetric. -/
theorem green_isSymmetric : (green T).IsSymmetric :=
  inv_isSymmetric.sub harm_isSymmetric

/-- The Green's operator maps into `(ker T)ᗮ`. -/
theorem green_mem_orthogonal (x : X) : green T x ∈ (LinearMap.ker T)ᗮ :=
  ((LinearMap.ker T).starProjection_apply_eq_zero_iff).mp (harm_green x)

/-! ### Commutation -/

theorem lap_adjoint_eq (y : Y) : lap T.adjoint y = T (T.adjoint y) := by
  simp [lap, LinearMap.adjoint_adjoint]

/-- `T x ⟂ ker T†`. -/
theorem harm_adjoint_T (x : X) : harm T.adjoint (T x) = 0 := by
  have := harm_adjoint (T := T.adjoint) x
  rwa [LinearMap.adjoint_adjoint] at this

theorem T_lapHarm (x : X) : T (lapHarmEquiv T x) = lapHarmEquiv T.adjoint (T x) := by
  rw [lapHarmEquiv_apply, lapHarmEquiv_apply, map_add, T_harm, add_zero, lap_adjoint_eq,
    harm_adjoint_T, add_zero, lap, LinearMap.comp_apply]

/-- **P2 Lem "Commutation"**: `T G_T = G_{T†} T`, i.e. `d G₀ = G₁ d`. -/
theorem T_green (x : X) : T (green T x) = green T.adjoint (T x) := by
  have key : T ((lapHarmEquiv T).symm x) = (lapHarmEquiv T.adjoint).symm (T x) := by
    rw [LinearEquiv.eq_symm_apply, ← T_lapHarm, LinearEquiv.apply_symm_apply]
  rw [green_apply, green_apply, map_sub, T_harm, sub_zero, key, harm_adjoint_T, sub_zero]

/-- **P2 Lem "Commutation"**, second form: `T† G_{T†} = G_T T†`, i.e. `d* G₁ = G₀ d*`. -/
theorem adjoint_green (y : Y) : T.adjoint (green T.adjoint y) = green T (T.adjoint y) := by
  have := T_green (T := T.adjoint) y
  rwa [LinearMap.adjoint_adjoint] at this

end SRFormal.DEC
