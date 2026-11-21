/-
# Two-term retracts and the antifield-doubled BV complex (P2 §6.4–6.6, abstractly)

A `TwoTermRetract C F` is the data of P2's DEC-level SDR in abstract form: finite-dimensional
real inner product spaces `C` (ghosts) and `F` (fields), a map `d : C → F`, a subspace
`H ⊆ F` (harmonic fields, with orthogonal projection `pr`), and a homotopy `K : F → C` with

* `d K = id − pr`,  `K d = id`,  `K = 0` on `H`,  `pr d = 0`.

Both the Hodge propagator on a finite directed graph (`SRFormal.SDR.Graph`) and the forward
propagator on `C_N` (`SRFormal.SDR.Forward`) are instances.

From this data:
* the un-doubled complex `A = C ⊕ F` (degrees `−1, 0`), `Q(c, A) = (0, dc)`, with the SDR onto
  `B = H` given by `i a = (0, a)`, `p(c, A) = pr A`, `K(c, A) = (KA, 0)`;
* the doubled complex `A^BV = C ⊕ F ⊕ F ⊕ C` (degrees `−1, 0, 1, 2`, eq. (bv-complex)),
  `Q_BV(c, A, A‡, c‡) = (0, dc, 0, d†A‡)` (eq. (Qbv)), with the SDR onto `B^BV = H ⊕ H`
  (zero differential) given by `i(a, a‡) = (0, a, a‡, 0)`, `p = (pr A, pr A‡)`,
  `K^BV = (KA, 0, K†c‡, 0)` (eq. (extended-sdr-data), with `K†` the transpose of `K`);
* nilpotency, the cohomology `H⁻¹ = H² = 0`, `H⁰ ≅ H¹ ≅ H`;
* the gauge-fixing operator `Q^GF = (d†A, 0, dc‡, 0)` and `[Q_BV, Q^GF] = (d†d, dd†, dd†, d†d)`;
* `Q_BV` is the Hamiltonian vector field of `S_BV = ⟨A‡, dc⟩`.
-/
import SRFormal.SDR.Basic

namespace SRFormal.DEC

open LinearMap InnerProductSpace
open scoped InnerProductSpace

variable {C F : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The data of a DEC-level strong deformation retract of a two-term complex `C → F` onto a
subspace `H` of `F`. -/
structure TwoTermRetract (C F : Type*)
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] where
  d : C →ₗ[ℝ] F
  H : Submodule ℝ F
  K : F →ₗ[ℝ] C
  dK : ∀ a, d (K a) = a - H.starProjection a
  Kd : ∀ c, K (d c) = c
  KH : ∀ h ∈ H, K h = 0
  prd : ∀ c, H.starProjection (d c) = 0

namespace TwoTermRetract

variable (R : TwoTermRetract C F)

/-! ### Consequences for the transposes -/

theorem adjK_adjd (a : F) : R.K.adjoint (R.d.adjoint a) = a - R.H.starProjection a := by
  refine ext_inner_right ℝ fun b => ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, R.dK, inner_sub_right,
    inner_sub_left, ← Submodule.inner_starProjection_left_eq_right]

theorem adjd_adjK (c : C) : R.d.adjoint (R.K.adjoint c) = c := by
  refine ext_inner_right ℝ fun b => ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, R.Kd]

theorem pr_adjK (c : C) : R.H.starProjection (R.K.adjoint c) = 0 := by
  refine ext_inner_right ℝ fun b => ?_
  rw [Submodule.inner_starProjection_left_eq_right, LinearMap.adjoint_inner_left,
    R.KH _ (R.H.starProjection_apply_mem b), inner_zero_right, inner_zero_left]

theorem adjd_harm {h : F} (hh : h ∈ R.H) : R.d.adjoint h = 0 := by
  refine ext_inner_right ℝ fun c => ?_
  rw [LinearMap.adjoint_inner_left, inner_zero_left,
    ← (Submodule.starProjection_eq_self_iff).mpr hh,
    Submodule.inner_starProjection_left_eq_right, R.prd, inner_zero_right]

theorem proj_d (c : C) : R.H.orthogonalProjectionOnto (R.d c) = 0 := by
  apply Subtype.ext
  rw [← Submodule.starProjection_apply, R.prd]; rfl

theorem proj_harm (h : R.H) : R.H.orthogonalProjectionOnto (h : F) = h :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self h

theorem proj_adjK (c : C) : R.H.orthogonalProjectionOnto (R.K.adjoint c) = 0 := by
  apply Subtype.ext
  rw [← Submodule.starProjection_apply, R.pr_adjK]; rfl

/-! ### The un-doubled complex `C ⊕ F` -/

/-- `Q(c, A) = (0, dc)`. -/
noncomputable def Q : C × F →ₗ[ℝ] C × F where
  toFun x := (0, R.d x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- `i a = (0, a)`. -/
noncomputable def incl : R.H →ₗ[ℝ] C × F where
  toFun h := (0, h)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- `p(c, A) = pr A`. -/
noncomputable def proj : C × F →ₗ[ℝ] R.H :=
  R.H.orthogonalProjectionOnto.toLinearMap ∘ₗ LinearMap.snd ℝ C F

/-- `K(c, A) = (KA, 0)`. -/
noncomputable def homot : C × F →ₗ[ℝ] C × F where
  toFun x := (R.K x.2, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

@[simp] theorem Q_apply (x : C × F) : R.Q x = (0, R.d x.1) := rfl
@[simp] theorem incl_apply (h : R.H) : R.incl h = (0, (h : F)) := rfl
@[simp] theorem proj_apply (x : C × F) : R.proj x = R.H.orthogonalProjectionOnto x.2 := rfl
@[simp] theorem homot_apply (x : C × F) : R.homot x = (R.K x.2, 0) := rfl

/-- **The un-doubled SDR** `(C ⊕ F, H, i, p, K)`. -/
noncomputable def sdr : SDR (R := ℝ) R.Q (0 : R.H →ₗ[ℝ] R.H) where
  i := R.incl
  p := R.proj
  K := R.homot
  dA_sq := LinearMap.ext fun x => by ext <;> simp
  dB_sq := by simp
  i_chain := LinearMap.ext fun x => by ext <;> simp
  p_chain := LinearMap.ext fun x => by simp [R.proj_d]
  p_i := LinearMap.ext fun x => by simp [R.proj_harm]
  homotopy := LinearMap.ext fun x => by
    ext
    · simp [R.Kd]
    · simp [R.dK]
  K_i := LinearMap.ext fun x => by ext <;> simp [R.KH _ x.2]
  p_K := LinearMap.ext fun x => by simp
  K_K := LinearMap.ext fun x => by ext <;> simp

/-! ### The doubled complex `C ⊕ F ⊕ F ⊕ C` -/

/-- **eq. (Qbv)**: `Q_BV(c, A, A‡, c‡) = (0, dc, 0, d†A‡)`. -/
noncomputable def QBV : C × F × F × C →ₗ[ℝ] C × F × F × C where
  toFun x := (0, R.d x.1, 0, R.d.adjoint x.2.2.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- `i^BV(a, a‡) = (0, a, a‡, 0)`. -/
noncomputable def inclBV : R.H × R.H →ₗ[ℝ] C × F × F × C where
  toFun h := (0, (h.1 : F), (h.2 : F), 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- `p^BV(c, A, A‡, c‡) = (pr A, pr A‡)`. -/
noncomputable def projBV : C × F × F × C →ₗ[ℝ] R.H × R.H where
  toFun x := (R.H.orthogonalProjectionOnto x.2.1, R.H.orthogonalProjectionOnto x.2.2.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- `K^BV(c, A, A‡, c‡) = (KA, 0, K†c‡, 0)`. -/
noncomputable def homotBV : C × F × F × C →ₗ[ℝ] C × F × F × C where
  toFun x := (R.K x.2.1, 0, R.K.adjoint x.2.2.2, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

@[simp] theorem QBV_apply (x : C × F × F × C) :
    R.QBV x = (0, R.d x.1, 0, R.d.adjoint x.2.2.1) := rfl
@[simp] theorem inclBV_apply (h : R.H × R.H) : R.inclBV h = (0, (h.1 : F), (h.2 : F), 0) := rfl
@[simp] theorem projBV_apply (x : C × F × F × C) :
    R.projBV x = (R.H.orthogonalProjectionOnto x.2.1, R.H.orthogonalProjectionOnto x.2.2.1) := rfl
@[simp] theorem homotBV_apply (x : C × F × F × C) :
    R.homotBV x = (R.K x.2.1, 0, R.K.adjoint x.2.2.2, 0) := rfl

/-- **P2 Prop "Nilpotency"**: `Q_BV² = 0`. -/
theorem QBV_sq : R.QBV ∘ₗ R.QBV = 0 := LinearMap.ext fun x => by ext <;> simp

/-- **P2 Thm "Antifield-Doubled DEC-Level SDR"**. -/
noncomputable def sdrBV : SDR (R := ℝ) R.QBV (0 : R.H × R.H →ₗ[ℝ] R.H × R.H) where
  i := R.inclBV
  p := R.projBV
  K := R.homotBV
  dA_sq := R.QBV_sq
  dB_sq := by simp
  i_chain := LinearMap.ext fun x => by ext <;> simp [R.adjd_harm x.2.2]
  p_chain := LinearMap.ext fun x => by ext <;> simp [R.proj_d]
  p_i := LinearMap.ext fun x => by ext <;> simp [R.proj_harm]
  homotopy := LinearMap.ext fun x => by
    ext
    · simp [R.Kd]
    · simp [R.dK]
    · simp [R.adjK_adjd]
    · simp [R.adjd_adjK]
  K_i := LinearMap.ext fun x => by ext <;> simp [R.KH _ x.1.2]
  p_K := LinearMap.ext fun x => by ext <;> simp [R.proj_adjK]
  K_K := LinearMap.ext fun x => by ext <;> simp

/-- The un-doubled complex is the sub-complex `A‡ = c‡ = 0` of the doubled one: the inclusion
`(c, A) ↦ (c, A, 0, 0)` intertwines `Q`, `K` and `p`, and `i^BV(a, 0)` is the image of `i a`. -/
noncomputable def restrictBV : C × F →ₗ[ℝ] C × F × F × C where
  toFun x := (x.1, x.2, 0, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem restrict_Q (x : C × F) : restrictBV (R.Q x) = R.QBV (restrictBV x) := by
  ext <;> simp [restrictBV]

theorem restrict_homot (x : C × F) : restrictBV (R.homot x) = R.homotBV (restrictBV x) := by
  ext <;> simp [restrictBV]

theorem projBV_restrict (x : C × F) : R.projBV (restrictBV x) = (R.proj x, 0) := by
  ext <;> simp [restrictBV]

theorem inclBV_zero (h : R.H) : R.inclBV (h, 0) = restrictBV (R.incl h) := by
  ext <;> simp [restrictBV]

/-! ### Cohomology (P2 Prop "Cohomology")

The degree components of `Q_BV` are `d : C → F` (degree `−1 → 0`), `0` (`0 → 1`),
`d† : F → C` (`1 → 2`) and `0` (`2 → 3`). So `H⁻¹ = ker d`, `H⁰ = F ⧸ im d`, `H¹ = ker d†` and
`H² = C ⧸ im d†`. -/

theorem QBV_degree_components (c : C) (a a' : F) (c' : C) :
    R.QBV (c, 0, 0, 0) = (0, R.d c, 0, 0) ∧ R.QBV (0, a, 0, 0) = 0 ∧
      R.QBV (0, 0, a', 0) = (0, 0, 0, R.d.adjoint a') ∧ R.QBV (0, 0, 0, c') = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- `H⁻¹ = 0`: `d` is injective. -/
theorem ker_d : LinearMap.ker R.d = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro c hc
  rw [← R.Kd c, hc, map_zero]

theorem range_d : LinearMap.range R.d = R.Hᗮ := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact (R.H.starProjection_apply_eq_zero_iff).mp (R.prd c)
  · intro x hx
    have hp : R.H.starProjection x = 0 := (R.H.starProjection_apply_eq_zero_iff).mpr hx
    exact ⟨R.K x, by rw [R.dK, hp, sub_zero]⟩

/-- `H⁰ = F ⧸ im d ≅ H`. -/
noncomputable def H0Equiv : (F ⧸ LinearMap.range R.d) ≃ₗ[ℝ] R.H :=
  (Submodule.quotEquivOfEq _ _ R.range_d).trans
    (Submodule.quotientEquivOfIsCompl R.Hᗮ R.H
      (Submodule.isCompl_orthogonal (K := R.H)).symm)

/-- `H¹ = ker d† = H`. -/
theorem ker_adjd : LinearMap.ker R.d.adjoint = R.H := by
  apply le_antisymm
  · intro a ha
    have := R.adjK_adjd a
    rw [LinearMap.mem_ker.mp ha, map_zero] at this
    exact (Submodule.starProjection_eq_self_iff).mp (sub_eq_zero.mp this.symm).symm
  · intro h hh
    exact R.adjd_harm hh

/-- `H² = C ⧸ im d† = 0`: `d†` is surjective. -/
theorem range_adjd : LinearMap.range R.d.adjoint = ⊤ :=
  LinearMap.range_eq_top.mpr fun c => ⟨R.K.adjoint c, R.adjd_adjK c⟩

theorem H2_subsingleton : Subsingleton (C ⧸ LinearMap.range R.d.adjoint) := by
  rw [R.range_adjd]; infer_instance

theorem Hneg1_eq_bot : LinearMap.ker R.d = ⊥ := R.ker_d

/-! ### The gauge-fixing operator (P2 Def "complex A", Rem "Consistency") -/

/-- `Q^GF(c, A, A‡, c‡) = (d†A, 0, dc‡, 0)`. -/
noncomputable def QGF : C × F × F × C →ₗ[ℝ] C × F × F × C where
  toFun x := (R.d.adjoint x.2.1, 0, R.d x.2.2.2, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

@[simp] theorem QGF_apply (x : C × F × F × C) :
    R.QGF x = (R.d.adjoint x.2.1, 0, R.d x.2.2.2, 0) := rfl

/-- `[Q_BV, Q^GF] = Q_BV Q^GF + Q^GF Q_BV` is the degreewise Laplacian
`(d†d, dd†, dd†, d†d)`. -/
theorem QBV_QGF_anticomm (x : C × F × F × C) :
    R.QBV (R.QGF x) + R.QGF (R.QBV x) =
      (R.d.adjoint (R.d x.1), R.d (R.d.adjoint x.2.1), R.d (R.d.adjoint x.2.2.1),
        R.d.adjoint (R.d x.2.2.2)) := by
  ext <;> simp

/-! ### The master action (P2 Prop "Q_BV is Hamiltonian") -/

/-- The BV master action `S_BV = ⟨A‡, dc⟩`. -/
def SBV (x : C × F × F × C) : ℝ := ⟪x.2.2.1, R.d x.1⟫_ℝ

/-- Partial gradients of a function on `C ⊕ F ⊕ F ⊕ C`. -/
noncomputable def gradC (S : C × F × F × C → ℝ) (x : C × F × F × C) : C :=
  gradient (fun c => S (c, x.2)) x.1
noncomputable def gradA (S : C × F × F × C → ℝ) (x : C × F × F × C) : F :=
  gradient (fun a => S (x.1, a, x.2.2)) x.2.1
noncomputable def gradA' (S : C × F × F × C → ℝ) (x : C × F × F × C) : F :=
  gradient (fun a => S (x.1, x.2.1, a, x.2.2.2)) x.2.2.1
noncomputable def gradC' (S : C × F × F × C → ℝ) (x : C × F × F × C) : C :=
  gradient (fun c => S (x.1, x.2.1, x.2.2.1, c)) x.2.2.2

/-- The Hamiltonian vector field for the odd pairing `⟨⟨A, A‡⟩⟩ = ⟨A, A‡⟩`,
`⟨⟨c, c‡⟩⟩ = −⟨c, c‡⟩`: `sA = ∂S/∂A‡`, `sA‡ = −∂S/∂A`, `sc = −∂S/∂c‡`, `sc‡ = ∂S/∂c`. -/
noncomputable def hamiltonian (S : C × F × F × C → ℝ) (x : C × F × F × C) : C × F × F × C :=
  (-gradC' S x, gradA' S x, -gradA S x, gradC S x)

/-- The antibracket `{S, T} = ⟨∂S/∂A, ∂T/∂A‡⟩ − ⟨∂S/∂A‡, ∂T/∂A⟩ − ⟨∂S/∂c, ∂T/∂c‡⟩ +
⟨∂S/∂c‡, ∂T/∂c⟩`. -/
noncomputable def antibracket (S T : C × F × F × C → ℝ) (x : C × F × F × C) : ℝ :=
  ⟪gradA S x, gradA' T x⟫_ℝ - ⟪gradA' S x, gradA T x⟫_ℝ - ⟪gradC S x, gradC' T x⟫_ℝ +
    ⟪gradC' S x, gradC T x⟫_ℝ

theorem gradient_inner_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v y : E) : gradient (fun z : E => ⟪v, z⟫_ℝ) y = v := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have : (fun z : E => ⟪v, z⟫_ℝ) = ⇑(toDual ℝ E v) := by
    funext z; rw [toDual_apply_apply]
  rw [this]
  exact (toDual ℝ E v).hasFDerivAt

theorem gradC_SBV (x : C × F × F × C) : gradC R.SBV x = R.d.adjoint x.2.2.1 := by
  simp only [gradC, SBV]
  simp_rw [← LinearMap.adjoint_inner_left]
  exact gradient_inner_const _ _

theorem gradA_SBV (x : C × F × F × C) : gradA R.SBV x = 0 := by
  simp only [gradA, SBV, gradient_fun_const]

theorem gradA'_SBV (x : C × F × F × C) : gradA' R.SBV x = R.d x.1 := by
  simp only [gradA', SBV]
  simp_rw [real_inner_comm (R.d x.1)]
  exact gradient_inner_const _ _

theorem gradC'_SBV (x : C × F × F × C) : gradC' R.SBV x = 0 := by
  simp only [gradC', SBV, gradient_fun_const]

/-- **P2 Prop "Q_BV is Hamiltonian"**: the Hamiltonian vector field of `S_BV = ⟨A‡, dc⟩` is
`Q_BV`: `sc = 0`, `sA = dc`, `sA‡ = 0`, `sc‡ = d†A‡`. -/
theorem hamiltonian_SBV : hamiltonian R.SBV = R.QBV := by
  funext x
  simp [hamiltonian, gradC_SBV, gradA_SBV, gradA'_SBV, gradC'_SBV]

/-- **The classical master equation** `{S_BV, S_BV} = 0`. -/
theorem master_equation (x : C × F × F × C) : antibracket R.SBV R.SBV x = 0 := by
  simp [antibracket, gradA_SBV, gradC'_SBV]

/-! ### Linearity of the inclusion (P2 Rem "Linearity of the inclusion") -/

theorem H0Equiv_mk (a : F) :
    R.H0Equiv (Submodule.Quotient.mk a) = R.H.orthogonalProjectionOnto a := by
  simp only [H0Equiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Submodule.quotientEquivOfIsCompl_apply_mk]
  rfl

/-- The gauge-fixing section `h : F ⧸ im d → F`: a class goes to its harmonic representative. -/
noncomputable def gaugeFix : (F ⧸ LinearMap.range R.d) →ₗ[ℝ] F :=
  R.H.subtype ∘ₗ R.H0Equiv.toLinearMap

/-- `h` is the harmonic projection on representatives. -/
theorem gaugeFix_mk (a : F) : R.gaugeFix (Submodule.Quotient.mk a) = R.H.starProjection a := by
  simp only [gaugeFix, LinearMap.comp_apply, LinearEquiv.coe_coe, H0Equiv_mk,
    Submodule.subtype_apply, Submodule.starProjection_apply]

/-- `h` is a section: the class of `h(x)` is `x`. -/
theorem gaugeFix_section (x : F ⧸ LinearMap.range R.d) :
    Submodule.Quotient.mk (R.gaugeFix x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rw [gaugeFix_mk, Submodule.Quotient.eq, R.range_d, ← Submodule.neg_mem_iff, neg_sub]
    exact Submodule.sub_starProjection_mem_orthogonal a

/-- **The additivity defect vanishes.** `Def_h(x, y) = h(x + y) − h(x) − h(y) = 0`: the
gauge-fixing section, the harmonic projection, is additive. -/
theorem additivityDefect_eq_zero (x y : F ⧸ LinearMap.range R.d) :
    R.gaugeFix (x + y) - R.gaugeFix x - R.gaugeFix y = 0 := by
  rw [map_add]; abel

/-- The harmonic projection is additive, and the harmonic fields are closed under addition. -/
theorem starProjection_add (a b : F) :
    R.H.starProjection (a + b) = R.H.starProjection a + R.H.starProjection b := map_add _ a b

theorem harm_add_mem {a b : F} (ha : a ∈ R.H) (hb : b ∈ R.H) : a + b ∈ R.H := R.H.add_mem ha hb

end TwoTermRetract

namespace TwoTermRetract

variable (R : TwoTermRetract C F)

/-! ### Degrees (the side conditions of P2 Def "Strong Deformation Retract") -/

/-- Case analysis on the degree conditions. -/
local macro "gtac" : tactic =>
  `(tactic| ((try split_ifs) <;> (try intros) <;> (try simp_all) <;> (try omega)))

/-- The degree projections of `C ⊕ F`: `c` in degree `−1`, `A` in degree `0`. -/
noncomputable def piA (n : ℤ) : C × F →ₗ[ℝ] C × F where
  toFun x := (if n = -1 then x.1 else 0, if n = 0 then x.2 else 0)
  map_add' x y := by ext <;> simp <;> gtac
  map_smul' r x := by ext <;> simp

/-- The grading of `C ⊕ F` (degrees `−1, 0`). -/
noncomputable def gradingA : Grading ℝ (C × F) where
  π := piA
  support := {-1, 0}
  π_eq_zero n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact LinearMap.ext fun x => by ext <;> simp [piA, hn.1, hn.2]
  sum_π := by
    rw [Finset.sum_pair (by decide)]
    exact LinearMap.ext fun x => by ext <;> simp [piA]
  π_comp_π m n := by
    by_cases h : m = n
    · subst h; simp only [ite_true]
      exact LinearMap.ext fun x => by ext <;> simp [piA] <;> gtac
    · simp only [h, ite_false]
      exact LinearMap.ext fun x => by ext <;> simp [piA] <;> gtac

/-- The grading of `H` (degree `0`). -/
noncomputable def gradingB : Grading ℝ R.H where
  π n := if n = 0 then LinearMap.id else 0
  support := {0}
  π_eq_zero n hn := by simp_all
  sum_π := by simp
  π_comp_π m n := by by_cases h : m = n <;> by_cases h' : n = 0 <;> simp_all

/-- The un-doubled SDR satisfies the degree side conditions. -/
theorem sdr_isGraded : R.sdr.IsGraded gradingA R.gradingB where
  dA_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingA, piA]
    gtac
  dB_deg n := by simp
  i_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingA, gradingB, piA, sdr]
    gtac
  p_deg n := LinearMap.ext fun x => by
    ext; simp [gradingA, gradingB, piA, sdr]
    gtac
  K_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingA, piA, sdr]
    gtac

/-- The degree projections of `C ⊕ F ⊕ F ⊕ C`: degrees `−1, 0, 1, 2`. -/
noncomputable def piBV (n : ℤ) : C × F × F × C →ₗ[ℝ] C × F × F × C where
  toFun x := (if n = -1 then x.1 else 0, if n = 0 then x.2.1 else 0,
    if n = 1 then x.2.2.1 else 0, if n = 2 then x.2.2.2 else 0)
  map_add' x y := by ext <;> simp <;> gtac
  map_smul' r x := by ext <;> simp

/-- The grading of `A^BV` (eq. (bv-complex): `c` in degree `−1`, `A` in `0`, `A‡` in `1`,
`c‡` in `2`). -/
noncomputable def gradingBV : Grading ℝ (C × F × F × C) where
  π := piBV
  support := {-1, 0, 1, 2}
  π_eq_zero n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact LinearMap.ext fun x => by ext <;> simp [piBV, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  sum_π := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    exact LinearMap.ext fun x => by ext <;> simp [piBV]
  π_comp_π m n := by
    by_cases h : m = n
    · subst h; simp only [ite_true]
      exact LinearMap.ext fun x => by ext <;> simp [piBV] <;> gtac
    · simp only [h, ite_false]
      exact LinearMap.ext fun x => by ext <;> simp [piBV] <;> gtac

/-- The grading of `B^BV = ℋ¹_(0) ⊕ ℋ¹_(1)`. -/
noncomputable def piHH (n : ℤ) : R.H × R.H →ₗ[ℝ] R.H × R.H where
  toFun x := (if n = 0 then x.1 else 0, if n = 1 then x.2 else 0)
  map_add' x y := by ext <;> simp <;> gtac
  map_smul' r x := by ext <;> simp

noncomputable def gradingBBV : Grading ℝ (R.H × R.H) where
  π := R.piHH
  support := {0, 1}
  π_eq_zero n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact LinearMap.ext fun x => by ext <;> simp [piHH, hn.1, hn.2]
  sum_π := by
    rw [Finset.sum_pair (by decide)]
    exact LinearMap.ext fun x => by ext <;> simp [piHH]
  π_comp_π m n := by
    by_cases h : m = n
    · subst h; simp only [ite_true]
      exact LinearMap.ext fun x => by ext <;> simp [piHH] <;> gtac
    · simp only [h, ite_false]
      exact LinearMap.ext fun x => by ext <;> simp [piHH] <;> gtac

/-- The doubled SDR satisfies the degree side conditions. -/
theorem sdrBV_isGraded : R.sdrBV.IsGraded gradingBV R.gradingBBV where
  dA_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingBV, piBV] <;> gtac
  dB_deg n := by simp
  i_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingBV, gradingBBV, piBV, piHH, sdrBV] <;> gtac
  p_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingBV, gradingBBV, piBV, piHH, sdrBV] <;> gtac
  K_deg n := LinearMap.ext fun x => by
    ext <;> simp [gradingBV, piBV, sdrBV] <;> gtac

end TwoTermRetract

end SRFormal.DEC
