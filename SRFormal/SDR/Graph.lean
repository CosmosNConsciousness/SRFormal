/-
# Discrete Hodge theory on a finite directed graph (P2 §6.2, §6.4)

A finite directed graph `G` has finite vertex and edge types and source and target maps.
Its cochains are `Ω⁰ = EuclideanSpace ℝ V` and `Ω¹ = EuclideanSpace ℝ E`, with the standard
inner products. The signed incidence matrix gives `d : Ω⁰ → Ω¹`, `(dφ)_e = φ(t e) − φ(s e)`,
and `d* = d†` is its transpose.

* `Δ₀ = d*d`, `Δ₁ = dd*`, `ℋ⁰ = ker d`, `ℋ¹ = ker d*`, the orthogonal projections, and
  `Ω⁰_red = im d* = (ℋ⁰)ᗮ = ker pr_ℋ⁰`.
* The Green's operators `G₀`, `G₁` (P2 Lem "Finite Green's Operators") and `dG₀ = G₁d`,
  `d*G₁ = G₀d*` (P2 Lem "Commutation"), from `SRFormal.SDR.Green`.
* P2 Prop "Vanishing of the Curvature Sector on a Graph".
* The Hodge `TwoTermRetract` with ghosts `Ω⁰_red`, fields `Ω¹`, `H = ℋ¹` and `K = G₀d*`, whose
  doubled complex is P2's `A^BV_𝒢` with `Q_BV` (eq. Qbv) and `K^BV` (eq. extended-sdr-data).
* `[Q_BV, Q^GF] = (Δ₀, Δ₁, Δ₁, Δ₀)` and `K^BV = G ∘ Q^GF` (P2 Def "complex A", Rem
  "Consistency").
* The cycle `C_N` as a graph, with incidence matrix that of `SRFormal.U1`.
-/
import SRFormal.SDR.Green
import SRFormal.SDR.TwoTerm
import SRFormal.U1.Hodge

namespace SRFormal.DEC

open LinearMap InnerProductSpace
open scoped InnerProductSpace

/-- A finite directed graph: edges with source and target maps. -/
structure FinGraph where
  V : Type
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  [instDecEqV : DecidableEq V]
  [instDecEqE : DecidableEq E]
  src : E → V
  tgt : E → V

attribute [instance] FinGraph.instFintypeV FinGraph.instFintypeE FinGraph.instDecEqV
  FinGraph.instDecEqE

namespace FinGraph

variable (G : FinGraph)

/-- 0-cochains. -/
abbrev Omega0 : Type := EuclideanSpace ℝ G.V
/-- 1-cochains. -/
abbrev Omega1 : Type := EuclideanSpace ℝ G.E
/-- 2-cochains: a directed graph has no 2-cells. -/
abbrev Omega2 : Type := EuclideanSpace ℝ PEmpty

/-- The signed incidence matrix: `d_{e,v} = [v = t e] − [v = s e]`. -/
def incidence : Matrix G.E G.V ℝ :=
  Matrix.of fun e v => (if v = G.tgt e then 1 else 0) - (if v = G.src e then 1 else 0)

/-- The coboundary `d : Ω⁰ → Ω¹`. -/
noncomputable def d : G.Omega0 →ₗ[ℝ] G.Omega1 := Matrix.toEuclideanLin G.incidence

/-- The codifferential `d* := d†`. -/
noncomputable def dstar : G.Omega1 →ₗ[ℝ] G.Omega0 := G.d.adjoint

variable {G}

theorem d_apply (φ : G.Omega0) (e : G.E) : G.d φ e = φ (G.tgt e) - φ (G.src e) := by
  simp [d, Matrix.toLpLin_apply, incidence, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib]

/-- `d* = dᵀ`: the adjoint is the map of the transposed incidence matrix. -/
theorem dstar_eq_transpose : G.dstar = Matrix.toEuclideanLin G.incidence.transpose := by
  rw [dstar, d, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem dstar_apply (A : G.Omega1) (v : G.V) :
    G.dstar A v = (∑ e, if G.tgt e = v then A e else 0) - ∑ e, if G.src e = v then A e else 0 := by
  rw [dstar_eq_transpose]
  simp [Matrix.toLpLin_apply, incidence, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib, eq_comm]

variable (G)

/-- `Δ₀ = d*d`. -/
noncomputable def lap0 : G.Omega0 →ₗ[ℝ] G.Omega0 := lap G.d
/-- `Δ₁ = dd*`. -/
noncomputable def lap1 : G.Omega1 →ₗ[ℝ] G.Omega1 := lap G.dstar
/-- `ℋ⁰ = ker d`. -/
noncomputable def H0 : Submodule ℝ G.Omega0 := LinearMap.ker G.d
/-- `ℋ¹ = ker d*`. -/
noncomputable def H1 : Submodule ℝ G.Omega1 := LinearMap.ker G.dstar
/-- The reduced 0-cochains `Ω⁰_red = im d*`. -/
noncomputable def Omega0red : Submodule ℝ G.Omega0 := LinearMap.range G.dstar
/-- `pr_ℋ⁰` and `pr_ℋ¹`. -/
noncomputable def pr0 : G.Omega0 →ₗ[ℝ] G.Omega0 := harm G.d
noncomputable def pr1 : G.Omega1 →ₗ[ℝ] G.Omega1 := harm G.dstar
/-- The Green's operators `G₀ = (Δ₀ + pr_ℋ⁰)⁻¹ − pr_ℋ⁰` and `G₁ = (Δ₁ + pr_ℋ¹)⁻¹ − pr_ℋ¹`. -/
noncomputable def G0 : G.Omega0 →ₗ[ℝ] G.Omega0 := green G.d
noncomputable def G1 : G.Omega1 →ₗ[ℝ] G.Omega1 := green G.dstar

variable {G}

theorem lap0_eq : G.lap0 = G.dstar ∘ₗ G.d := rfl
theorem lap1_eq (A : G.Omega1) : G.lap1 A = G.d (G.dstar A) := lap_adjoint_eq A

theorem ker_lap0 : LinearMap.ker G.lap0 = G.H0 := ker_lap
theorem ker_lap1 : LinearMap.ker G.lap1 = G.H1 := ker_lap

theorem pr0_eq : G.pr0 = G.H0.starProjection.toLinearMap := rfl
theorem pr1_eq : G.pr1 = G.H1.starProjection.toLinearMap := rfl

/-- `Ω⁰_red = (ℋ⁰)ᗮ`. -/
theorem Omega0red_eq_orthogonal : G.Omega0red = G.H0ᗮ := by
  have h : G.Omega0redᗮ = G.H0 := by
    rw [Omega0red, dstar, LinearMap.orthogonal_range, LinearMap.adjoint_adjoint]; rfl
  rw [← h, Submodule.orthogonal_orthogonal]

/-- `Ω⁰_red = ker pr_ℋ⁰`. -/
theorem Omega0red_eq_ker_pr0 : G.Omega0red = LinearMap.ker G.pr0 := by
  rw [Omega0red_eq_orthogonal, pr0_eq]
  exact (G.H0.ker_starProjection).symm

/-! ### Green's operators -/

/-- **P2 Lem "Finite Green's Operators"** for `G₀`. -/
theorem G0_lap0 (φ : G.Omega0) : G.G0 (G.lap0 φ) = φ - G.pr0 φ := green_lap φ
theorem lap0_G0 (φ : G.Omega0) : G.lap0 (G.G0 φ) = φ - G.pr0 φ := lap_green φ
theorem G0_isSymmetric : G.G0.IsSymmetric := green_isSymmetric
/-- **P2 Lem "Finite Green's Operators"** for `G₁`. -/
theorem G1_lap1 (A : G.Omega1) : G.G1 (G.lap1 A) = A - G.pr1 A := green_lap A
theorem lap1_G1 (A : G.Omega1) : G.lap1 (G.G1 A) = A - G.pr1 A := lap_green A
theorem G1_isSymmetric : G.G1.IsSymmetric := green_isSymmetric

/-- `Δ₀ + pr_ℋ⁰` and `Δ₁ + pr_ℋ¹` are invertible, so `G₀`, `G₁` are well defined. -/
theorem lap0_add_pr0_bijective : Function.Bijective (G.lap0 + G.pr0) :=
  (lapHarmEquiv G.d).bijective
theorem lap1_add_pr1_bijective : Function.Bijective (G.lap1 + G.pr1) :=
  (lapHarmEquiv G.dstar).bijective

/-- **P2 Lem "Commutation"**: `dG₀ = G₁d`. -/
theorem d_G0 (φ : G.Omega0) : G.d (G.G0 φ) = G.G1 (G.d φ) := T_green φ
/-- **P2 Lem "Commutation"**: `d*G₁ = G₀d*`. -/
theorem dstar_G1 (A : G.Omega1) : G.dstar (G.G1 A) = G.G0 (G.dstar A) := adjoint_green A

theorem G0_mem_Omega0red (φ : G.Omega0) : G.G0 φ ∈ G.Omega0red := by
  rw [Omega0red_eq_orthogonal]; exact green_mem_orthogonal φ

theorem dstar_mem_Omega0red (A : G.Omega1) : G.dstar A ∈ G.Omega0red := ⟨A, rfl⟩

/-! ### The curvature sector (P2 Prop "Vanishing of the Curvature Sector on a Graph") -/

instance : Subsingleton Omega2 :=
  ⟨fun _ _ => PiLp.ext fun i => PEmpty.elim i⟩

/-- **P2 Prop "Vanishing of the Curvature Sector on a Graph"**: `Ω²(𝒢) = 0`, so every map
`d : Ω¹ → Ω²` is zero and the curvature Koszul–Tate map `d*d : Ω¹ → Ω¹` vanishes. -/
theorem curvature_vanishes (d₁ : G.Omega1 →ₗ[ℝ] Omega2) :
    d₁ = 0 ∧ d₁.adjoint ∘ₗ d₁ = 0 := by
  have h : d₁ = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  exact ⟨h, by rw [h, LinearMap.comp_zero]⟩

/-! ### The Hodge retract -/

/-- `d` restricted to the reduced ghosts `Ω⁰_red`. -/
noncomputable def dRed : G.Omega0red →ₗ[ℝ] G.Omega1 := G.d ∘ₗ G.Omega0red.subtype

/-- The Hodge propagator `K = G₀d* : Ω¹ → Ω⁰_red`. -/
noncomputable def KHodge : G.Omega1 →ₗ[ℝ] G.Omega0red :=
  (G.G0 ∘ₗ G.dstar).codRestrict G.Omega0red fun _ => G0_mem_Omega0red _

theorem pr0_red (c : G.Omega0red) : G.pr0 c = 0 :=
  LinearMap.mem_ker.mp ((Omega0red_eq_ker_pr0 (G := G)).le c.2)

/-- **The Hodge retract** on a finite directed graph: ghosts `Ω⁰_red`, fields `Ω¹`, harmonic
fields `ℋ¹`, homotopy `G₀d*`. -/
noncomputable def hodgeRetract : TwoTermRetract G.Omega0red G.Omega1 where
  d := G.dRed
  H := G.H1
  K := G.KHodge
  dK A := by
    change G.d (G.G0 (G.dstar A)) = A - G.pr1 A
    rw [d_G0, ← lap1_eq, G1_lap1]
  Kd c := by
    apply Subtype.ext
    change G.G0 (G.dstar (G.d c)) = c
    rw [show G.dstar (G.d c) = G.lap0 c from rfl, G0_lap0, pr0_red, sub_zero]
  KH h hh := by
    apply Subtype.ext
    change G.G0 (G.dstar h) = 0
    rw [LinearMap.mem_ker.mp hh, map_zero]
  prd c := harm_adjoint_T (T := G.d) c

/-- The transpose of `d|Ω⁰_red` is `d*` (which lands in `Ω⁰_red`): so `Q_BV` is eq. (Qbv). -/
theorem dRed_adjoint_apply (A : G.Omega1) :
    (G.dRed.adjoint A : G.Omega0) = G.dstar A := by
  have h : G.dRed.adjoint = (G.dstar).codRestrict G.Omega0red dstar_mem_Omega0red := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro A c
    change ⟪G.dstar A, (c : G.Omega0)⟫_ℝ = ⟪A, G.d c⟫_ℝ
    rw [dstar, LinearMap.adjoint_inner_left]
  rw [h]; rfl

/-- The transpose of `K = G₀d*` is `dG₀`: so `K^BV` is eq. (extended-sdr-data). -/
theorem KHodge_adjoint_apply (c : G.Omega0red) :
    G.KHodge.adjoint c = G.d (G.G0 c) := by
  have h : G.KHodge.adjoint = G.d ∘ₗ G.G0 ∘ₗ G.Omega0red.subtype := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro c A
    rw [Submodule.coe_inner]
    change ⟪G.d (G.G0 c), A⟫_ℝ = ⟪(c : G.Omega0), G.G0 (G.dstar A)⟫_ℝ
    rw [← G0_isSymmetric, dstar, LinearMap.adjoint_inner_right]
  rw [h]; rfl

/-- **eq. (Qbv)** for the Hodge retract: `Q_BV(c, A, A‡, c‡) = (0, dc, 0, d*A‡)`. -/
theorem hodge_QBV (x : G.Omega0red × G.Omega1 × G.Omega1 × G.Omega0red) :
    G.hodgeRetract.QBV x = (0, G.d x.1, 0, ⟨G.dstar x.2.2.1, ⟨_, rfl⟩⟩) :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext (dRed_adjoint_apply _))))

/-- **eq. (extended-sdr-data)** for the Hodge retract:
`K^BV(c, A, A‡, c‡) = (G₀d*A, 0, dG₀c‡, 0)`. -/
theorem hodge_homotBV (x : G.Omega0red × G.Omega1 × G.Omega1 × G.Omega0red) :
    G.hodgeRetract.homotBV x =
      (⟨G.G0 (G.dstar x.2.1), G0_mem_Omega0red _⟩, 0, G.d (G.G0 x.2.2.2), 0) :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (KHodge_adjoint_apply _) rfl))

/-- **The degreewise Hodge Laplacian.** `[Q_BV, Q^GF] = (Δ₀c, Δ₁A, Δ₁A‡, Δ₀c‡)`. -/
theorem hodge_QBV_QGF (x : G.Omega0red × G.Omega1 × G.Omega1 × G.Omega0red) :
    G.hodgeRetract.QBV (G.hodgeRetract.QGF x) + G.hodgeRetract.QGF (G.hodgeRetract.QBV x) =
      (⟨G.lap0 x.1, ⟨_, rfl⟩⟩, G.lap1 x.2.1, G.lap1 x.2.2.1, ⟨G.lap0 x.2.2.2, ⟨_, rfl⟩⟩) := by
  rw [TwoTermRetract.QBV_QGF_anticomm]
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_)))
  · exact (dRed_adjoint_apply _).trans rfl
  · change G.d (G.dRed.adjoint x.2.1 : G.Omega0) = _
    rw [dRed_adjoint_apply, lap1_eq]
  · change G.d (G.dRed.adjoint x.2.2.1 : G.Omega0) = G.lap1 x.2.2.1
    rw [dRed_adjoint_apply, lap1_eq]
  · exact (dRed_adjoint_apply _).trans rfl

/-- The degreewise Green's operator `G = (G₀, G₁, G₁, G₀)` on `A^BV`. -/
noncomputable def greenBV (x : G.Omega0red × G.Omega1 × G.Omega1 × G.Omega0red) :
    G.Omega0red × G.Omega1 × G.Omega1 × G.Omega0red :=
  (⟨G.G0 x.1, G0_mem_Omega0red _⟩, G.G1 x.2.1, G.G1 x.2.2.1, ⟨G.G0 x.2.2.2, G0_mem_Omega0red _⟩)

/-- **`K^BV = G ∘ Q^GF`** (P2 Rem "Consistency"). -/
theorem homotBV_eq_green_QGF (x : G.Omega0red × G.Omega1 × G.Omega1 × G.Omega0red) :
    G.hodgeRetract.homotBV x = G.greenBV (G.hodgeRetract.QGF x) := by
  rw [hodge_homotBV]
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_)))
  · change G.G0 (G.dstar x.2.1) = G.G0 (G.dRed.adjoint x.2.1 : G.Omega0)
    rw [dRed_adjoint_apply]
  · change (0 : G.Omega1) = G.G1 0
    rw [map_zero]
  · change G.d (G.G0 x.2.2.2) = G.G1 (G.d x.2.2.2)
    rw [d_G0]
  · change (0 : G.Omega0) = G.G0 0
    rw [map_zero]

/-- `im(d|Ω⁰_red) = im d`: so `H⁰ = Ω¹ ⧸ im d` "exactly as in the unextended complex". -/
theorem range_dRed : LinearMap.range G.dRed = LinearMap.range G.d := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro _ ⟨φ, rfl⟩
    have hmem : φ - G.pr0 φ ∈ G.Omega0red := by
      rw [Omega0red_eq_orthogonal, pr0_eq]
      exact Submodule.sub_starProjection_mem_orthogonal φ
    refine ⟨⟨_, hmem⟩, ?_⟩
    change G.d (φ - G.pr0 φ) = G.d φ
    rw [map_sub, show G.d (G.pr0 φ) = 0 from T_harm φ, sub_zero]

/-- **P2 Prop "Cohomology"** on a finite directed graph: `H⁻¹ = 0`, `H⁰ = Ω¹ ⧸ im d ≅ ℋ¹`,
`H¹ = ker d* = ℋ¹`, `H² = Ω⁰_red ⧸ im d* = 0`. -/
theorem hodge_cohomology :
    LinearMap.ker G.dRed = ⊥ ∧ Nonempty ((G.Omega1 ⧸ LinearMap.range G.d) ≃ₗ[ℝ] G.H1) ∧
      LinearMap.ker G.dRed.adjoint = G.H1 ∧
      Subsingleton (G.Omega0red ⧸ LinearMap.range G.dRed.adjoint) := by
  refine ⟨G.hodgeRetract.ker_d, ⟨?_⟩, G.hodgeRetract.ker_adjd, G.hodgeRetract.H2_subsingleton⟩
  exact (Submodule.quotEquivOfEq _ _ range_dRed.symm).trans G.hodgeRetract.H0Equiv

/-! ### The cycle `C_N` -/

/-- The directed cycle `C_N`: vertices and edges `Fin N`, edge `j : v_j → v_{j+1}`. -/
abbrev cycle (N : ℕ) [NeZero N] : FinGraph where
  V := Fin N
  E := Fin N
  src j := j
  tgt j := j + 1

/-- The incidence matrix of `C_N` is that of Stage 3. -/
theorem cycle_incidence (N : ℕ) [NeZero N] : (cycle N).incidence = U1.incidence N ℝ := rfl

end FinGraph

end SRFormal.DEC
