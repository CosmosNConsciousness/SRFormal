/-
Stage 21, M3 (card 139): P2 Prop "Q_BV is Hamiltonian" with Grassmann-odd ghosts and antifields.

The BV fields on a finite complex `d : C⁰ → C¹` (edges `E`, ghost coordinates `G`; on `C_N` with ghosts
based at `v₀`): even `A e`, `c‡ g`, odd `A‡ e`, `c g`, with P2's pairing signs `ε = +1` on `(A, A‡)` and
`ε = −1` on `(c, c‡)`. For the quadratic action `S = ⟨A‡, D c⟩ + ½⟨A, M A⟩` (`M` symmetric; on a graph
the Koszul–Tate term `M = d*d` vanishes, P2 Prop curvature-vanishes, and `S` is P2's `S_BV`):
* the Hamiltonian vector field `s = (S, −)` is `s c = 0`, `s A = D c`, `s A‡ = M A`, `s c‡ = Dᵀ A‡`
  (P2's four formulas at `M = 0`);
* `(S, S) = 0 ↔ Q_lin² = 0`, where `Q_lin (c, A, A‡, c‡) = (0, D c, M A, Dᵀ A‡)` is P2's
  `Q_BV` (eq. Qbv) at `M = 0`: P2's "equivalent to Proposition nilpotent".
Non-vacuity: `(S, S) = 2 Σ (M A)_e (D c)_e`, which is non-zero when `M D ≠ 0`; in card 42's even model the
antibracket of every function with itself vanishes. With the ghost sign `ε = +1`, `s c‡ = −Dᵀ A‡`.
-/
import SRFormal.Super.Antibracket
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Symmetric

namespace SRFormal.BV

open SRFormal.Super MvPolynomial

/-- polynomial even coordinates with their partial derivatives -/
noncomputable def polyCoords (κ : Type*) [DecidableEq κ] : EvenCoords κ (MvPolynomial κ ℚ) where
  x := X
  u k := (pderiv k).toLinearMap
  der k := ⟨fun p q => by simp; ring⟩
  ux k l := by simp [Pi.single_apply, eq_comm]
  comm k l p := pderiv_comm k l p

theorem polyCoords_gen (κ : Type*) [DecidableEq κ] :
    Algebra.adjoin ℚ (Set.range (polyCoords κ).x ∪ ∅) = ⊤ := by
  rw [Set.union_empty]; exact adjoin_range_X

variable {E G : Type*} [DecidableEq E] [DecidableEq G]

/-- the BV function algebra on `E ⊕ G` -/
abbrev OB (E G : Type*) [DecidableEq E] [DecidableEq G] := 𝒪 (E ⊕ G) (MvPolynomial (E ⊕ G) ℚ)

/-- P2's pairing signs -/
def εP : E ⊕ G → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- the coordinates `A e`, `A‡ e`, `c g`, `c‡ g` -/
noncomputable def fA (e : E) : OB E G := scal (X (Sum.inl e))
noncomputable def fA' (e : E) : OB E G := θ _ _ (Sum.inl e)
noncomputable def fc (g : G) : OB E G := θ _ _ (Sum.inr g)
noncomputable def fc' (g : G) : OB E G := scal (X (Sum.inr g))

noncomputable abbrev CP := polyCoords (E ⊕ G)

section coordinates

theorem fA_mem (e : E) : fA (G := G) e ∈ Opar 0 := scal_mem _
theorem fA'_mem (e : E) : fA' (G := G) e ∈ Opar 1 := θ_mem _
theorem fc_mem (g : G) : fc (E := E) g ∈ Opar 1 := θ_mem _

theorem dθ_fA (k : E ⊕ G) (e : E) : dθ _ k (fA (G := G) e) = 0 := dθ_scal _ _
theorem dθ_fc' (k : E ⊕ G) (g : G) : dθ _ k (fc' (E := E) g) = 0 := dθ_scal _ _
theorem dθ_inl_fA' (e₀ e : E) : dθ _ (Sum.inl e₀) (fA' (G := G) e) = if e₀ = e then 1 else 0 := by
  rw [fA', dθ_θ]; simp
theorem dθ_inr_fA' (g : G) (e : E) : dθ _ (Sum.inr g) (fA' (G := G) e) = 0 := by
  rw [fA', dθ_θ]; simp
theorem dθ_inr_fc (g₀ g : G) : dθ _ (Sum.inr g₀) (fc (E := E) g) = if g₀ = g then 1 else 0 := by
  rw [fc, dθ_θ]; simp
theorem dθ_inl_fc (e : E) (g : G) : dθ _ (Sum.inl e) (fc (E := E) g) = 0 := by
  rw [fc, dθ_θ]; simp
theorem Dx_fA' (k : E ⊕ G) (e : E) : Dx CP k (fA' (G := G) e) = 0 := dx_θ (CP.der k) _
theorem Dx_fc (k : E ⊕ G) (g : G) : Dx CP k (fc (E := E) g) = 0 := dx_θ (CP.der k) _
theorem Dx_inl_fA (e₀ e : E) : Dx CP (Sum.inl e₀) (fA (G := G) e) = if e₀ = e then 1 else 0 := by
  rw [fA, show (X (Sum.inl e) : MvPolynomial (E ⊕ G) ℚ) = CP.x (Sum.inl e) from rfl, Dx_scal_x]
  simp
theorem Dx_inr_fA (g : G) (e : E) : Dx CP (Sum.inr g) (fA (G := G) e) = 0 := by
  rw [fA, show (X (Sum.inl e) : MvPolynomial (E ⊕ G) ℚ) = CP.x (Sum.inl e) from rfl, Dx_scal_x]
  simp

end coordinates

variable [Fintype E] [Fintype G]

/-- the quadratic BV action `S = Σ D_{eg} A‡_e c_g + ½ Σ M_{ee'} A_e A_{e'}` -/
noncomputable def Squad (D : Matrix E G ℚ) (M : Matrix E E ℚ) : OB E G :=
  ∑ e, ∑ g, D e g • (fA' e * fc g) + (1 / 2 : ℚ) • ∑ e, ∑ e', M e e' • (fA e * fA e')

variable (D : Matrix E G ℚ) (M : Matrix E E ℚ)

theorem Squad_mem : Squad D M ∈ Opar 0 := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ =>
      Submodule.sum_mem _ fun e' _ => Submodule.smul_mem _ _ ?_))
  · have := mul_mem_Opar (fA'_mem (G := G) e) (fc_mem (E := E) g)
    rwa [show (1 + 1 : ZMod 2) = 0 from rfl] at this
  · simpa using mul_mem_Opar (fA_mem (G := G) e) (fA_mem (G := G) e')

theorem dθ_inl_S (e₀ : E) : dθ _ (Sum.inl e₀) (Squad D M) = ∑ g, D e₀ g • fc g := by
  simp only [Squad, map_add, map_sum, map_smul, dθ_mul_odd _ (fA'_mem _), dθ_mul_even _ (fA_mem _),
    dθ_inl_fA', dθ_inl_fc, dθ_fA, mul_zero, zero_mul, add_zero, sub_zero, smul_zero,
    Finset.sum_const_zero, ite_mul, one_mul, smul_ite]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem dθ_inr_S (g₀ : G) : dθ _ (Sum.inr g₀) (Squad D M) = -∑ e, D e g₀ • fA' e := by
  simp only [Squad, map_add, map_sum, map_smul, dθ_mul_odd _ (fA'_mem _), dθ_mul_even _ (fA_mem _),
    dθ_inr_fA', dθ_inr_fc, dθ_fA, mul_zero, zero_mul, add_zero, zero_sub, smul_zero,
    Finset.sum_const_zero, mul_ite, mul_one, smul_neg, Finset.sum_neg_distrib, neg_ite, neg_zero,
    smul_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem Dx_inl_S (hM : M.IsSymm) (e₀ : E) :
    Dx CP (Sum.inl e₀) (Squad D M) = ∑ e', M e₀ e' • fA e' := by
  simp only [Squad, map_add, map_sum, map_smul, dx_mul (CP.der _), Dx_fA', Dx_fc, Dx_inl_fA,
    zero_mul, mul_zero, add_zero, smul_zero, Finset.sum_const_zero, zero_add, ite_mul, mul_ite,
    one_mul, mul_one, smul_add, Finset.sum_add_distrib, smul_ite, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hs : ∀ x, M x e₀ = M e₀ x := fun x => hM.apply e₀ x
  have hc : ∀ f : E → E → OB E G, (∑ x, ∑ y, if e₀ = x then f x y else 0) = ∑ y, f e₀ y := by
    intro f; rw [Finset.sum_comm]; simp
  rw [hc]
  simp only [hs]
  rw [← add_smul]; norm_num

theorem Dx_inr_S (g₀ : G) : Dx CP (Sum.inr g₀) (Squad D M) = 0 := by
  simp [Squad, map_add, map_sum, map_smul, dx_mul (CP.der _), Dx_fA', Dx_fc, Dx_inr_fA]

/-! ### P2's four formulas -/

/-- the Hamiltonian vector field of `S` (P2's `s`) -/
noncomputable abbrev sBV : OB E G →ₗ[ℚ] OB E G := ham CP εP 1 (Squad D M)

theorem s_A (e : E) : sBV D M (fA e) = ∑ g, D e g • fc g := by
  rw [sBV, fA, show (X (Sum.inl e) : MvPolynomial (E ⊕ G) ℚ) = CP.x (Sum.inl e) from rfl, ham_x,
    dθ_inl_S]
  simp [εP]

theorem s_c' (g : G) : sBV D M (fc' g) = ∑ e, D e g • fA' e := by
  rw [sBV, fc', show (X (Sum.inr g) : MvPolynomial (E ⊕ G) ℚ) = CP.x (Sum.inr g) from rfl, ham_x,
    dθ_inr_S]
  simp [εP]

theorem s_c (g : G) : sBV D M (fc g) = 0 := by
  rw [sBV, fc, ham_θ, Dx_inr_S, smul_zero]

theorem s_A' (hM : M.IsSymm) (e : E) : sBV D M (fA' e) = ∑ e', M e e' • fA e' := by
  rw [sBV, fA', ham_θ, Dx_inl_S D M hM]; simp [εP]

/-- **P2 Prop "Q_BV is Hamiltonian"**, all four formulas, for `S_BV = ⟨A‡, d c⟩` (`M = 0`):
`s c = 0`, `s A = d c`, `s A‡ = 0`, `s c‡ = d* A‡`. -/
theorem hamiltonian_odd (e : E) (g : G) :
    sBV D 0 (fc g) = 0 ∧ sBV D 0 (fA e) = ∑ g, D e g • fc g ∧ sBV D 0 (fA' e) = 0 ∧
      sBV D 0 (fc' g) = ∑ e, D e g • fA' e := by
  refine ⟨s_c D 0 g, s_A D 0 e, ?_, s_c' D 0 g⟩
  rw [s_A' D 0 (Matrix.isSymm_zero) e]; simp

/-! ### The master equation -/

/-- the augmentation `𝒪 → ℚ` (Grassmann degree 0, value at the origin) -/
noncomputable def aug : OB E G →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := E ⊕ G → ℚ)).toLinearMap
    (aeval (R := ℚ) (fun _ : E ⊕ G => (0 : ℚ))).toLinearMap)

omit [Fintype E] [Fintype G] in
theorem aug_one : aug (E := E) (G := G) 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, aug, TensorProduct.lift.tmul]; simp

omit [Fintype E] [Fintype G] in
theorem one_ne_zero_OB : (1 : OB E G) ≠ 0 := fun h => by
  have := aug_one (E := E) (G := G); rw [h, map_zero] at this; exact zero_ne_one this

omit [Fintype E] [Fintype G] in
theorem smul_one_eq_zero {r : ℚ} (h : r • (1 : OB E G) = 0) : r = 0 :=
  (smul_eq_zero.mp h).resolve_right one_ne_zero_OB

/-- `(S, S) = 2 Σ_{e', g} (M D)_{e' g} A_{e'} c_g` -/
theorem selfBr (hM : M.IsSymm) :
    br CP εP 1 (Squad D M) (Squad D M) = (2 : ℚ) • ∑ e', ∑ g, (M * D) e' g • (fA e' * fc g) := by
  rw [br_self CP εP (Squad_mem D M), Fintype.sum_sum_type]
  simp only [εP, Sum.elim_inl, Sum.elim_inr, one_smul, Dx_inl_S D M hM, dθ_inl_S, Dx_inr_S,
    zero_mul, smul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul_sum, smul_mul_smul_comm,
    Matrix.mul_apply, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hM.apply e' i]

theorem selfBr_eq_zero_iff (hM : M.IsSymm) :
    br CP εP 1 (Squad D M) (Squad D M) = 0 ↔ M * D = 0 := by
  rw [selfBr D M hM]
  constructor
  · intro h
    ext e₁ g₁
    have h2 := congrArg (fun T => Dx CP (Sum.inl e₁) (dθ _ (Sum.inr g₁) T)) h
    simp only [map_smul, map_sum, map_zero, dθ_mul_even _ (fA_mem _), dθ_fA, dθ_inr_fc, zero_mul,
      zero_add, mul_ite, mul_one, mul_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Dx_inl_fA] at h2
    have h3 : ((2 : ℚ) * (M * D) e₁ g₁) • (1 : OB E G) = 0 := by
      rw [mul_smul]; simpa using h2
    rw [Matrix.zero_apply]
    exact (mul_eq_zero.mp (smul_one_eq_zero h3)).resolve_left two_ne_zero
  · intro h; simp [h]

/-- the linear operator of the quadratic action on `(c, A, A‡, c‡)`; at `M = 0` it is P2's `Q_BV`,
eq. (Qbv): `Q_BV(c, A, A‡, c‡) = (0, d c, 0, d* A‡)` -/
def Qlin (v : (G → ℚ) × (E → ℚ) × (E → ℚ) × (G → ℚ)) : (G → ℚ) × (E → ℚ) × (E → ℚ) × (G → ℚ) :=
  (0, D.mulVec v.1, M.mulVec v.2.1, D.transpose.mulVec v.2.2.1)

omit [DecidableEq E] in
theorem Qlin_sq_iff (hM : M.IsSymm) :
    (∀ v, Qlin D M (Qlin D M v) = 0) ↔ M * D = 0 := by
  constructor
  · intro h
    ext e g
    have := congrArg (fun w => w.2.2.1 e) (h (Pi.single g 1, 0, 0, 0))
    simpa [Qlin, Matrix.mulVec_mulVec, Matrix.mulVec_single, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using this
  · intro h v
    have hT : D.transpose * M = 0 := by
      rw [← hM.eq, ← Matrix.transpose_mul, h, Matrix.transpose_zero]
    simp [Qlin, Matrix.mulVec_mulVec, h, hT]

/-- **P2's master equation ⇔ nilpotency**, for every quadratic action generating a linear `Q`:
`(S, S) = 0 ↔ Q_lin² = 0`. -/
theorem master_iff_Qsq (hM : M.IsSymm) :
    br CP εP 1 (Squad D M) (Squad D M) = 0 ↔ ∀ v, Qlin D M (Qlin D M v) = 0 :=
  (selfBr_eq_zero_iff D M hM).trans (Qlin_sq_iff D M hM).symm

/-- P2's case `S_BV = ⟨A‡, d c⟩`: the master equation holds, and so does `Q_BV² = 0` -/
theorem master_equation_odd : br CP εP 1 (Squad D 0) (Squad D 0) = 0 :=
  (selfBr_eq_zero_iff D 0 Matrix.isSymm_zero).mpr (Matrix.zero_mul D)

/-- and the Hamiltonian vector field squares to zero on all of `𝒪` -/
theorem sBV_sq : sBV D 0 ∘ₗ sBV D 0 = 0 :=
  ham_sq_eq_zero CP εP (Squad_mem D 0) ∅ (by simp) (polyCoords_gen _) (master_equation_odd D)

/-! ### Non-vacuity -/

/-- the master equation is a real condition: with `M D ≠ 0` it fails (in card 42's even model the
antibracket of every function with itself vanishes) -/
theorem master_fails : br (CP (E := Unit) (G := Unit)) εP 1 (Squad 1 1) (Squad 1 1) ≠ 0 := by
  rw [Ne, selfBr_eq_zero_iff 1 1 (Matrix.isSymm_one)]
  simp

/-- P2's sign on the ghost pair is needed: with `ε = +1` on `(c, c‡)` the vector field gives
`s c‡ = −Dᵀ A‡`, not P2's `d* A‡` -/
theorem wrong_ghost_sign (g : G) :
    ham CP (fun _ => 1) 1 (Squad D M) (fc' g) = -∑ e, D e g • fA' e := by
  rw [fc', show (X (Sum.inr g) : MvPolynomial (E ⊕ G) ℚ) = CP.x (Sum.inr g) from rfl, ham_x,
    dθ_inr_S]
  simp

end SRFormal.BV
