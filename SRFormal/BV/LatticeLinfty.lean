/-
Stage 21, M5 (card 141): the BV master action of lattice gauge theory and its L∞ relations.

`S_lat = ⟨A‡, V A⟩ − ⟨c‡, V c⟩` with card 140's lattice gauge vector field `V` (based ghosts, `gl_n`,
truncation order `N` in ϰ). Proved:
* `(S_lat, −) = V` on field functions: the BV differential restricted to the fields is the lattice gauge
  vector field, whose Taylor coefficients are the ϰ-weighted brackets `ϰ^{k−1} ℓ_k` (card 136);
* `ϰ (S_lat, S_lat) = 0`: the classical master equation modulo `ϰ^{N−1}`;
* `ϰ Q_S² = 0` on all functions, antifields included: the cyclic L∞ structure of the master action
  squares to zero (P2's `D² = 0`, dually), modulo `ϰ^{N−1}`, for every `N`.
-/
import SRFormal.BV.LatticeMaster
import SRFormal.BV.MasterLinear

namespace SRFormal.BV

open SRFormal.Super SRFormal.HDA MvPolynomial
open scoped TensorProduct

section General

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [CommRing P] [Algebra ℚ P]

omit [Fintype κ] [DecidableEq κ] in
/-- `∂/∂θ` is an odd superderivation, `∂_D` an even one -/
theorem dθ_isSDer (i : κ) : IsSDer (-1) (dθ P i) :=
  ⟨fun x y hx => dθ_mul_even i hx y, fun x y hx => by
    rw [dθ_mul_odd i hx y, neg_one_smul, sub_eq_add_neg]⟩

omit [Fintype κ] [DecidableEq κ] in
theorem dx_isSDer {D : P →ₗ[ℚ] P} (hD : IsDerP D) : IsSDer 1 (dx κ D) :=
  ⟨fun x y _ => dx_mul hD x y, fun x y _ => by rw [one_smul]; exact dx_mul hD x y⟩

/-- a central even constant passes through the Hamiltonian vector field -/
theorem ham_central (C : EvenCoords κ P) (ε : κ → ℚ) (σ : ℚ) {z : 𝒪 κ P} (hz : z ∈ Opar 0)
    (hzθ : ∀ k, dθ P k z = 0) (hzx : ∀ k, Dx C k z = 0) (F G : 𝒪 κ P) :
    ham C ε σ (z * F) G = z * ham C ε σ F G := by
  rw [ham_apply, ham_apply, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [dθ_mul_even k hz, hzθ, zero_mul, zero_add, ← mul_smul_comm, mul_assoc]
  · rw [Dx, dx_mul (C.der k), ← Dx, hzx, zero_mul, zero_add, ← mul_smul_comm, mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype κ] [DecidableEq κ] in
/-- a superderivation killing `P`, `X`, `Y` kills `genB(P, X, Y)` -/
theorem mapMatrix_genB_eq_zero {s : ℚ} {F : 𝒪 κ P →ₗ[ℚ] 𝒪 κ P} (hF : IsSDer s F)
    {A X Y : Matrix n n (𝒪 κ P)} (hA : MP 0 A) (hX : MP 1 X) (hY : MP 1 Y)
    (hFA : F.mapMatrix A = 0) (hFX : F.mapMatrix X = 0) (hFY : F.mapMatrix Y = 0) (N : ℕ) :
    F.mapMatrix (genB N A X Y) = 0 := by
  have had : ∀ Z, MP 1 Z → F.mapMatrix Z = 0 → F.mapMatrix (adOp A Z) = 0 := by
    intro Z hZ hFZ
    simp only [adOp, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      map_sub, mapMatrix_mul_even hF hA, mapMatrix_mul_odd hF hZ, hFA, hFZ, zero_mul, mul_zero,
      add_zero, smul_zero, sub_self]
  have hpow : ∀ Z, MP 1 Z → F.mapMatrix Z = 0 → ∀ k, F.mapMatrix ((adOp A ^ k) Z) = 0 := by
    intro Z hZ hFZ k
    induction k with
    | zero => simpa using hFZ
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have hk : MP 1 ((adOp A ^ k) Z) := by
        have := MP_evalT (f := PowerSeries.X ^ k) hA hZ (k + 1)
        rw [evalT_eq_sum] at this
        simpa [PowerSeries.coeff_X_pow, Finset.sum_ite_eq', Finset.mem_range] using this
      exact had _ hk ih
  have hev : ∀ Z, MP 1 Z → F.mapMatrix Z = 0 → ∀ f, F.mapMatrix (evalT N f (adOp A) Z) = 0 := by
    intro Z hZ hFZ f
    rw [evalT_eq_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [LinearMap.smul_apply, map_smul, hpow Z hZ hFZ, smul_zero]
  rw [genB, map_sub, hev X hX hFX, hev Y hY hFY, sub_zero]

end General

/-! ### The ϰ-coefficient maps -/

/-- the `ϰʲ`-coefficient on `ℚ[ϰ]/(ϰᴺ)` -/
noncomputable def cK (N j : ℕ) : KN N →ₗ[ℚ] ℚ :=
  Polynomial.lcoeff ℚ j ∘ₗ (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow N) :
    KN N →ₗ[ℚ] Polynomial ℚ)

theorem cK_mk {N j : ℕ} (hj : j < N) (f : Polynomial ℚ) :
    cK N j (Ideal.Quotient.mk _ f) = f.coeff j := by
  have h := Polynomial.modByMonic_add_div f (Polynomial.X ^ N)
  have hc := congrArg (fun q : Polynomial ℚ => q.coeff j) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', show ¬ N ≤ j by omega,
    ite_false, add_zero] at hc
  exact hc

theorem cK_shift {N j : ℕ} (hj : j + 1 < N) (a : KN N) : cK N (j + 1) (κb N * a) = cK N j a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [κb, ← map_mul, cK_mk hj, cK_mk (by omega), Polynomial.coeff_X_mul]

/-- the coefficient of `ϰʲ · m` (`m` a monomial in the coordinates) on polynomials over
`ℚ[ϰ]/(ϰᴺ)` -/
noncomputable def cP (N j : ℕ) {κ : Type*} (m : κ →₀ ℕ) : MvPolynomial κ (KN N) →ₗ[ℚ] ℚ :=
  cK N j ∘ₗ (MvPolynomial.lcoeff (KN N) m).restrictScalars ℚ

theorem cP_shift {N j : ℕ} {κ : Type*} (hj : j + 1 < N) (m : κ →₀ ℕ) (p : MvPolynomial κ (KN N)) :
    cP N (j + 1) m (C (κb N) * p) = cP N j m p := by
  simp only [cP, LinearMap.comp_apply, LinearMap.restrictScalars_apply, MvPolynomial.lcoeff_apply,
    MvPolynomial.coeff_C_mul, cK_shift hj]

section Lattice

variable {N : ℕ} {E G n : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype n] [DecidableEq n] {src tgt : E → Option G}

/-- the field-sector coefficients -/
noncomputable abbrev Vf (N : ℕ) (src tgt : E → Option G) : E × n × n → OL N E G n :=
  fun a => aV N src tgt (Sum.inl a)
noncomputable abbrev Wf (N : ℕ) : G × n × n → OL N E G n :=
  fun b => (bV N : κL E G n → OL N E G n) (Sum.inr b)

/-- **the BV master action of lattice gauge theory** -/
noncomputable def Slat (N : ℕ) (src tgt : E → Option G) : OL N E G n :=
  Slin (CL N) (Vf N src tgt) (Wf (E := E) N)

theorem fvf_eq_Vlat : fvf (CL N) (Vf N src tgt) (Wf (E := E) (n := n) N) = Vlat N src tgt := by
  rw [fvf, Vlat]
  congr 1

omit [Fintype E] [Fintype G] in
theorem ϰm_mul_apply (M : Matrix n n (OL N E G n)) (i j : n) :
    ((ϰm N * M : Matrix n n (OL N E G n)) i j) = ϰO N * M i j := by
  rw [ϰm, Matrix.scalar_apply, Matrix.diagonal_mul]

omit [Fintype E] [Fintype G] in
theorem mapMatrix_ϰm {F : OL N E G n →ₗ[ℚ] OL N E G n} (hF : F (ϰO N) = 0) :
    F.mapMatrix (ϰm N (E := E) (G := G) (n := n)) = 0 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [ϰm, hF]
  · simp [ϰm, h]

omit [Fintype E] [Fintype G] [Fintype n] in
theorem Dx_ϰO (k : κL E G n) : Dx (CL N) k (ϰO N) = 0 := by
  rw [ϰO, Dx, dx_scal]; simp [CL, coordsN, scal]

omit [Fintype E] [Fintype G] in
/-- the ghost and connection entries are field functions -/
theorem Vf_FF (a : E × n × n) : FF (CL N) (Vf N src tgt (n := n) a) := by
  obtain ⟨e, i, j⟩ := a
  have hP : ∀ {s : ℚ} {F : OL N E G n →ₗ[ℚ] OL N E G n}, IsSDer s F →
      F.mapMatrix (ϰm N) = 0 → F.mapMatrix (Amat N e) = 0 →
      (∀ o, F.mapMatrix (cv N o) = 0) → F.mapMatrix (genV N src tgt e) = 0 := by
    intro s F hF h1 h2 h3
    refine mapMatrix_genB_eq_zero hF (P_MP e) (cv_MP _) (cv_MP _) ?_ (h3 _) (h3 _) N
    rw [mapMatrix_mul_even hF ϰm_MP, h1, h2, zero_mul, mul_zero, add_zero]
  constructor
  · intro a'
    have := hP (dθ_isSDer (Sum.inl a'))
      (mapMatrix_ϰm (dθ_scal _ _))
      (by ext x y; simp [Amat, dθ_scal])
      (by intro o; cases o <;> ext x y <;> simp [cv, cmat, dθ_θ])
    exact congrFun (congrFun this i) j
  · intro b'
    have := hP (dx_isSDer ((CL N).der (Sum.inr b')))
      (mapMatrix_ϰm (Dx_ϰO _))
      (by ext x y
          simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Amat, Matrix.of_apply, dx_scal]
          simp [CL, coordsN, scal])
      (by intro o; cases o <;> ext x y <;> simp [cv, cmat, dx_θ ((CL N).der _)])
    exact congrFun (congrFun this i) j

omit [Fintype E] [Fintype G] in
theorem Wf_FF (b : G × n × n) : FF (CL N) (Wf (E := E) (n := n) N b) := by
  obtain ⟨g, i, j⟩ := b
  have hW : ∀ {s : ℚ} {F : OL N E G n →ₗ[ℚ] OL N E G n}, IsSDer s F →
      F.mapMatrix (ϰm N) = 0 → F.mapMatrix (cmat N g) = 0 →
      F.mapMatrix (ϰm N * (cmat N g * cmat N g)) = 0 := by
    intro s F hF h1 h2
    rw [mapMatrix_mul_even hF ϰm_MP, mapMatrix_mul_odd hF (cmat_MP g), h1, h2]
    simp
  constructor
  · intro a'
    have := hW (dθ_isSDer (Sum.inl a'))
      (mapMatrix_ϰm (dθ_scal _ _))
      (by ext x y; simp [cmat, dθ_θ])
    exact congrFun (congrFun this i) j
  · intro b'
    have := hW (dx_isSDer ((CL N).der (Sum.inr b')))
      (mapMatrix_ϰm (Dx_ϰO _))
      (by ext x y; simp [cmat, dx_θ ((CL N).der _)])
    exact congrFun (congrFun this i) j

omit [Fintype E] [Fintype G] in
theorem Vf_mem (a : E × n × n) : Vf N src tgt a ∈ Opar 1 := genV_MP a.1 a.2.1 a.2.2

omit [Fintype E] [Fintype G] in
theorem Wf_mem (b : G × n × n) : Wf (E := E) (n := n) N b ∈ Opar 0 := by
  have := MP_mul ϰm_MP (MP_mul (cmat_MP (N := N) (E := E) (n := n) b.1) (cmat_MP b.1))
  simp only [zero_add, show (1 + 1 : ZMod 2) = 0 from rfl] at this
  exact this b.2.1 b.2.2

/-- **the BV differential on fields is the lattice gauge vector field** -/
theorem ham_Slat_field {F : OL N E G n} (hF : FF (CL N) F) :
    ham (CL N) εP 1 (Slat N src tgt) F = Vlat N src tgt F := by
  rw [Slat, ham_Slin_field Vf_FF Wf_FF hF, fvf_eq_Vlat]

/-- **the master equation of lattice gauge theory, modulo `ϰ^{N−1}`** -/
theorem lattice_master (hN0 : 0 < N) :
    ϰO N * br (CL N) εP 1 (Slat N src tgt) (Slat N src tgt (n := n)) = 0 := by
  rw [Slat, selfBr_Slin Vf_mem Wf_mem Vf_FF Wf_FF, fvf_eq_Vlat, mul_smul_comm, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hA : ∀ a : E × n × n, ϰO N * Vlat N src tgt (Vf N src tgt a) = 0 := by
    rintro ⟨e, i, j⟩
    have h := congrFun (congrFun (lattice_closure_A (src := src) (tgt := tgt) (n := n) hN0 e) i) j
    rw [ϰm_mul_apply, LinearMap.mapMatrix_apply, Matrix.map_apply, Vlat_A] at h
    exact h
  have hc : ∀ b : G × n × n, Vlat N src tgt (Wf (E := E) (n := n) N b) = 0 := by
    rintro ⟨g, i, j⟩
    have h := congrFun (congrFun (lattice_closure_c (N := N) (src := src) (tgt := tgt) (n := n) g)
      i) j
    rw [LinearMap.mapMatrix_apply, Matrix.map_apply, Vlat_c] at h
    exact h
  have e1 : ∀ a : E × n × n, ϰO N * (θ (κL E G n) (MvPolynomial (κL E G n) (KN N)) (Sum.inl a) *
      Vlat N src tgt (Vf N src tgt a)) = 0 := fun a => by
    rw [← mul_assoc, ϰO_central, mul_assoc, hA, mul_zero]
  simp only [e1, hc, mul_zero, Finset.sum_const_zero, add_zero, smul_zero]

/-- **the cyclic L∞ structure of the lattice master action squares to zero modulo `ϰ^{N−1}`**, on all
functions, antifields included -/
theorem lattice_QS_sq (hN0 : 0 < N) (F : OL N E G n) :
    ϰO N * ham (CL N) εP 1 (Slat N src tgt) (ham (CL N) εP 1 (Slat N src tgt) F) = 0 := by
  have hsq := ham_sq (CL N) εP (Slin_mem (C := CL N (E := E) (G := G) (n := n))
    (V := Vf N src tgt) (W := Wf (E := E) N) Vf_mem Wf_mem) {C (κb N)}
    (by rintro t rfl k; simp [CL, coordsN]) (coordsN_gen N _)
  have := congrArg (fun L => ϰO N * L F) hsq
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [Slat, this, mul_smul_comm, ← ham_central (CL N) εP (-1)
    (ϰO_mem (N := N) (E := E) (G := G) (n := n))
    (fun k => dθ_scal _ _) (fun k => Dx_ϰO k),
    ← Slat, lattice_master hN0, ham_zero, LinearMap.zero_apply, smul_zero]

/-! ### Reading off the ϰ-coefficients -/

/-- the coefficient of `ϰʲ · m` in a super function (a Grassmann-valued number) -/
noncomputable def cO (N j : ℕ) (m : κL E G n →₀ ℕ) : OL N E G n →ₗ[ℚ] Λ (κL E G n) ⊗[ℚ] ℚ :=
  LinearMap.lTensor _ (cP N j m)

omit [Fintype E] [Fintype G] [Fintype n] in
theorem cO_shift {j : ℕ} (hj : j + 1 < N) (m : κL E G n →₀ ℕ) (y : OL N E G n) :
    cO N (j + 1) m (ϰO N * y) = cO N j m y := by
  induction y using TensorProduct.inductionOn with
  | tmul a p =>
    rw [ϰO, scal, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [cO, LinearMap.lTensor_tmul, cP_shift hj]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

omit [Fintype E] [Fintype G] [Fintype n] in
/-- `ϰ y = 0` kills the `ϰʲ`-coefficients of `y` for `j < N − 1` -/
theorem coeff_eq_zero_of_ϰ_mul {j : ℕ} (hj : j + 1 < N) (m : κL E G n →₀ ℕ) {y : OL N E G n}
    (h : ϰO N * y = 0) : cO N j m y = 0 := by
  rw [← cO_shift hj, h, map_zero]

/-- **the master equation of lattice gauge theory, order by order**: every `ϰʲ`-coefficient of
`(S_lat, S_lat)` with `j < N − 1` vanishes -/
theorem lattice_master_coeff {j : ℕ} (hj : j + 1 < N) (m : κL E G n →₀ ℕ) :
    cO N j m (br (CL N) εP 1 (Slat N src tgt) (Slat N src tgt (n := n))) = 0 :=
  coeff_eq_zero_of_ϰ_mul hj m (lattice_master (by omega))

/-- **the L∞ relations of the lattice master action, order by order** -/
theorem lattice_QS_sq_coeff {j : ℕ} (hj : j + 1 < N) (m : κL E G n →₀ ℕ) (F : OL N E G n) :
    cO N j m (ham (CL N) εP 1 (Slat N src tgt) (ham (CL N) εP 1 (Slat N src tgt) F)) = 0 :=
  coeff_eq_zero_of_ϰ_mul hj m (lattice_QS_sq (by omega) F)

end Lattice

end SRFormal.BV
