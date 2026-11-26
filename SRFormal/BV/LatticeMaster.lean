/-
Stage 21, M4 (card 140): the non-abelian lattice gauge theory on a graph, with odd ghosts.

Model. A finite graph with edges `E`, vertices `Option G` (`none` is the base vertex `v₀`, where the
ghost vanishes: P2's based ghosts `c(v₀) = 0`), `src`, `tgt : E → Option G`; structure algebra
`𝔤 = gl_n`. Coordinates: even `A_e(i,j)`, `c‡_g(i,j)`, odd `A‡_e(i,j)`, `c_g(i,j)`, over the truncated
interaction parameter `ℚ[ϰ]/(ϰᴺ)` of P2 Def filtration (the vertices `ℓ_k` carry `ϰ^{k−1}`).
The odd vector field `V` of the lattice gauge algebra:
  `V A_e = β(ad_{ϰA_e}) c_{s(e)} − β(−ad_{ϰA_e}) c_{t(e)}` (card 136's Bernoulli generator),
  `V c_g = ϰ c_g²`.
Proved: `ϰ V²(A_e) = 0` and `V²(c_g) = 0`, hence `ϰ V² = 0` on all functions: the gauge algebra closes
modulo `ϰ^{N−1}`, for every truncation order `N`.
-/
import SRFormal.BV.LatticeClosure
import SRFormal.BV.AbelianMaster

namespace SRFormal.BV

open SRFormal.Super SRFormal.HDA MvPolynomial

/-! ### Truncated interaction parameter -/

/-- `ℚ[ϰ]/(ϰᴺ)` -/
abbrev KN (N : ℕ) := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ N}

/-- the interaction parameter `ϰ` -/
noncomputable def κb (N : ℕ) : KN N := Ideal.Quotient.mk _ Polynomial.X

theorem κb_pow (N : ℕ) : κb N ^ N = 0 := by
  rw [κb, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

/-- polynomial even coordinates over `ℚ[ϰ]/(ϰᴺ)` -/
noncomputable def coordsN (N : ℕ) (κ : Type*) [DecidableEq κ] :
    EvenCoords κ (MvPolynomial κ (KN N)) where
  x := X
  u k := (pderiv k).toLinearMap.restrictScalars ℚ
  der k := ⟨fun p q => by simp; ring⟩
  ux k l := by simp [Pi.single_apply, eq_comm]
  comm k l p := pderiv_comm k l p

theorem coordsN_gen (N : ℕ) (κ : Type*) [DecidableEq κ] :
    Algebra.adjoin ℚ (Set.range (coordsN N κ).x ∪ {C (κb N)}) = ⊤ := by
  refine eq_top_iff.mpr fun p _ => ?_
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction f using Polynomial.induction_on with
    | C r =>
      have : (C (Ideal.Quotient.mk _ (Polynomial.C r)) : MvPolynomial κ (KN N)) =
          algebraMap ℚ _ r := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ r
    | add f g hf hg => rw [map_add, map_add]; exact Subalgebra.add_mem _ hf hg
    | monomial k r ih =>
      have : (C (Ideal.Quotient.mk _ (Polynomial.C r * Polynomial.X ^ (k + 1))) :
          MvPolynomial κ (KN N)) =
          C (Ideal.Quotient.mk _ (Polynomial.C r * Polynomial.X ^ k)) * C (κb N) := by
        rw [κb, ← map_mul, ← map_mul, pow_succ, mul_assoc]
      rw [this]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (Or.inr rfl))
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p k hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩))

theorem vf_scal_x {κ P : Type*} [Fintype κ] [DecidableEq κ] [CommRing P] [Algebra ℚ P]
    (C : EvenCoords κ P) (a b : κ → 𝒪 κ P) (k : κ) : vf a C.u b (scal (C.x k)) = a k := by
  rw [vf_scal]
  simp only [C.ux]
  rw [Finset.sum_eq_single k]
  · simp [scal, ← Algebra.TensorProduct.one_def]
  · intro l _ hl; simp [hl, scal]
  · simp

/-! ### Parity of matrices -/

section MatPar

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [CommRing P] [Algebra ℚ P]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- all entries of `M` have parity `i` -/
def MP (i : ZMod 2) (M : Matrix n n (𝒪 κ P)) : Prop := ∀ a b, M a b ∈ Opar i

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
theorem MP_mul {i j : ZMod 2} {M M' : Matrix n n (𝒪 κ P)} (h : MP i M) (h' : MP j M') :
    MP (i + j) (M * M') := fun a c => by
  rw [Matrix.mul_apply]; exact Submodule.sum_mem _ fun b _ => mul_mem_Opar (h a b) (h' b c)

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
theorem MP_add {i : ZMod 2} {M M' : Matrix n n (𝒪 κ P)} (h : MP i M) (h' : MP i M') :
    MP i (M + M') := fun a b => Submodule.add_mem _ (h a b) (h' a b)

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
theorem MP_sub {i : ZMod 2} {M M' : Matrix n n (𝒪 κ P)} (h : MP i M) (h' : MP i M') :
    MP i (M - M') := fun a b => Submodule.sub_mem _ (h a b) (h' a b)

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
theorem MP_smul {i : ZMod 2} (r : ℚ) {M : Matrix n n (𝒪 κ P)} (h : MP i M) : MP i (r • M) :=
  fun a b => Submodule.smul_mem _ r (h a b)

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] in
theorem MP_zero {i : ZMod 2} : MP i (0 : Matrix n n (𝒪 κ P)) := fun _ _ => Submodule.zero_mem _

omit [Fintype κ] [DecidableEq κ] in
theorem MP_scalar {x : 𝒪 κ P} (hx : x ∈ Opar 0) : MP 0 (Matrix.scalar n x) := fun a b => by
  by_cases h : a = b
  · subst h; simpa using hx
  · simp [h]

omit [Fintype κ] [DecidableEq κ] in
theorem MP_one : MP 0 (1 : Matrix n n (𝒪 κ P)) := by
  have := MP_scalar (n := n) (scal_mem (I := κ) (1 : P)); simpa [scal_one] using this

omit [Fintype κ] [DecidableEq κ] in
theorem MP_pow {M : Matrix n n (𝒪 κ P)} (h : MP 0 M) (k : ℕ) : MP 0 (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact MP_one
  | succ k ih => rw [pow_succ]; simpa using MP_mul ih h

omit [Fintype κ] [DecidableEq κ] in
theorem MP_adOp {i : ZMod 2} {A X : Matrix n n (𝒪 κ P)} (hA : MP 0 A) (hX : MP i X) :
    MP i (adOp A X) := by
  simp only [adOp, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  exact MP_sub (by simpa using MP_mul hA hX) (by simpa using MP_mul hX hA)

omit [Fintype κ] [DecidableEq κ] in
theorem MP_evalT {i : ZMod 2} {A X : Matrix n n (𝒪 κ P)} (hA : MP 0 A) (hX : MP i X) (N : ℕ)
    (f : PowerSeries ℚ) : MP i (evalT N f (adOp A) X) := by
  rw [evalT_eq_sum, LinearMap.sum_apply]
  have hp : ∀ k, MP i ((adOp A ^ k) X) := by
    intro k
    induction k with
    | zero => simpa using hX
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact MP_adOp hA ih
  intro a b
  rw [Matrix.sum_apply]
  exact Submodule.sum_mem _ fun k _ => by
    rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hp k a b)

omit [Fintype κ] [DecidableEq κ] in
theorem MP_genB {A X Y : Matrix n n (𝒪 κ P)} (hA : MP 0 A) (hX : MP 1 X) (hY : MP 1 Y) (N : ℕ) :
    MP 1 (genB N A X Y) :=
  MP_sub (MP_evalT hA hX N _) (MP_evalT hA hY N _)

omit [Fintype κ] [DecidableEq κ] in
theorem MP_exp {A : Matrix n n (𝒪 κ P)} (hA : MP 0 A) (hn : IsNilpotent A) :
    MP 0 (IsNilpotent.exp A) := by
  obtain ⟨k, hk⟩ := hn
  rw [IsNilpotent.exp_eq_sum hk]
  intro a b
  rw [Matrix.sum_apply]
  exact Submodule.sum_mem _ fun j _ => by
    rw [Matrix.smul_apply]; exact Submodule.smul_mem _ _ (MP_pow hA j a b)

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- the Leibniz rule for matrices, even left factor -/
theorem mapMatrix_mul_even {s : ℚ} {F : 𝒪 κ P →ₗ[ℚ] 𝒪 κ P} (hF : IsSDer s F)
    {M : Matrix n n (𝒪 κ P)} (hM : MP 0 M) (M' : Matrix n n (𝒪 κ P)) :
    F.mapMatrix (M * M') = F.mapMatrix M * M' + M * F.mapMatrix M' := by
  ext a c
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
    hF.leib0 _ _ (hM _ _), Finset.sum_add_distrib, Matrix.add_apply]

omit [Fintype κ] [DecidableEq κ] [DecidableEq n] in
/-- the Leibniz rule for matrices, odd left factor -/
theorem mapMatrix_mul_odd {s : ℚ} {F : 𝒪 κ P →ₗ[ℚ] 𝒪 κ P} (hF : IsSDer s F)
    {M : Matrix n n (𝒪 κ P)} (hM : MP 1 M) (M' : Matrix n n (𝒪 κ P)) :
    F.mapMatrix (M * M') = F.mapMatrix M * M' + s • (M * F.mapMatrix M') := by
  ext a c
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
    hF.leib1 _ _ (hM _ _), Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply,
    Finset.smul_sum]

omit [Fintype κ] [DecidableEq κ] [Fintype n] in
theorem mapMatrix_one {s : ℚ} {F : 𝒪 κ P →ₗ[ℚ] 𝒪 κ P} (hF : IsSDer s F) :
    F.mapMatrix (1 : Matrix n n (𝒪 κ P)) = 0 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [hF.map_one]
  · simp [h]

end MatPar

/-! ### Central multipliers -/

section Central

variable {R : Type*} [Ring R] [Algebra ℚ R]

theorem adOp_pow_central {Z A : R} (hZ : ∀ W, Z * W = W * Z) (k : ℕ) (X : R) :
    (adOp A ^ k) (Z * X) = Z * (adOp A ^ k) X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    have : adOp A (Z * X) = Z * adOp A X := by
      simp only [adOp, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [mul_sub, ← mul_assoc A, ← hZ A, mul_assoc, mul_assoc]
    rw [this, ih]

theorem evalT_central {Z A : R} (hZ : ∀ W, Z * W = W * Z) (N : ℕ) (f : PowerSeries ℚ) (X : R) :
    evalT N f (adOp A) (Z * X) = Z * evalT N f (adOp A) X := by
  rw [evalT_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, adOp_pow_central hZ, mul_smul_comm]

theorem genB_central {Z A : R} (hZ : ∀ W, Z * W = W * Z) (N : ℕ) (X Y : R) :
    genB N A (Z * X) (Z * Y) = Z * genB N A X Y := by
  rw [genB, genB, evalT_central hZ, evalT_central hZ, mul_sub]

theorem adOp_central_mul {Z A : R} (hZ : ∀ W, Z * W = W * Z) :
    adOp (Z * A) = LinearMap.mulLeft ℚ Z * adOp A := by
  ext X
  rw [mul_apply_eq_comp]
  simp only [adOp, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_sub, ← mul_assoc X, ← hZ X, mul_assoc, mul_assoc]

theorem nilpotent_central {Z A : R} (hZ : ∀ W, Z * W = W * Z) {N : ℕ} (hZN : Z ^ N = 0) :
    (Z * A) ^ N = 0 ∧ adOp (Z * A) ^ N = 0 := by
  have hc : Commute Z A := hZ A
  refine ⟨by rw [hc.mul_pow, hZN, zero_mul], ?_⟩
  have hc' : Commute (LinearMap.mulLeft ℚ Z) (adOp A) := by
    refine LinearMap.ext fun X => ?_
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
    show Z * adOp A X = adOp A (Z * X)
    have := adOp_pow_central (A := A) hZ 1 X
    simpa using this.symm
  rw [adOp_central_mul hZ, hc'.mul_pow, LinearMap.pow_mulLeft, hZN, LinearMap.mulLeft_zero_eq_zero,
    zero_mul]

end Central

/-! ### The lattice model -/

section Lattice

variable (N : ℕ) {E G n : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype n] [DecidableEq n] (src tgt : E → Option G)

/-- coordinate index: `(e, i, j)` for `A`, `A‡`; `(g, i, j)` for `c‡`, `c` -/
abbrev κL (E G n : Type*) := (E × n × n) ⊕ (G × n × n)

abbrev OL (N : ℕ) (E G n : Type*) [DecidableEq E] [DecidableEq G] [DecidableEq n] :=
  𝒪 (κL E G n) (MvPolynomial (κL E G n) (KN N))

noncomputable abbrev CL : EvenCoords (κL E G n) (MvPolynomial (κL E G n) (KN N)) :=
  coordsN N (κL E G n)

/-- `ϰ` in `𝒪`, and as a scalar matrix -/
noncomputable def ϰO : OL N E G n := scal (C (κb N))
noncomputable def ϰm : Matrix n n (OL N E G n) := Matrix.scalar n (ϰO N)

/-- the coordinate matrices -/
noncomputable def Amat (e : E) : Matrix n n (OL N E G n) :=
  Matrix.of fun i j => scal (X (Sum.inl (e, i, j)))
noncomputable def cmat (g : G) : Matrix n n (OL N E G n) :=
  Matrix.of fun i j => θ _ _ (Sum.inr (g, i, j))
/-- the ghost at a vertex, zero at the base vertex `v₀ = none` -/
noncomputable def cv : Option G → Matrix n n (OL N E G n) := fun o => o.elim 0 (cmat N)

/-- the generator on an edge: `β(ad_{ϰA}) c_s − β(−ad_{ϰA}) c_t` -/
noncomputable def genV (e : E) : Matrix n n (OL N E G n) :=
  genB N (ϰm N * Amat N e) (cv N (src e)) (cv N (tgt e))

/-- the coefficients of the lattice gauge vector field -/
noncomputable def aV : κL E G n → OL N E G n :=
  Sum.elim (fun k => genV N src tgt k.1 k.2.1 k.2.2) (fun _ => 0)
noncomputable def bV : κL E G n → OL N E G n :=
  Sum.elim (fun _ => 0)
    (fun k => ((ϰm N * (cmat N k.1 * cmat N k.1) : Matrix n n (OL N E G n)) k.2.1 k.2.2))

/-- **the lattice gauge vector field** -/
noncomputable def Vlat : OL N E G n →ₗ[ℚ] OL N E G n := vf (aV N src tgt) (CL N).u (bV N)

variable {N src tgt}

omit [Fintype E] [Fintype G] [Fintype n] in
theorem ϰO_mem : ϰO N (E := E) (G := G) (n := n) ∈ Opar 0 := scal_mem _

omit [Fintype E] [Fintype G] [Fintype n] in
theorem ϰO_central (W : OL N E G n) : ϰO N * W = W * ϰO N := Oeven_comm ϰO_mem W

omit [Fintype E] [Fintype G] in
theorem ϰm_central (W : Matrix n n (OL N E G n)) : ϰm N * W = W * ϰm N :=
  (Matrix.scalar_commute _ (fun r => ϰO_central r) W)

omit [Fintype E] [Fintype G] [Fintype n] in
theorem ϰO_pow (k : ℕ) : ϰO N (E := E) (G := G) (n := n) ^ k = scal (C (κb N ^ k)) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, map_one, scal_one]
  | succ k ih => rw [pow_succ, ih, pow_succ, map_mul, scal_mul]; rfl

omit [Fintype E] [Fintype G] in
theorem ϰm_pow : ϰm N (E := E) (G := G) (n := n) ^ N = 0 := by
  rw [ϰm, ← map_pow, ϰO_pow, κb_pow, map_zero]
  simp [scal]

omit [Fintype E] [Fintype G] [Fintype n] in
theorem Amat_MP (e : E) : MP 0 (Amat N (G := G) (n := n) e) := fun _ _ => scal_mem _
omit [Fintype E] [Fintype G] [Fintype n] in
theorem cmat_MP (g : G) : MP 1 (cmat N (E := E) (n := n) g) := fun _ _ => θ_mem _
omit [Fintype E] [Fintype G] [Fintype n] in
theorem cv_MP (o : Option G) : MP 1 (cv N (E := E) (n := n) o) := by
  cases o with
  | none => exact MP_zero
  | some g => exact cmat_MP g
omit [Fintype E] [Fintype G] in
theorem ϰm_MP : MP 0 (ϰm N (E := E) (G := G) (n := n)) := MP_scalar ϰO_mem

omit [Fintype E] [Fintype G] in
theorem P_MP (e : E) : MP 0 (ϰm N * Amat N (G := G) (n := n) e) := by
  simpa using MP_mul ϰm_MP (Amat_MP e)

omit [Fintype E] [Fintype G] in
theorem genV_MP (e : E) : MP 1 (genV N src tgt (n := n) e) :=
  MP_genB (P_MP e) (cv_MP _) (cv_MP _) N

theorem Vlat_odd : IsOddDer (Vlat N src tgt (n := n)) := by
  refine vf_odd (CL N).der (fun k => ?_) (fun k => ?_)
  · rcases k with ⟨e, i, j⟩ | k
    · exact genV_MP e i j
    · exact Submodule.zero_mem _
  · rcases k with k | ⟨g, i, j⟩
    · exact Submodule.zero_mem _
    · have := MP_mul ϰm_MP (MP_mul (cmat_MP (N := N) (E := E) (n := n) g) (cmat_MP g))
      simp only [zero_add, show (1 + 1 : ZMod 2) = 0 from rfl] at this
      exact this i j

theorem Vlat_A (e : E) : (Vlat N src tgt).mapMatrix (Amat N e) = genV N src tgt (n := n) e := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Amat, Matrix.of_apply, Vlat]
  rw [show (X (Sum.inl (e, i, j)) : MvPolynomial (κL E G n) (KN N)) = (CL N).x (Sum.inl (e, i, j))
    from rfl, vf_scal_x]
  rfl

theorem Vlat_c (g : G) : (Vlat N src tgt).mapMatrix (cmat N g) =
    ϰm N * (cmat N (E := E) (n := n) g * cmat N g) := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, cmat, Matrix.of_apply, Vlat]
  rw [vf_θ _ (CL N).der]
  rfl

theorem Vlat_cv (o : Option G) : (Vlat N src tgt).mapMatrix (cv N o) =
    ϰm N * (cv N (E := E) (n := n) o * cv N o) := by
  cases o with
  | none => simp [cv]
  | some g => exact Vlat_c g

theorem Vlat_ϰO : Vlat N src tgt (ϰO N (E := E) (G := G) (n := n)) = 0 := by
  rw [Vlat, ϰO, vf_scal]
  simp [CL, coordsN, scal]

theorem Vlat_ϰm : (Vlat N src tgt).mapMatrix (ϰm N (E := E) (G := G) (n := n)) = 0 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [ϰm, Vlat_ϰO]
  · simp [ϰm, h]

/-- `V(ϰ M) = ϰ V(M)` -/
theorem Vlat_ϰm_mul (M : Matrix n n (OL N E G n)) :
    (Vlat N src tgt).mapMatrix (ϰm N * M) = ϰm N * (Vlat N src tgt).mapMatrix M := by
  rw [mapMatrix_mul_even Vlat_odd.toIsSDer ϰm_MP, Vlat_ϰm, zero_mul, zero_add]

theorem Vlat_P (e : E) : (Vlat N src tgt).mapMatrix (ϰm N * Amat N e) =
    genB N (ϰm N * Amat N (G := G) (n := n) e) (ϰm N * cv N (src e)) (ϰm N * cv N (tgt e)) := by
  rw [Vlat_ϰm_mul, Vlat_A, genV, genB_central ϰm_central]

theorem Vlat_C (o : Option G) : (Vlat N src tgt).mapMatrix (ϰm N * cv N o) =
    (ϰm N * cv N (E := E) (n := n) o) * (ϰm N * cv N o) := by
  rw [Vlat_ϰm_mul, Vlat_cv, mul_assoc, ← mul_assoc (cv N o), ← ϰm_central (cv N o), mul_assoc]

/-- **the gauge algebra closes on the connection**: `ϰ V²(A_e) = 0` -/
theorem lattice_closure_A (hN0 : 0 < N) (e : E) :
    ϰm N * ((Vlat N src tgt).mapMatrix ((Vlat N src tgt).mapMatrix (Amat N (n := n) e))) = 0 := by
  set D : Matrix n n (OL N E G n) →ₗ[ℚ] Matrix n n (OL N E G n) := (Vlat N src tgt).mapMatrix
    with hD
  have hS := Vlat_odd (N := N) (src := src) (tgt := tgt) (n := n)
  obtain ⟨hnil, had⟩ := nilpotent_central (A := Amat N (G := G) (n := n) e) ϰm_central ϰm_pow
  have hP : IsNilpotent (ϰm N * Amat N (G := G) (n := n) e) := ⟨N, hnil⟩
  have hodd : ∀ {M : Matrix n n (OL N E G n)}, MP 1 M → ∀ X, D (M * X) = D M * X - M * D X := by
    intro M hM X
    rw [mapMatrix_mul_odd hS.toIsSDer hM, neg_one_smul, ← sub_eq_add_neg]
  have hE := closure_exp D hP hN0 had (mapMatrix_one hS.toIsSDer)
    (mapMatrix_mul_even hS.toIsSDer (P_MP e)) (mapMatrix_mul_even hS.toIsSDer (MP_exp (P_MP e) hP))
    (hodd (by simpa using MP_mul ϰm_MP (cv_MP (src e)))) (Vlat_P e) (Vlat_C _) (Vlat_C _)
  have hDP : MP 1 (D (ϰm N * Amat N e)) := by
    rw [Vlat_P]
    exact MP_genB (P_MP e) (by simpa using MP_mul ϰm_MP (cv_MP _))
      (by simpa using MP_mul ϰm_MP (cv_MP _)) N
  have h2 := closure_P D hP hN0 had (mapMatrix_one hS.toIsSDer)
    (mapMatrix_mul_even hS.toIsSDer (P_MP e)) (hodd hDP) hE
  rw [Vlat_ϰm_mul, Vlat_ϰm_mul] at h2
  exact h2

/-- **and on the ghosts**: `V²(c_g) = 0` -/
theorem lattice_closure_c (g : G) :
    (Vlat N src tgt).mapMatrix ((Vlat N src tgt).mapMatrix (cmat N (E := E) (n := n) g)) = 0 := by
  have hS := Vlat_odd (N := N) (src := src) (tgt := tgt) (n := n)
  rw [Vlat_c, Vlat_ϰm_mul, mapMatrix_mul_odd hS.toIsSDer (cmat_MP g), Vlat_c, neg_one_smul,
    ← mul_assoc (cmat N g) (ϰm N), ← ϰm_central (cmat N g), mul_assoc]
  simp only [mul_assoc, add_neg_cancel, mul_zero]

end Lattice

end SRFormal.BV
