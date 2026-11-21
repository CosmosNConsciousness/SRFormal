/-
# Cohomology and the Hodge decomposition of C_N (P1 §4.3, P2 §6.2)

* `ker d` and `ker dᵀ` are the constant cochains (over any commutative ring).
* Over a field, `b₀ = dim ker d = 1` and `b₁ = dim (Ω¹ ⧸ im d) = 1`, and also `dim ker dᵀ = 1`.
* `im d` is the space of 1-cochains with zero sum.
* Over `ℝ`: `im d ⟂ ker dᵀ` for the standard inner product, `Ω¹ = im d ⊕ ker dᵀ`, and the
  harmonic (Coulomb-gauge) part of a 1-cochain is its mean. `im d` is exactly the orthogonal
  complement of `ker dᵀ`.
-/
import SRFormal.U1.PassGraph

namespace SRFormal.U1

open Matrix

variable {N : ℕ} [NeZero N]

section Ring

variable {R : Type*} [CommRing R]

/-- The constant cochain with value `c`. -/
def const (N : ℕ) {R : Type*} (c : R) : Fin N → R := fun _ => c

omit [CommRing R] in
/-- A function on `Fin N` with `f (j+1) = f j` for all `j` is constant. -/
theorem eq_const_of_succ_eq {f : Fin N → R} (h : ∀ j, f (j + 1) = f j) :
    f = const N (f 0) := by
  have key : ∀ n : ℕ, f (Fin.ofNat N n) = f 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : Fin.ofNat N (n + 1) = Fin.ofNat N n + 1 := by
        ext; simp [Fin.val_add, Nat.add_mod]
      rw [this, h, ih]
  funext j
  have hj : Fin.ofNat N j.val = j := by ext; simp
  simpa [hj, const] using key j.val

/-- `ker d` is the constants: `dφ = 0` iff `φ` is constant. -/
theorem incidence_mulVec_eq_zero_iff (φ : Fin N → R) :
    incidence N R *ᵥ φ = 0 ↔ ∃ c, φ = const N c := by
  rw [incidence_mulVec]
  constructor
  · intro h
    exact ⟨φ 0, eq_const_of_succ_eq fun j => sub_eq_zero.mp (congrFun h j)⟩
  · rintro ⟨c, rfl⟩
    funext j
    simp [const]

/-- `ker dᵀ` is the constants: `dᵀψ = 0` iff `ψ` is constant. -/
theorem incidence_transpose_mulVec_eq_zero_iff (ψ : Fin N → R) :
    (incidence N R)ᵀ *ᵥ ψ = 0 ↔ ∃ c, ψ = const N c := by
  rw [incidence_transpose_mulVec]
  constructor
  · intro h
    refine ⟨ψ 0, eq_const_of_succ_eq fun j => ?_⟩
    have := sub_eq_zero.mp (congrFun h (j + 1))
    simpa using this.symm
  · rintro ⟨c, rfl⟩
    funext j
    simp [const]

/-- `(dφ) · ψ = φ · (dᵀψ)` for the standard pairing. -/
theorem incidence_dotProduct (φ ψ : Fin N → R) :
    (incidence N R *ᵥ φ) ⬝ᵥ ψ = φ ⬝ᵥ ((incidence N R)ᵀ *ᵥ ψ) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- `im d ⟂ ker dᵀ`: an exact 1-cochain is orthogonal to every harmonic one. -/
theorem exact_dotProduct_harmonic (φ h : Fin N → R) (hh : (incidence N R)ᵀ *ᵥ h = 0) :
    (incidence N R *ᵥ φ) ⬝ᵥ h = 0 := by
  rw [incidence_dotProduct, hh, dotProduct_zero]

/-- An exact 1-cochain has zero sum. -/
theorem sum_incidence_mulVec (φ : Fin N → R) : ∑ j, (incidence N R *ᵥ φ) j = 0 := by
  rw [incidence_mulVec]
  simp only [Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

end Ring

section Field

variable (K : Type*) [Field K]

/-- `ker d` as a submodule: the span of the constant `1`. -/
theorem ker_incidence : LinearMap.ker (incidence N K).mulVecLin = K ∙ const N 1 := by
  ext φ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, incidence_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, by funext; simp [const]⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by funext; simp [const]⟩

/-- `ker dᵀ` as a submodule: the span of the constant `1`. -/
theorem ker_incidence_transpose :
    LinearMap.ker (incidence N K)ᵀ.mulVecLin = K ∙ const N 1 := by
  ext φ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, incidence_transpose_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, by funext; simp [const]⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by funext; simp [const]⟩

theorem const_one_ne_zero : const N (1 : K) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [const] at this

/-- `b₀ = 1`. -/
theorem finrank_ker_incidence : Module.finrank K (LinearMap.ker (incidence N K).mulVecLin) = 1 := by
  rw [ker_incidence, finrank_span_singleton (const_one_ne_zero K)]

/-- `dim ker dᵀ = 1` (the harmonic 1-cochains). -/
theorem finrank_ker_incidence_transpose :
    Module.finrank K (LinearMap.ker (incidence N K)ᵀ.mulVecLin) = 1 := by
  rw [ker_incidence_transpose, finrank_span_singleton (const_one_ne_zero K)]

/-- `dim im d = N − 1`. -/
theorem finrank_range_incidence :
    Module.finrank K (LinearMap.range (incidence N K).mulVecLin) = N - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (incidence N K).mulVecLin
  rw [finrank_ker_incidence, Module.finrank_fin_fun] at h
  omega

/-- `b₁ = dim (Ω¹ ⧸ im d) = 1`. -/
theorem finrank_cokernel_incidence :
    Module.finrank K ((Fin N → K) ⧸ LinearMap.range (incidence N K).mulVecLin) = 1 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (incidence N K).mulVecLin)
  rw [finrank_range_incidence, Module.finrank_fin_fun] at h
  have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  omega

/-- The sum of a cochain, as a linear functional. -/
def sumLin : (Fin N → K) →ₗ[K] K where
  toFun ψ := ∑ j, ψ j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- `im d` is the space of 1-cochains with zero sum. -/
theorem range_incidence_eq_ker_sum :
    LinearMap.range (incidence N K).mulVecLin = LinearMap.ker (sumLin K (N := N)) := by
  have hle : LinearMap.range (incidence N K).mulVecLin ≤ LinearMap.ker (sumLin K (N := N)) := by
    rintro _ ⟨φ, rfl⟩
    exact sum_incidence_mulVec φ
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hsurj : LinearMap.range (sumLin K (N := N)) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun c => ⟨Pi.single 0 c, ?_⟩
    simp [sumLin]
  have h := LinearMap.finrank_range_add_finrank_ker (sumLin K (N := N))
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  rw [finrank_range_incidence]
  omega

/-- A 1-cochain is exact iff its sum is zero. -/
theorem mem_range_incidence_iff (ψ : Fin N → K) :
    (∃ φ, incidence N K *ᵥ φ = ψ) ↔ ∑ j, ψ j = 0 := by
  have := congrArg (ψ ∈ ·) (range_incidence_eq_ker_sum K (N := N))
  simpa [sumLin] using this

end Field

section Real

/-- The mean of a cochain. -/
noncomputable def mean (ψ : Fin N → ℝ) : ℝ := (∑ j, ψ j) / N

/-- The harmonic part of a 1-cochain: the constant cochain at its mean. -/
noncomputable def harmonicProj : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun ψ := const N (mean ψ)
  map_add' _ _ := by funext; simp [const, mean, Finset.sum_add_distrib, add_div]
  map_smul' _ _ := by funext; simp [const, mean, ← Finset.mul_sum, mul_div_assoc]

omit [NeZero N] in
theorem harmonicProj_apply (ψ : Fin N → ℝ) : harmonicProj ψ = const N (mean ψ) := rfl

theorem natCast_ne_zero : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

theorem mean_const (c : ℝ) : mean (const N c) = c := by
  simp [mean, const, Finset.card_univ, Fintype.card_fin]
  field_simp [natCast_ne_zero (N := N)]

/-- The harmonic part is harmonic: `dᵀ (pr ψ) = 0`. -/
theorem harmonicProj_harmonic (ψ : Fin N → ℝ) : (incidence N ℝ)ᵀ *ᵥ harmonicProj ψ = 0 :=
  (incidence_transpose_mulVec_eq_zero_iff _).mpr ⟨_, rfl⟩

/-- The remainder `ψ − pr ψ` is exact. -/
theorem sub_harmonicProj_exact (ψ : Fin N → ℝ) :
    ∃ φ, incidence N ℝ *ᵥ φ = ψ - harmonicProj ψ := by
  rw [mem_range_incidence_iff]
  simp only [Pi.sub_apply, harmonicProj_apply, const, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  field_simp [natCast_ne_zero (N := N)]
  ring

/-- **Hodge decomposition.** Every 1-cochain is `dφ + h` with `h` harmonic (`dᵀh = 0`), and
the harmonic part is unique: it is the constant part `pr ψ` (discrete Coulomb gauge). -/
theorem hodge_decomposition (ψ : Fin N → ℝ) :
    ∃! h : Fin N → ℝ, (incidence N ℝ)ᵀ *ᵥ h = 0 ∧ ∃ φ, ψ = incidence N ℝ *ᵥ φ + h := by
  refine ⟨harmonicProj ψ, ⟨harmonicProj_harmonic ψ, ?_⟩, ?_⟩
  · obtain ⟨φ, hφ⟩ := sub_harmonicProj_exact ψ
    exact ⟨φ, by rw [hφ, sub_add_cancel]⟩
  · rintro h ⟨hh, φ, rfl⟩
    obtain ⟨c, rfl⟩ := (incidence_transpose_mulVec_eq_zero_iff h).mp hh
    rw [harmonicProj_apply]
    congr 1
    simp only [mean, Pi.add_apply, Finset.sum_add_distrib, sum_incidence_mulVec, zero_add]
    rw [← mean, mean_const]

/-- `Ω¹ = im d ⊕ ker dᵀ` as submodules. -/
theorem isCompl_range_ker :
    IsCompl (LinearMap.range (incidence N ℝ).mulVecLin)
      (LinearMap.ker (incidence N ℝ)ᵀ.mulVecLin) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨φ, rfl⟩ hx
    have h0 := exact_dotProduct_harmonic φ _ hx
    simpa using h0
  · rw [codisjoint_iff, eq_top_iff]
    rintro ψ -
    obtain ⟨φ, hφ⟩ := sub_harmonicProj_exact ψ
    have : ψ = (incidence N ℝ).mulVecLin φ + harmonicProj ψ := by
      rw [Matrix.mulVecLin_apply, hφ, sub_add_cancel]
    rw [this]
    exact Submodule.add_mem_sup ⟨φ, rfl⟩ (harmonicProj_harmonic ψ)

/-- `im d` is the orthogonal complement of `ker dᵀ`. -/
theorem exact_iff_orthogonal_harmonic (ψ : Fin N → ℝ) :
    (∃ φ, incidence N ℝ *ᵥ φ = ψ) ↔
      ∀ h, (incidence N ℝ)ᵀ *ᵥ h = 0 → ψ ⬝ᵥ h = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ h hh
    exact exact_dotProduct_harmonic φ h hh
  · intro H
    rw [mem_range_incidence_iff]
    have := H (const N 1) ((incidence_transpose_mulVec_eq_zero_iff _).mpr ⟨1, rfl⟩)
    simpa [dotProduct, const] using this

/-- `pr` is the orthogonal projection onto `ker dᵀ`: it is idempotent, and `ψ − pr ψ` is
orthogonal to every harmonic cochain. -/
theorem harmonicProj_idem (ψ : Fin N → ℝ) : harmonicProj (harmonicProj ψ) = harmonicProj ψ := by
  rw [harmonicProj_apply (harmonicProj ψ), harmonicProj_apply, mean_const]

theorem sub_harmonicProj_orthogonal (ψ h : Fin N → ℝ) (hh : (incidence N ℝ)ᵀ *ᵥ h = 0) :
    (ψ - harmonicProj ψ) ⬝ᵥ h = 0 := by
  obtain ⟨φ, hφ⟩ := sub_harmonicProj_exact ψ
  rw [← hφ]
  exact exact_dotProduct_harmonic φ h hh

end Real

end SRFormal.U1
