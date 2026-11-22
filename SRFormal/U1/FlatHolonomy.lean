/-
# The flat holonomy J(C_N) at the U(1) level (P1, after Thm coreflection)

P1 §3.3 (the paragraph after Thm "Split idempotent and the gauge-fixed sector"):
"J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ). At X = C_N on the U(1) level, π₀Becoming_ω(C_N) = H²(S¹; ℤ) = 0, …
The gauge-fixed sector is all of π₀Being_ω(C_N) = J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ)
≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1), the harmonic projection onto ℋ¹ of §metric supplying H¹(C_N; ℝ) ≅ ℋ¹."

On the graph C_N (cellular cochains: C⁰ = C¹ = R^N, no 2-cells):

* `H1 R := C¹ ⧸ im δ⁰`; over any commutative ring the total-holonomy (sum) map gives
  `H1 R ≃ₗ[R] R` (`H1Equiv`), because `im δ⁰` is exactly the zero-sum cochains (`range_d_eq_ker_sum`,
  proved by partial sums, so it holds over ℤ as well as over a field);
* `H1Int : H¹(C_N; ℤ) → H¹(C_N; ℝ)` is induced by ℤ → ℝ, and `J := H¹(C_N; ℝ)/im H¹(C_N; ℤ)`;
  `JEquiv : J ≃+ ℝ/ℤ` (Mathlib's `AddCircle 1`), and `JEquivU1 : J ≃+ ℝ/2πℤ` (`U1Circle`, U(1));
* `H1RealEquivHarmonic : H¹(C_N; ℝ) ≃ₗ[ℝ] ℋ¹ = ker dᵀ`, from the Hodge decomposition (card 18);
* `H2 R := C² ⧸ im δ¹` with `C² = (Fin 0 → R)`: C_N has no 2-cells, so `H2 R` is trivial.
-/
import SRFormal.U1.Hodge
import SRFormal.U1.Circle

namespace SRFormal.U1

open Matrix

variable {N : ℕ} [NeZero N]

section Ring

variable (R : Type*) [CommRing R]

/-- The total holonomy of a 1-cochain: the sum over the edges of `C_N`. -/
def sumR : (Fin N → R) →ₗ[R] R where
  toFun ψ := ∑ j, ψ j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- The coboundary `δ⁰ = d : C⁰ → C¹` as a linear map. -/
abbrev dLin : (Fin N → R) →ₗ[R] (Fin N → R) := (incidence N R).mulVecLin

variable {R}

/-- Partial sums `φ k = ψ 0 + ⋯ + ψ (k-1)`. -/
def partialSum (ψ : Fin N → R) (k : Fin N) : R :=
  ∑ i ∈ Finset.range k.val, (if h : i < N then ψ ⟨i, h⟩ else 0)

/-- A zero-sum 1-cochain is the coboundary of its partial sums. -/
theorem incidence_partialSum (ψ : Fin N → R) (hψ : ∑ j, ψ j = 0) :
    incidence N R *ᵥ partialSum ψ = ψ := by
  rw [incidence_mulVec]
  funext j
  set g : ℕ → R := fun i => if h : i < N then ψ ⟨i, h⟩ else 0 with hg
  have hgj : g j.val = ψ j := by simp [hg]
  have hsum : ∑ i ∈ Finset.range N, g i = 0 := by
    rw [Finset.sum_range]; simpa [hg] using hψ
  show ∑ i ∈ Finset.range (j + 1).val, g i - ∑ i ∈ Finset.range j.val, g i = ψ j
  by_cases hj : j.val + 1 < N
  · have hval : (j + 1).val = j.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hj]
    rw [hval, Finset.sum_range_succ, hgj]
    abel
  · have hjN : j.val + 1 = N := by have := j.isLt; omega
    have hval : (j + 1).val = 0 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hjN, Nat.mod_self]
    have hsplit := Finset.sum_range_succ g j.val
    rw [hjN, hsum, hgj] at hsplit
    rw [hval, Finset.sum_range_zero]
    linear_combination hsplit

variable (R)

/-- `im δ⁰` is exactly the zero-sum 1-cochains, over any commutative ring. -/
theorem range_d_eq_ker_sum : LinearMap.range (dLin (N := N) R) = LinearMap.ker (sumR (N := N) R) := by
  ext ψ
  constructor
  · rintro ⟨φ, rfl⟩
    exact sum_incidence_mulVec φ
  · intro hψ
    exact ⟨partialSum ψ, incidence_partialSum ψ hψ⟩

/-- The total holonomy is onto. -/
theorem sumR_surjective : Function.Surjective (sumR (N := N) R) := fun c =>
  ⟨Pi.single 0 c, by simp [sumR]⟩

/-- The first cohomology `H¹(C_N; R) = C¹ ⧸ im δ⁰`. -/
abbrev H1 : Type _ := (Fin N → R) ⧸ LinearMap.range (dLin (N := N) R)

/-- **`H¹(C_N; R) ≅ R`**, by the total holonomy. -/
noncomputable def H1Equiv : H1 (N := N) R ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _ (range_d_eq_ker_sum R)).trans
    ((sumR (N := N) R).quotKerEquivOfSurjective (sumR_surjective R))

@[simp] theorem H1Equiv_mk (ψ : Fin N → R) :
    H1Equiv R (Submodule.Quotient.mk ψ : H1 (N := N) R) = ∑ j, ψ j := rfl

/-- The 2-cochains: `C_N` has no 2-cells, so there are none but `0`. -/
abbrev C2 : Type _ := Fin 0 → R

/-- The coboundary `δ¹ : C¹ → C²` (zero, as `C² = 0`). -/
def d1 : (Fin N → R) →ₗ[R] C2 R := 0

/-- The second cohomology `H²(C_N; R) = C² ⧸ im δ¹`. -/
abbrev H2 : Type _ := C2 R ⧸ LinearMap.range (d1 (N := N) R)

/-- **`H²(C_N; R) = 0`**: `C_N` has no 2-cells. -/
instance H2_subsingleton : Subsingleton (H2 (N := N) R) := by
  constructor
  rintro ⟨a⟩ ⟨b⟩
  exact congrArg _ (Subsingleton.elim a b)

omit [NeZero N] in
theorem H2_eq_zero (x : H2 (N := N) R) : x = 0 := Subsingleton.elim _ _

end Ring

/-! ## `J(C_N) = H¹(C_N; ℝ) / H¹(C_N; ℤ) ≅ ℝ/ℤ ≅ U(1)` -/

section J

/-- The integer cochains inside the real ones. -/
def castCochain : (Fin N → ℤ) →+ (Fin N → ℝ) where
  toFun a j := a j
  map_zero' := by funext j; simp
  map_add' a b := by funext j; simp

/-- `H¹(C_N; ℤ) → H¹(C_N; ℝ)`, induced by `ℤ → ℝ`. -/
noncomputable def H1Int : H1 (N := N) ℤ →+ H1 (N := N) ℝ :=
  (Submodule.liftQ (LinearMap.range (dLin (N := N) ℤ))
    ((Submodule.mkQ (LinearMap.range (dLin (N := N) ℝ))).toAddMonoidHom.comp
      (castCochain (N := N))).toIntLinearMap
    (by
      rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker]
      show (Submodule.Quotient.mk (castCochain (incidence N ℤ *ᵥ φ)) : H1 (N := N) ℝ) = 0
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨fun j => (φ j : ℝ), ?_⟩
      funext j
      simp [incidence_mulVec, castCochain])).toAddMonoidHom

theorem H1Int_mk (ψ : Fin N → ℤ) :
    H1Int (Submodule.Quotient.mk ψ : H1 (N := N) ℤ)
      = (Submodule.Quotient.mk (castCochain ψ) : H1 (N := N) ℝ) := rfl

theorem H1Equiv_H1Int (x : H1 (N := N) ℤ) :
    H1Equiv ℝ (H1Int x) = (H1Equiv ℤ x : ℝ) := by
  induction x using Submodule.Quotient.induction_on with
  | H ψ =>
    rw [H1Int_mk, H1Equiv_mk, H1Equiv_mk]
    simp [castCochain]

/-- **The flat holonomy `J(C_N) = H¹(C_N; ℝ) / H¹(C_N; ℤ)`**, the quotient by the image of the
integral classes. -/
abbrev J : Type := H1 (N := N) ℝ ⧸ (H1Int (N := N)).range

/-- The image of `H¹(C_N; ℤ)` under `H¹(C_N; ℝ) ≅ ℝ` is `ℤ ⊆ ℝ`. -/
theorem map_range_H1Int :
    (H1Int (N := N)).range.map (H1Equiv (N := N) ℝ).toAddMonoidHom
      = AddSubgroup.zmultiples (1 : ℝ) := by
  ext t
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff,
    zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨H1Equiv ℤ x, (H1Equiv_H1Int x).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨H1Int ((H1Equiv ℤ).symm k), ⟨_, rfl⟩, ?_⟩
    show H1Equiv ℝ (H1Int _) = _
    rw [H1Equiv_H1Int, LinearEquiv.apply_symm_apply]

/-- **`J(C_N) ≅ ℝ/ℤ`** (Mathlib's `AddCircle 1`). -/
noncomputable def JEquiv : J (N := N) ≃+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.congr _ _ (H1Equiv (N := N) ℝ).toAddEquiv map_range_H1Int

/-- `JEquiv` reads off the total holonomy of a cochain, modulo `ℤ`. -/
theorem JEquiv_mk (ψ : Fin N → ℝ) :
    JEquiv (QuotientAddGroup.mk (Submodule.Quotient.mk ψ : H1 (N := N) ℝ) : J (N := N))
      = ((∑ j, ψ j : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- **`J(C_N) ≅ U(1)`**, with U(1) = ℝ/2πℤ as in Stage 3 (`U1Circle`). -/
noncomputable def JEquivU1 : J (N := N) ≃+ U1Circle :=
  JEquiv.trans (AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero
    (by positivity))

end J

/-! ## `H¹(C_N; ℝ) ≅ ℋ¹` (the harmonic projection, cards 17–18) -/

/-- **`H¹(C_N; ℝ) ≅ ℋ¹ = ker dᵀ`**, from `Ω¹ = im d ⊕ ker dᵀ` (card 18, `isCompl_range_ker`). -/
noncomputable def H1RealEquivHarmonic :
    H1 (N := N) ℝ ≃ₗ[ℝ] LinearMap.ker (incidence N ℝ)ᵀ.mulVecLin :=
  Submodule.quotientEquivOfIsCompl _ _ isCompl_range_ker

/-- The isomorphism is the harmonic (Coulomb-gauge) projection of card 18. -/
theorem H1RealEquivHarmonic_mk (ψ : Fin N → ℝ) :
    (H1RealEquivHarmonic (Submodule.Quotient.mk ψ : H1 (N := N) ℝ) : Fin N → ℝ)
      = harmonicProj ψ := by
  obtain ⟨φ, hφ⟩ := sub_harmonicProj_exact ψ
  have hq : (Submodule.Quotient.mk ψ : H1 (N := N) ℝ) = Submodule.Quotient.mk (harmonicProj ψ) := by
    rw [Submodule.Quotient.eq]
    exact ⟨φ, by rw [Matrix.mulVecLin_apply, hφ]⟩
  rw [hq]
  exact congrArg Subtype.val (Submodule.quotientEquivOfIsCompl_apply_mk_right
    (p := LinearMap.range (dLin (N := N) ℝ)) (q := LinearMap.ker (incidence N ℝ)ᵀ.mulVecLin)
    isCompl_range_ker ⟨harmonicProj ψ, harmonicProj_harmonic ψ⟩)

end SRFormal.U1
