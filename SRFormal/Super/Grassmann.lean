/-
Stage 21, M1 (card 137): the Grassmann algebra of the odd coordinates.

`ExteriorAlgebra R M` with its ℤ/2-grading `evenOdd`. Proved here: even elements are central, odd
elements anticommute, and the contraction `d⌋` (Mathlib's `contractLeft` at `Q = 0`) shifts parity and
satisfies the odd Leibniz rule `d⌋(x y) = (d⌋x) y + (−1)^{|x|} x (d⌋y)` on homogeneous `x`.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

namespace SRFormal.Super

open CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The parity pieces of the exterior algebra. -/
abbrev par (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (i : ZMod 2) :
    Submodule R (ExteriorAlgebra R M) :=
  evenOdd (0 : QuadraticForm R M) i

theorem ι_mem_par_one (m : M) : ExteriorAlgebra.ι R m ∈ par R M 1 :=
  ι_mem_evenOdd_one _ m

theorem algebraMap_mem_par_zero (r : R) : algebraMap R (ExteriorAlgebra R M) r ∈ par R M 0 :=
  SetLike.algebraMap_mem_graded _ r

theorem mul_mem_par {i j : ZMod 2} {x y : ExteriorAlgebra R M} (hx : x ∈ par R M i)
    (hy : y ∈ par R M j) : x * y ∈ par R M (i + j) :=
  SetLike.mul_mem_graded hx hy

theorem ι_anticomm (v w : M) :
    ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w = -(ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R v) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)

/-- a vector commutes past an even element -/
theorem ι_mul_even (v : M) {x : ExteriorAlgebra R M} (hx : x ∈ par R M 0) :
    ExteriorAlgebra.ι R v * x = x * ExteriorAlgebra.ι R v := by
  induction x, hx using even_induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add x y _ _ ihx ihy => rw [mul_add, add_mul, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    show ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x) =
      ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x * ExteriorAlgebra.ι R v
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (ExteriorAlgebra.ι R m₁), ι_anticomm v m₁,
      neg_mul, mul_assoc, ← mul_assoc _ (ExteriorAlgebra.ι R m₂), ι_anticomm v m₂, neg_mul,
      mul_assoc, ih]
    simp only [mul_neg, neg_neg, mul_assoc]

/-- a vector anticommutes past an odd element -/
theorem ι_mul_odd (v : M) {x : ExteriorAlgebra R M} (hx : x ∈ par R M 1) :
    ExteriorAlgebra.ι R v * x = -(x * ExteriorAlgebra.ι R v) := by
  induction x, hx using odd_induction with
  | ι w => exact ι_anticomm v w
  | add x y _ _ ihx ihy => rw [mul_add, add_mul, ihx, ihy, neg_add]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    show ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x) =
      -(ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x * ExteriorAlgebra.ι R v)
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (ExteriorAlgebra.ι R m₁), ι_anticomm v m₁,
      neg_mul, mul_assoc, ← mul_assoc _ (ExteriorAlgebra.ι R m₂), ι_anticomm v m₂, neg_mul,
      mul_assoc, ih]
    simp only [mul_neg, neg_neg, mul_assoc]

/-- even elements are central -/
theorem even_comm {x : ExteriorAlgebra R M} (hx : x ∈ par R M 0) (y : ExteriorAlgebra R M) :
    x * y = y * x := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r x |>.symm
  | ι v => exact (ι_mul_even v hx).symm
  | mul a b iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, mul_assoc]
  | add a b iha ihb => rw [mul_add, add_mul, iha, ihb]

/-- odd elements anticommute -/
theorem odd_anticomm {x y : ExteriorAlgebra R M} (hx : x ∈ par R M 1) (hy : y ∈ par R M 1) :
    x * y = -(y * x) := by
  induction x, hx using odd_induction with
  | ι v => exact ι_mul_odd v hy
  | add a b _ _ iha ihb => rw [add_mul, mul_add, iha, ihb, neg_add]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have he := ι_mul_ι_mem_evenOdd_zero (0 : QuadraticForm R M) m₁ m₂
    rw [mul_assoc, ih, mul_neg, ← mul_assoc, even_comm he y, mul_assoc]

/-! ### Contraction -/

variable (d : Module.Dual R M)

local notation:70 d "⌋" x => contractLeft (Q := (0 : QuadraticForm R M)) d x

theorem contract_ι (v : M) : (d⌋ExteriorAlgebra.ι R v) = algebraMap R _ (d v) :=
  contractLeft_ι (Q := (0 : QuadraticForm R M)) d v

theorem contract_algebraMap (r : R) : (d⌋algebraMap R (ExteriorAlgebra R M) r) = 0 :=
  contractLeft_algebraMap (Q := (0 : QuadraticForm R M)) d r

theorem contract_ι_mul (v : M) (x : ExteriorAlgebra R M) :
    (d⌋(ExteriorAlgebra.ι R v * x)) = d v • x - ExteriorAlgebra.ι R v * (d⌋x) :=
  contractLeft_ι_mul (Q := (0 : QuadraticForm R M)) d v x

/-- the contraction shifts parity -/
theorem contract_mem_par_zero {x : ExteriorAlgebra R M} (hx : x ∈ par R M 0) :
    (d⌋x) ∈ par R M 1 := by
  induction x, hx using even_induction with
  | algebraMap r => rw [contract_algebraMap]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    rw [mul_assoc, contract_ι_mul, contract_ι_mul, mul_sub, mul_smul_comm]
    have h1 : ExteriorAlgebra.ι R m₂ * x ∈ par R M (1 + 0) := mul_mem_par (ι_mem_par_one m₂) hx
    have h2 : ExteriorAlgebra.ι R m₁ * x ∈ par R M (1 + 0) := mul_mem_par (ι_mem_par_one m₁) hx
    have h3 : ExteriorAlgebra.ι R m₁ * (ExteriorAlgebra.ι R m₂ * (d⌋x)) ∈ par R M (1 + (1 + 1)) :=
      mul_mem_par (ι_mem_par_one m₁) (mul_mem_par (ι_mem_par_one m₂) ih)
    simp only [add_zero] at h1 h2
    rw [show (1 + (1 + 1) : ZMod 2) = 1 from rfl] at h3
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ h2) h3)

theorem contract_mem_par_one {x : ExteriorAlgebra R M} (hx : x ∈ par R M 1) :
    (d⌋x) ∈ par R M 0 := by
  induction x, hx using odd_induction with
  | ι v => rw [contract_ι]; exact algebraMap_mem_par_zero _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    rw [mul_assoc, contract_ι_mul, contract_ι_mul, mul_sub, mul_smul_comm]
    have h1 : ExteriorAlgebra.ι R m₂ * x ∈ par R M (1 + 1) := mul_mem_par (ι_mem_par_one m₂) hx
    have h2 : ExteriorAlgebra.ι R m₁ * x ∈ par R M (1 + 1) := mul_mem_par (ι_mem_par_one m₁) hx
    have h3 : ExteriorAlgebra.ι R m₁ * (ExteriorAlgebra.ι R m₂ * (d⌋x)) ∈ par R M (1 + (1 + 0)) :=
      mul_mem_par (ι_mem_par_one m₁) (mul_mem_par (ι_mem_par_one m₂) ih)
    rw [show (1 + 1 : ZMod 2) = 0 from rfl] at h1 h2
    rw [show (1 + (1 + 0) : ZMod 2) = 0 from rfl] at h3
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ h2) h3)

/-- the odd Leibniz rule, even left factor -/
theorem contract_mul_even {x : ExteriorAlgebra R M} (hx : x ∈ par R M 0) (y : ExteriorAlgebra R M) :
    (d⌋(x * y)) = (d⌋x) * y + x * (d⌋y) := by
  induction x, hx using even_induction with
  | algebraMap r =>
    rw [contract_algebraMap, zero_mul, zero_add, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul]
  | add a b _ _ iha ihb => rw [add_mul, map_add, iha, ihb, map_add, add_mul, add_mul]; abel
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [mul_assoc, mul_assoc, contract_ι_mul, contract_ι_mul, ih, mul_assoc,
      contract_ι_mul, contract_ι_mul]
    simp only [mul_sub, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel

/-- the odd Leibniz rule, odd left factor -/
theorem contract_mul_odd {x : ExteriorAlgebra R M} (hx : x ∈ par R M 1) (y : ExteriorAlgebra R M) :
    (d⌋(x * y)) = (d⌋x) * y - x * (d⌋y) := by
  induction x, hx using odd_induction with
  | ι v =>
    rw [contract_ι_mul, contract_ι, ← Algebra.smul_def]
  | add a b _ _ iha ihb => rw [add_mul, map_add, iha, ihb, map_add, add_mul, add_mul]; abel
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [mul_assoc, mul_assoc, contract_ι_mul, contract_ι_mul, ih, mul_assoc,
      contract_ι_mul, contract_ι_mul]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel

theorem contract_contract_comm (d d' : Module.Dual R M) (x : ExteriorAlgebra R M) :
    (d⌋(d'⌋x)) = -(d'⌋(d⌋x)) :=
  contractLeft_comm (Q := (0 : QuadraticForm R M)) d d' x

theorem par_decomp (x : ExteriorAlgebra R M) :
    ∃ x₀ ∈ par R M 0, ∃ x₁ ∈ par R M 1, x = x₀ + x₁ := by
  have h := (evenOdd_isCompl (0 : QuadraticForm R M)).sup_eq_top
  have hx : x ∈ par R M 0 ⊔ par R M 1 := h ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨a, ha, b, hb, rfl⟩

end SRFormal.Super
