/-
# The pass graph C_N (P1 §4.3, P2 §6.2)

The directed cycle graph `C_N` has vertices and edges `Fin N` (with `0 < N`, as `[NeZero N]`).
Edge `j` runs from vertex `j` to vertex `j + 1` (indices mod `N`).

* `incidence N R` is the signed incidence matrix `d` of P1 eq. (incidence-CN):
  `d_{j,k} = [k = j+1] − [k = j]`, so that `(dφ)_j = φ_{j+1} − φ_j`.
* `lap0 = dᵀ d` is the graph Laplacian `Δ₀` (P1 eq. LCN) with
  `(Δ₀ φ)_j = 2φ_j − φ_{j−1} − φ_{j+1}` (P1 eq. LCN-explicit), and `Δ₀ = 2I − Adj`.
* `lap1 = d dᵀ` is `Δ₁` (P2 §6.2). On `C_N` it has the same matrix as `Δ₀`.

Everything here is over an arbitrary commutative ring `R`.
-/
import Mathlib

namespace SRFormal.U1

open Matrix

variable (N : ℕ) [NeZero N] (R : Type*) [CommRing R]

/-- The signed incidence matrix `d` of `C_N`: rows are edges, columns are vertices, and
`d_{j,k} = [k = j+1] − [k = j]` (P1 eq. incidence-CN). -/
def incidence : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k => (if k = j + 1 then 1 else 0) - (if k = j then 1 else 0)

/-- The adjacency matrix of `C_N`: `Adj_{j,k} = [k = j+1] + [k = j−1]`. -/
def adjacency : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun j k => (if k = j + 1 then 1 else 0) + (if k = j - 1 then 1 else 0)

/-- The graph Laplacian `Δ₀ = dᵀ d` on vertices (P1 eq. LCN). -/
def lap0 : Matrix (Fin N) (Fin N) R := (incidence N R)ᵀ * incidence N R

/-- The Laplacian `Δ₁ = d dᵀ` on edges (P2 §6.2). -/
def lap1 : Matrix (Fin N) (Fin N) R := incidence N R * (incidence N R)ᵀ

variable {N R}

/-- For `N ≥ 2` the incidence matrix has the case form of P1 eq. (incidence-CN):
`+1` if `k = j+1`, `−1` if `k = j`, and `0` otherwise. (For `N = 1` the two cases overlap and
the entry is `0`.) -/
theorem incidence_apply_of_two_le (hN : 2 ≤ N) (j k : Fin N) :
    incidence N R j k = if k = j + 1 then 1 else if k = j then -1 else 0 := by
  have hN' : N ≠ 1 := by omega
  simp only [incidence, Matrix.of_apply]
  by_cases h1 : k = j + 1
  · subst h1; simp [hN']
  · by_cases h2 : k = j
    · subst h2; simp [hN']
    · simp [h1, h2]

/-- `(dφ)_j = φ_{j+1} − φ_j`. -/
theorem incidence_mulVec (φ : Fin N → R) :
    incidence N R *ᵥ φ = fun j => φ (j + 1) - φ j := by
  ext j
  simp [incidence, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- `(dᵀψ)_k = ψ_{k−1} − ψ_k`. -/
theorem incidence_transpose_mulVec (ψ : Fin N → R) :
    (incidence N R)ᵀ *ᵥ ψ = fun k => ψ (k - 1) - ψ k := by
  ext k
  have h : ∀ j : Fin N, (k = j + 1) ↔ (j = k - 1) := fun j => by
    constructor <;> intro h <;> subst h <;> simp
  simp [incidence, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, h, eq_comm]

/-- P1 eq. (LCN-explicit): `(Δ₀φ)_j = 2φ_j − φ_{j−1} − φ_{j+1}`. -/
theorem lap0_mulVec (φ : Fin N → R) :
    lap0 N R *ᵥ φ = fun j => 2 * φ j - φ (j - 1) - φ (j + 1) := by
  ext j
  rw [lap0, ← Matrix.mulVec_mulVec, incidence_mulVec, incidence_transpose_mulVec]
  simp only [sub_add_cancel]
  ring

/-- `(Δ₁ψ)_j = 2ψ_j − ψ_{j−1} − ψ_{j+1}`. -/
theorem lap1_mulVec (ψ : Fin N → R) :
    lap1 N R *ᵥ ψ = fun j => 2 * ψ j - ψ (j - 1) - ψ (j + 1) := by
  ext j
  rw [lap1, ← Matrix.mulVec_mulVec, incidence_transpose_mulVec, incidence_mulVec]
  simp only [add_sub_cancel_right]
  ring

/-- On `C_N`, `Δ₁` and `Δ₀` have the same matrix. -/
theorem lap1_eq_lap0 : lap1 N R = lap0 N R := by
  ext i j
  have h := congrFun (lap1_mulVec (R := R) (Pi.single j 1)) i
  have h' := congrFun (lap0_mulVec (R := R) (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at h h'
  simp only [Matrix.col_apply] at h h'
  rw [h, h']

/-- The adjacency matrix acts by `(Adj φ)_j = φ_{j+1} + φ_{j−1}`. -/
theorem adjacency_mulVec (φ : Fin N → R) :
    adjacency N R *ᵥ φ = fun j => φ (j + 1) + φ (j - 1) := by
  ext j
  simp [adjacency, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- P1 eq. (LCN): `Δ₀ = 2I − Adj`. -/
theorem lap0_eq_two_sub_adjacency : lap0 N R = 2 • (1 : Matrix (Fin N) (Fin N) R) - adjacency N R := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  ext i
  rw [lap0_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, adjacency_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply]
  ring

end SRFormal.U1
