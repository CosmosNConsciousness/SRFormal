/-
Copyright (c) 2026. All rights reserved.

# P2 Cor "Causal time is the valuation": the exact order of each increment (Stage 17, card 132)

P2 Cor cor:valuation: "By Theorem pass-filtration the increment contributed by the n-th pass has
ϰ-adic order at least n, so the pass index is a lower bound for the filtration degree. The order
equals n exactly when the ϰⁿ-coefficient of O_n − O_{n−1}, which is built from ℓ₂ alone, is
non-zero, and exceeds n otherwise."

`HasOrder x m` : x ∈ F^m and x ∉ F^{m+1} (ϰ-adic order exactly m).
`hasOrder_iff` : for x ∈ F^m, order exactly m ⇔ the ϰ^m-coefficient is non-zero.
`order_eq_iff_ell2` : the (n+1)-th increment of the chain for δ = ℓ₂ + E (E of order ≥ 2) has
  order exactly n+1 iff the ϰ^{n+1}-coefficient of the ℓ₂-only increment is non-zero.
`order_gt_iff_ell2` : otherwise its order exceeds n+1.
-/
import SRFormal.HPL.Ell2

namespace SRFormal

variable {R : Type*} [CommRing R]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}

/-- `x` has ϰ-adic order exactly `m`: `x ∈ F^m` and `x ∉ F^{m+1}`. -/
def HasOrder (x : ℕ → V) (m : ℕ) : Prop := x ∈ Fil R V m ∧ x ∉ Fil R V (m + 1)

/-- For `x ∈ F^m`, the order is exactly `m` iff the `ϰ^m`-coefficient is non-zero. -/
theorem hasOrder_iff {x : ℕ → V} {m : ℕ} (hx : x ∈ Fil R V m) :
    HasOrder (R := R) x m ↔ x m ≠ 0 := by
  constructor
  · rintro ⟨_, h⟩ h0
    apply h
    rw [mem_Fil]
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact (mem_Fil.mp hx) k hk
    · exact h0
  · intro h
    exact ⟨hx, fun h' => h ((mem_Fil.mp h') m (Nat.lt_succ_self m))⟩

namespace PassChain

variable (S : SDR dA dB) (hK : RaisesBy S.K 0)
variable {B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)} {E : (ℕ → V) → (ℕ → V)}
variable (hB : BilinRaises B) (hE : Raises2 (R := R) E) (a : ℕ → W)
include hK hB hE

/-- The `ϰ^{n+1}`-coefficients of the full increment and of the ℓ₂-only increment agree. -/
theorem increment_coeff_ell2 (n : ℕ) :
    (O S (fun x => B x x + E x) a (n + 1) - O S (fun x => B x x + E x) a n) (n + 1) =
      (O S (fun x => B x x) a (n + 1) - O S (fun x => B x x) a n) (n + 1) := by
  have h := (mem_Fil.mp (ell2_alone S hK hB hE a n)) (n + 1) (by omega)
  exact sub_eq_zero.mp (by simpa only [Pi.sub_apply] using h)

/-- **P2 Cor "Causal time is the valuation"**: the order of the `(n+1)`-th increment is exactly
`n+1` iff the `ϰ^{n+1}`-coefficient of the ℓ₂-only increment is non-zero. -/
theorem order_eq_iff_ell2 (n : ℕ) :
    HasOrder (R := R) (O S (fun x => B x x + E x) a (n + 1) - O S (fun x => B x x + E x) a n) (n + 1) ↔
      (O S (fun x => B x x) a (n + 1) - O S (fun x => B x x) a n) (n + 1) ≠ 0 := by
  rw [hasOrder_iff (increment (S := S) (δ := fun x => B x x + E x) a hK (raises1_bilin_add hB hE) n),
    increment_coeff_ell2 S hK hB hE a n]

/-- … and otherwise it exceeds `n+1`: the increment lies in `F^{n+2}`. -/
theorem order_gt_iff_ell2 (n : ℕ) :
    O S (fun x => B x x + E x) a (n + 1) - O S (fun x => B x x + E x) a n ∈ Fil R V (n + 2) ↔
      (O S (fun x => B x x) a (n + 1) - O S (fun x => B x x) a n) (n + 1) = 0 := by
  have hin := increment (S := S) (δ := fun x => B x x + E x) a hK (raises1_bilin_add hB hE) n
  constructor
  · intro h
    rw [← increment_coeff_ell2 S hK hB hE a n]
    exact (mem_Fil.mp h) (n + 1) (by omega)
  · intro h
    rw [mem_Fil]
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact (mem_Fil.mp hin) k hk
    · rw [increment_coeff_ell2 S hK hB hE a n]; exact h

end PassChain

end SRFormal
