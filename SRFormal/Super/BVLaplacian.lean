/-
# The BV Laplacian and Berezin integration on the odd model (P2 §sec:synthesis-HPL, the quantum
perturbation `δ + ħΔ_BV`)

P2: "The quantum perturbation adds the BV Laplacian, `δ + ħΔ_BV`, and the homological perturbation
it produces is the quantum BV pushforward of [Cattaneo2026]."

On card 137's super functions `𝒪 = Λ(θ) ⊗ P` with the pairs `(x_k, θ_k)` and weights `ε_k` of
card 138's antibracket:

* `bvΔ`: `Δ = Σ_k ε_k ∂_{x_k} ∂_{θ_k}`.
* **`bvΔ_sq`**: `Δ² = 0`.
* **`bvΔ_mul_even`, `bvΔ_mul_odd`**: `Δ(FG) = ΔF·G ± F·ΔG ± (F, G)`: the antibracket is the failure
  of `Δ` to be a derivation (the BV relation).
* `berezin l`: the Berezin integral `∫ dθ_{l₁} ⋯ dθ_{l_n}` along a list of odd directions.
* **`berezin_dθ`**: `∫ ∂_{θ_j} F = 0` when `j` is integrated (odd Stokes).
* **`berezin_bvΔ`**: integrating over every odd direction kills `Δ`-exact functions, `∫ ΔF = 0`.

Not formalized: the pushforward along a Lagrangian splitting with a gauge-fixing fermion, and the
homological perturbation for `δ + ħΔ` (cited, Cattaneo 2026).
-/
import SRFormal.Super.Antibracket

namespace SRFormal.Super

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Type*} [CommRing P] [Algebra ℚ P]
variable (C : EvenCoords κ P) (ε : κ → ℚ)

/-- **The BV Laplacian** `Δ = Σ_k ε_k ∂_{x_k} ∂_{θ_k}`. -/
noncomputable def bvΔ : 𝒪 κ P →ₗ[ℚ] 𝒪 κ P := ∑ k, ε k • (Dx C k ∘ₗ dθ P k)

theorem bvΔ_apply (x : 𝒪 κ P) : bvΔ C ε x = ∑ k, ε k • Dx C k (dθ P k x) := by
  simp [bvΔ, LinearMap.sum_apply]

omit [Fintype κ] in
theorem Dx_comm (k l : κ) (x : 𝒪 κ P) : Dx C k (Dx C l x) = Dx C l (Dx C k x) :=
  dx_dx (fun p => C.comm k l p) x

/-- **`Δ² = 0`.** -/
theorem bvΔ_sq (x : 𝒪 κ P) : bvΔ C ε (bvΔ C ε x) = 0 := by
  set f : κ → κ → 𝒪 κ P := fun k l => (ε k * ε l) • Dx C k (Dx C l (dθ P k (dθ P l x))) with hf
  have expand : bvΔ C ε (bvΔ C ε x) = ∑ k, ∑ l, f k l := by
    rw [bvΔ_apply C ε x, bvΔ_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_smul, dθ_dx]
  have anti : ∀ k l, f l k = -f k l := fun k l => by
    show (ε l * ε k) • Dx C l (Dx C k (dθ P l (dθ P k x))) =
      -((ε k * ε l) • Dx C k (Dx C l (dθ P k (dθ P l x))))
    rw [mul_comm (ε l) (ε k), Dx_comm C l k, dθ_comm (P := P) l k, map_neg, map_neg, smul_neg]
  have h : ∑ k, ∑ l, f k l = -∑ k, ∑ l, f k l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => anti a b
  rw [expand]
  have h2 : (2 : ℚ) • ∑ k, ∑ l, f k l = 0 := by rw [two_smul]; nth_rw 1 [h]; abel
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The BV relation, even `F`**: `Δ(FG) = ΔF·G + F·ΔG + (F, G)`. -/
theorem bvΔ_mul_even {F : 𝒪 κ P} (hF : F ∈ Opar 0) (G : 𝒪 κ P) :
    bvΔ C ε (F * G) = bvΔ C ε F * G + F * bvΔ C ε G + br C ε 1 F G := by
  rw [bvΔ_apply, bvΔ_apply, bvΔ_apply, br, ham_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dθ_mul_even k hF, map_add, dx_mul (C.der k), dx_mul (C.der k)]
  simp only [one_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- **The BV relation, odd `F`**: `Δ(FG) = ΔF·G − F·ΔG − (F, G)`. -/
theorem bvΔ_mul_odd {F : 𝒪 κ P} (hF : F ∈ Opar 1) (G : 𝒪 κ P) :
    bvΔ C ε (F * G) = bvΔ C ε F * G - F * bvΔ C ε G - br C ε (-1) F G := by
  rw [bvΔ_apply, bvΔ_apply, bvΔ_apply, br, ham_apply]
  rw [show (∑ k, ε k • Dx C k (dθ P k (F * G))) = ∑ k, ((ε k • Dx C k (dθ P k F)) * G -
      F * (ε k • Dx C k (dθ P k G)) - (((-1) * ε k) • dθ P k F * Dx C k G +
        (ε k • Dx C k F) * dθ P k G)) from Finset.sum_congr rfl fun k _ => by
    rw [dθ_mul_odd k hF, map_sub, dx_mul (C.der k), dx_mul (C.der k)]
    simp only [neg_mul, one_mul, neg_smul, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm]
    abel]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

/-! ### Berezin integration -/

variable (P) in
/-- **The Berezin integral** `∫ dθ_{l₁} ⋯ dθ_{l_n} F = ∂_{θ_{l₁}} ⋯ ∂_{θ_{l_n}} F`. -/
noncomputable def berezin : List κ → 𝒪 κ P →ₗ[ℚ] 𝒪 κ P
  | [] => LinearMap.id
  | k :: l => dθ P k ∘ₗ berezin l

omit [Fintype κ] [DecidableEq κ] in
theorem berezin_cons (k : κ) (l : List κ) (x : 𝒪 κ P) :
    berezin P (k :: l) x = dθ P k (berezin P l x) := rfl

omit [Fintype κ] [DecidableEq κ] in
/-- `∂_{θ_j}` passes through the integral with the sign `(−1)^{|l|}`. -/
theorem berezin_dθ_comm (j : κ) (l : List κ) (x : 𝒪 κ P) :
    berezin P l (dθ P j x) = (-1 : ℚ) ^ l.length • dθ P j (berezin P l x) := by
  induction l with
  | nil => simp [berezin]
  | cons k l ih =>
    rw [berezin_cons, ih, map_smul, dθ_comm (P := P) k j, berezin_cons, List.length_cons,
      pow_succ, mul_comm, ← smul_smul, neg_one_smul, smul_neg]

omit [Fintype κ] in
/-- **Odd Stokes**: `∫ ∂_{θ_j} F = 0` when `j` is integrated. -/
theorem berezin_dθ (j : κ) (l : List κ) (hj : j ∈ l) (x : 𝒪 κ P) :
    berezin P l (dθ P j x) = 0 := by
  induction l with
  | nil => simp at hj
  | cons k l ih =>
    rw [berezin_cons]
    by_cases hk : k = j
    · subst hk
      rw [berezin_dθ_comm, map_smul, dθ_dθ_self, smul_zero]
    · have : j ∈ l := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm hk
        · exact h
      rw [ih this, map_zero]

omit [Fintype κ] in
/-- The integral commutes with the even derivatives. -/
theorem berezin_Dx (k : κ) (l : List κ) (x : 𝒪 κ P) :
    berezin P l (Dx C k x) = Dx C k (berezin P l x) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [berezin_cons, berezin_cons, ih, dθ_dx]

/-- **Integrating over every odd direction kills `Δ`-exact functions**: `∫ ΔF = 0`. -/
theorem berezin_bvΔ (l : List κ) (hl : ∀ k, k ∈ l) (x : 𝒪 κ P) :
    berezin P l (bvΔ C ε x) = 0 := by
  rw [bvΔ_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, berezin_Dx, berezin_dθ k l (hl k), map_zero, smul_zero]

end SRFormal.Super
