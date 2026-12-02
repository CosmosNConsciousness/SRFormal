/-
# The perturbation with brackets of every arity (P2 Thm "The n-th pass contributes at filtration
degree n", with `δ(x) = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x)`)

P2 defines, in the proof of Thm pass-filtration,
`δ(x) := Σ_{k≥2} (κ^{k−1}/k!) ℓ_k(x, …, x)` on `A^κ = A ⊗ k[[κ]]`, for multilinear brackets `ℓ_k`.
Cards 47 and 48 proved the theorem for any `δ` satisfying two estimates, with the `k ≥ 3` part left
abstract. Here that part is constructed from a family of multilinear maps of every arity, and the
estimates are proved, so the theorem holds for P2's `δ` itself.

On sequences `x : ℕ → V` (the `κ`-adic module, `x_m` the `κ^m`-coefficient), the term
`κ^{k−1} ℓ_k(x, …, x)` has `κ^m`-coefficient `Σ_{t₁+…+t_k = m−(k−1)} ℓ_k(x_{t₁}, …, x_{t_k})`.
It vanishes unless `k ≤ m + 1`, so every coefficient of `δ(x)` is a finite sum.

* `higherPart ℓ c`: `Σ_{k≥3} c_k κ^{k−1} ℓ_k(x, …, x)`, for `ℓ k : MultilinearMap` and weights `c`.
* `higherPart_raises2`: it satisfies card 48's estimates (`Raises2`).
* `deltaAll`: `c₂ κ ℓ₂(x, x) + higherPart ℓ c x`, P2's `δ` (with `c_k = 1/k!`, `deltaFact`).
* **`pass_increment_all_orders`**: `O_{n+1} − O_n ∈ F^{n+1}` for this `δ`.
* **`ell2_alone_all_orders`**: its `κ^{n+1}`-coefficient is that of the chain for `c₂ κ ℓ₂` alone.
-/
import SRFormal.HPL.Ell2

namespace SRFormal

open LinearMap

variable {R : Type*} [CommRing R]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The `κ^m`-coefficient of `κ^{k−1} ℓ_k(x, …, x)` (zero unless `k − 1 ≤ m`). -/
def kappaPow (k : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (x : ℕ → V) (m : ℕ) : V :=
  if k - 1 ≤ m then
    ∑ t ∈ Finset.Nat.antidiagonalTuple k (m - (k - 1)), f (fun j => x (t j))
  else 0

/-- **The arity-≥ 3 part** `Σ_{k≥3} c_k κ^{k−1} ℓ_k(x, …, x)`: only `k ≤ m + 1` contribute to the
`κ^m`-coefficient. -/
def higherPart (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (c : ℕ → R)
    (x : ℕ → V) : ℕ → V :=
  fun m => ∑ k ∈ Finset.Icc 3 (m + 1), c k • kappaPow k (ℓ k) x m

theorem le_of_mem_antidiagonalTuple {k n : ℕ} {t : Fin k → ℕ}
    (ht : t ∈ Finset.Nat.antidiagonalTuple k n) (j : Fin k) : t j ≤ n := by
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [← ht]
  exact Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- If `x` and `y` agree below `M`, the coefficients of `κ^{k−1} ℓ_k(x, …)` and `κ^{k−1} ℓ_k(y, …)`
agree below `M + k − 1`. -/
theorem kappaPow_congr (k : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (x y : ℕ → V)
    (M m : ℕ) (hxy : ∀ i < M, x i = y i) (hm : m < M + (k - 1)) :
    kappaPow k f x m = kappaPow k f y m := by
  unfold kappaPow
  split_ifs with h
  · refine Finset.sum_congr rfl fun t ht => ?_
    congr 1
    funext j
    exact hxy _ (lt_of_le_of_lt (le_of_mem_antidiagonalTuple ht j) (by omega))
  · rfl

/-- **The arity-≥ 3 part satisfies card 48's estimates**: `E x ∈ F²` and
`x − y ∈ F^m → E x − E y ∈ F^{m+2}`. -/
theorem higherPart_raises2 (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (c : ℕ → R) :
    Raises2 (R := R) (higherPart ℓ c) where
  into x m hm := by
    simp only [higherPart]
    exact Finset.sum_eq_zero fun k hk => by
      simp only [Finset.mem_Icc] at hk; omega
  lip m x y h := by
    rw [sub_mem_Fil_iff]
    intro m' hm'
    simp only [higherPart]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [kappaPow_congr k (ℓ k) x y m m' (fun i hi => (sub_mem_Fil_iff.mp h) i hi) (by omega)]

/-- **P2's perturbation with weights `c`**: `δ(x) = c₂ κ ℓ₂(x, x) + Σ_{k≥3} c_k κ^{k−1} ℓ_k(x, …, x)`. -/
def deltaAll (ℓ₂ : V →ₗ[R] V →ₗ[R] V) (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V)
    (c : ℕ → R) (x : ℕ → V) : ℕ → V :=
  (c 2 • cauchyKappa ℓ₂) x x + higherPart ℓ c x

theorem bilinRaises_smul {B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)} (hB : BilinRaises B) (r : R) :
    BilinRaises (r • B) := fun a b x y hx hy => by
  simpa using Submodule.smul_mem _ r (hB a b x y hx hy)

theorem deltaAll_raises1 (ℓ₂ : V →ₗ[R] V →ₗ[R] V)
    (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) (c : ℕ → R) :
    Raises1 (R := R) (deltaAll ℓ₂ ℓ c) :=
  raises1_bilin_add (bilinRaises_smul (cauchyKappa_raises ℓ₂) _) (higherPart_raises2 ℓ c)

/-- P2's weights `c_k = 1/k!`, over a `ℚ`-algebra. -/
def factWeights (R : Type*) [CommRing R] [Algebra ℚ R] : ℕ → R :=
  fun k => algebraMap ℚ R (1 / (Nat.factorial k : ℚ))

/-- **P2's `δ(x) = Σ_{k≥2} (κ^{k−1}/k!) ℓ_k(x, …, x)`**. -/
def deltaFact [Algebra ℚ R] (ℓ₂ : V →ₗ[R] V →ₗ[R] V)
    (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V) : (ℕ → V) → (ℕ → V) :=
  deltaAll ℓ₂ ℓ (factWeights R)

namespace PassChain

variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}
variable (S : SDR dA dB) (hK : RaisesBy S.K 0) (a : ℕ → W)
variable (ℓ₂ : V →ₗ[R] V →ₗ[R] V) (ℓ : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k => V) V)
  (c : ℕ → R)
include hK

/-- **P2 Thm pass-filtration, eq. (pass-increment), for brackets of every arity:**
`O_{n+1} − O_n ∈ F^{n+1}`. -/
theorem pass_increment_all_orders (n : ℕ) :
    O S (deltaAll ℓ₂ ℓ c) a (n + 1) - O S (deltaAll ℓ₂ ℓ c) a n ∈ Fil R V (n + 1) :=
  increment a hK (deltaAll_raises1 ℓ₂ ℓ c) n

/-- **P2 Thm pass-filtration, second sentence, for brackets of every arity:** the
`κ^{n+1}`-coefficient of the increment is that of the chain for `c₂ κ ℓ₂` alone. -/
theorem ell2_alone_all_orders (n : ℕ) :
    (O S (deltaAll ℓ₂ ℓ c) a (n + 1) - O S (deltaAll ℓ₂ ℓ c) a n) -
      (O S (fun x => (c 2 • cauchyKappa ℓ₂) x x) a (n + 1) -
        O S (fun x => (c 2 • cauchyKappa ℓ₂) x x) a n) ∈ Fil R V (n + 2) :=
  ell2_alone S hK (bilinRaises_smul (cauchyKappa_raises ℓ₂) _) (higherPart_raises2 ℓ c) a n

/-- The same at P2's weights `1/k!`. -/
theorem pass_increment_fact [Algebra ℚ R] (n : ℕ) :
    O S (deltaFact ℓ₂ ℓ) a (n + 1) - O S (deltaFact ℓ₂ ℓ) a n ∈ Fil R V (n + 1) :=
  pass_increment_all_orders S hK a ℓ₂ ℓ _ n

end PassChain

end SRFormal
