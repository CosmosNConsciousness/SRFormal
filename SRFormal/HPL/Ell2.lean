/-
# "The κ^{n+1}-coefficient of the increment is built from ℓ₂ alone"
(P2 Thm "The n-th pass contributes at filtration degree n", second sentence)

Abstract form. Split the perturbation as `δ(x) = B(x, x) + E(x)` where

* `B` is bilinear and raises degree by one: `B(F^a, F^b) ⊆ F^{a+b+1}` (the `κ ℓ₂` part), and
* `E` satisfies the stronger estimates `E x ∈ F²`, `x − y ∈ F^m → Ex − Ey ∈ F^{m+2}` (the part
  `Σ_{k≥3} κ^{k−1} ℓ_k/k!`).

Then the increments of the chains for `δ` and for `δ₂(x) = B(x, x)` agree modulo `F^{n+2}`:
their `κ^{n+1}`-coefficients coincide, so that coefficient depends on `B` alone (`ell2_alone`).

Concretely, `cauchyKappa ℓ` is the bilinear map `(x, y) ↦ κ · (x ⋆ y)` given by a bilinear
`ℓ : V → V → V` and the Cauchy product; it raises degree by one (`cauchyKappa_raises`).
The construction of the `k ≥ 3` terms `κ^{k−1} ℓ_k(x, …, x)/k!` from multilinear `ℓ_k` is not
formalized; any `E` with the estimates above may be used.
-/
import SRFormal.HPL.PassChain

namespace SRFormal

open LinearMap

variable {R : Type*} [CommRing R]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}

/-- A bilinear map raising filtration degree by one. -/
def BilinRaises (B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)) : Prop :=
  ∀ a b x y, x ∈ Fil R V a → y ∈ Fil R V b → B x y ∈ Fil R V (a + b + 1)

/-- The estimates (by two) on the higher-arity part. -/
structure Raises2 (E : (ℕ → V) → (ℕ → V)) : Prop where
  into : ∀ x, E x ∈ Fil R V 2
  lip : ∀ m x y, x - y ∈ Fil R V m → E x - E y ∈ Fil R V (m + 2)

theorem bilin_sub (B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)) (x y : ℕ → V) :
    B x x - B y y = B (x - y) x + B y (x - y) := by
  simp only [map_sub, LinearMap.sub_apply]; abel

theorem raises1_bilin {B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)} (hB : BilinRaises B) :
    Raises1 (R := R) (fun x => B x x) where
  into x := by simpa using hB 0 0 x x (Fil_zero x) (Fil_zero x)
  lip m x y h := by
    rw [bilin_sub]
    exact Submodule.add_mem _ (by simpa using hB m 0 _ x h (Fil_zero x))
      (by simpa [add_comm] using hB 0 m y _ (Fil_zero y) h)

theorem raises1_bilin_add {B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)} {E : (ℕ → V) → (ℕ → V)}
    (hB : BilinRaises B) (hE : Raises2 (R := R) E) : Raises1 (R := R) (fun x => B x x + E x) where
  into x := Submodule.add_mem _ ((raises1_bilin hB).into x) (Fil_mono (by omega) (hE.into x))
  lip m x y h := by
    have : B x x + E x - (B y y + E y) = (B x x - B y y) + (E x - E y) := by abel
    rw [this]
    exact Submodule.add_mem _ ((raises1_bilin hB).lip m x y h)
      (Fil_mono (by omega) (hE.lip m x y h))

namespace PassChain

variable (S : SDR dA dB) (hK : RaisesBy S.K 0)
variable {B : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V)} {E : (ℕ → V) → (ℕ → V)}
variable (hB : BilinRaises B) (hE : Raises2 (R := R) E) (a : ℕ → W)
include hK hB hE

/-- The two chains agree modulo `F¹`. -/
theorem O_sub_O₂ (n : ℕ) :
    O S (fun x => B x x + E x) a n - O S (fun x => B x x) a n ∈ Fil R V 1 := by
  cases n with
  | zero => rw [O_zero, O_zero, sub_self]; exact Submodule.zero_mem _
  | succ n =>
    rw [O_succ, O_succ]
    have : T S (fun x => B x x + E x) a (O S (fun x => B x x + E x) a n) -
        T S (fun x => B x x) a (O S (fun x => B x x) a n) =
        -S.K ((B (O S (fun x => B x x + E x) a n) (O S (fun x => B x x + E x) a n) +
          E (O S (fun x => B x x + E x) a n)) -
          B (O S (fun x => B x x) a n) (O S (fun x => B x x) a n)) := by
      simp [T, map_sub]
    rw [this]
    exact Submodule.neg_mem _ (hK 1 _ (Submodule.sub_mem _ ((raises1_bilin_add hB hE).into _)
      ((raises1_bilin hB).into _)))

/-- **The `κ^{n+1}`-coefficient of the `n`-th increment depends on `B` (the `ℓ₂` part) alone:**
the increments of the chains for `δ = B(x,x) + E(x)` and for `δ₂ = B(x,x)` agree modulo
`F^{n+2}`. -/
theorem ell2_alone (n : ℕ) :
    (O S (fun x => B x x + E x) a (n + 1) - O S (fun x => B x x + E x) a n) -
      (O S (fun x => B x x) a (n + 1) - O S (fun x => B x x) a n) ∈ Fil R V (n + 2) := by
  set δ := fun x => B x x + E x
  set δ₂ := fun x => B x x
  have hR := raises1_bilin_add hB hE
  have hR₂ := raises1_bilin hB
  induction n with
  | zero =>
    rw [O_succ, O_succ, O_zero, O_zero]
    have : T S δ a (S.i a) - S.i a - (T S δ₂ a (S.i a) - S.i a) = -S.K (E (S.i a)) := by
      simp [T, δ, δ₂, map_add]
    rw [this]
    exact Submodule.neg_mem _ (hK 2 _ (hE.into _))
  | succ n ih =>
    set On := O S δ a n
    set On1 := O S δ a (n + 1)
    set Pn := O S δ₂ a n
    set Pn1 := O S δ₂ a (n + 1)
    have hD := increment a hK hR n
    have hD₂ := increment a hK hR₂ n
    have he := O_sub_O₂ S hK hB hE a n
    have he1 := O_sub_O₂ S hK hB hE a (n + 1)
    have expand : O S δ a (n + 1 + 1) - O S δ a (n + 1) -
        (O S δ₂ a (n + 1 + 1) - O S δ₂ a (n + 1)) =
        -S.K ((B (On1 - On - (Pn1 - Pn)) On1 + B (Pn1 - Pn) (On1 - Pn1)) +
          (B (On - Pn) (On1 - On) + B Pn (On1 - On - (Pn1 - Pn))) + (E On1 - E On)) := by
      rw [O_succ, O_succ S δ a n, O_succ S δ₂ a (n + 1), O_succ S δ₂ a n]
      simp only [T, δ, δ₂, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, On, On1,
        Pn, Pn1, O_succ]
      abel
    rw [expand]
    refine Submodule.neg_mem _ (Fil_mono (by omega) (hK (n + 3) _ ?_))
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
      (Submodule.add_mem _ ?_ ?_)) ?_
    · exact Fil_mono (by omega) (hB (n + 2) 0 _ On1 ih (Fil_zero _))
    · exact Fil_mono (by omega) (hB (n + 1) 1 _ _ hD₂ he1)
    · exact Fil_mono (by omega) (hB 1 (n + 1) _ _ he hD)
    · exact Fil_mono (by omega) (hB 0 (n + 2) Pn _ (Fil_zero _) ih)
    · exact Fil_mono (by omega) (hE.lip (n + 1) On1 On hD)

end PassChain

/-! ### The concrete `κ ℓ₂` part -/

section Cauchy

variable (ℓ : V →ₗ[R] V →ₗ[R] V)

/-- `κ · (x ⋆ y)`: `(κ (x ⋆ y))_m = Σ_{i+j=m−1} ℓ(x_i, y_j) = Σ_{i<m} ℓ(x_i, y_{m−1−i})`. -/
def cauchyKappa : (ℕ → V) →ₗ[R] (ℕ → V) →ₗ[R] (ℕ → V) :=
  LinearMap.mk₂ R
    (fun x y m => ∑ i ∈ Finset.range m, ℓ (x i) (y (m - 1 - i)))
    (fun x x' y => by funext m; simp [Finset.sum_add_distrib])
    (fun r x y => by funext m; simp [Finset.smul_sum])
    (fun x y y' => by funext m; simp [Finset.sum_add_distrib])
    (fun r x y => by funext m; simp [Finset.smul_sum])

/-- `κ ℓ₂` raises degree by one: `cauchyKappa ℓ (F^a, F^b) ⊆ F^{a+b+1}`. -/
theorem cauchyKappa_raises : BilinRaises (cauchyKappa ℓ) := by
  intro a b x y hx hy m hm
  simp only [cauchyKappa, LinearMap.mk₂_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rcases Nat.lt_or_ge i a with h1 | h1
  · simp [hx i h1]
  · simp [hy (m - 1 - i) (by omega)]

end Cauchy

end SRFormal
