/-
# The interaction filtration (P2 Def "The interaction filtration", Lem "The perturbation raises
filtration degree", Rem "Smallness"; the filtered form of the HPL)

`V⟦κ⟧` is modelled as sequences `ℕ → V`, the `m`-th term being the coefficient of `κ^m`.
`F^m = κ^m V⟦κ⟧` is the submodule of sequences whose coefficients below `m` vanish. This space is
`κ`-adically complete by construction: a sequence is determined by its coefficients.

* `ext f` is the `κ`-linear (coefficientwise) extension of a linear map; it preserves `F`.
  `SDR.ext` extends an SDR coefficientwise.
* `kappa` is multiplication by `κ`; it raises filtration degree by exactly one.
* `filtration_raise`: if `δ` raises filtration degree by one and `K`, `i`, `p` preserve it, then
  `δK`, `Kδ` raise it by one (P2 Lem "The perturbation raises filtration degree", abstractly).
* `geomInv T`: when `T` raises filtration degree, the geometric series `Σ_k (−T)^k` converges
  coefficientwise (each coefficient is a finite sum) and is a two-sided inverse of `id + T`.
* `filteredPerturbation`: so the HPL applies, and its data are the paper's geometric series
  (`filtered_iδ`, `filtered_pδ`, `filtered_Kδ`).
-/
import SRFormal.HPL.Lemma

namespace SRFormal

open LinearMap Module

variable {R : Type*} [CommRing R]
variable {V W U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

/-- `F^m = κ^m V⟦κ⟧`: sequences whose coefficients below `m` vanish. -/
def Fil (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V] (m : ℕ) :
    Submodule R (ℕ → V) where
  carrier := {x | ∀ k < m, x k = 0}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' k _ := rfl
  smul_mem' r x hx k hk := by simp [hx k hk]

theorem mem_Fil {m : ℕ} {x : ℕ → V} : x ∈ Fil R V m ↔ ∀ k < m, x k = 0 := Iff.rfl

theorem Fil_zero (x : ℕ → V) : x ∈ Fil R V 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Fil_mono {m n : ℕ} (h : m ≤ n) {x : ℕ → V} (hx : x ∈ Fil R V n) : x ∈ Fil R V m :=
  fun k hk => hx k (lt_of_lt_of_le hk h)

/-- The filtration is Hausdorff: `⋂_m F^m = 0`. -/
theorem eq_zero_of_forall_Fil {x : ℕ → V} (h : ∀ m, x ∈ Fil R V m) : x = 0 :=
  funext fun k => h (k + 1) k (Nat.lt_succ_self k)

theorem sub_mem_Fil_iff {m : ℕ} {x y : ℕ → V} : x - y ∈ Fil R V m ↔ ∀ k < m, x k = y k := by
  simp [mem_Fil, sub_eq_zero]

/-- `T` raises filtration degree by `r`. -/
def RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → W)) (r : ℕ) : Prop :=
  ∀ m x, x ∈ Fil R V m → T x ∈ Fil R W (m + r)

/-- The coefficientwise (`κ`-linear) extension of a linear map. -/
def ext (f : V →ₗ[R] W) : (ℕ → V) →ₗ[R] (ℕ → W) := LinearMap.compLeft f ℕ

@[simp] theorem ext_apply (f : V →ₗ[R] W) (x : ℕ → V) (k : ℕ) : ext f x k = f (x k) := rfl

theorem ext_comp (f : V →ₗ[R] W) (g : U →ₗ[R] V) : ext (f ∘ₗ g) = ext f ∘ₗ ext g := rfl
theorem ext_id : ext (LinearMap.id : V →ₗ[R] V) = LinearMap.id := rfl
theorem ext_add (f g : V →ₗ[R] W) : ext (f + g) = ext f + ext g := rfl
theorem ext_sub (f g : V →ₗ[R] W) : ext (f - g) = ext f - ext g := rfl
theorem ext_zero : ext (0 : V →ₗ[R] W) = 0 := rfl

/-- `κ`-linear maps preserve the filtration. -/
theorem ext_raises (f : V →ₗ[R] W) : RaisesBy (ext f) 0 := fun m x hx k hk => by
  simp [hx k hk]

/-- The coefficientwise extension of an SDR. -/
def SDR.ext {dA : V →ₗ[R] V} {dB : W →ₗ[R] W} (S : SDR dA dB) : SDR (ext dA) (ext dB) where
  i := SRFormal.ext S.i
  p := SRFormal.ext S.p
  K := SRFormal.ext S.K
  dA_sq := by rw [← ext_comp, S.dA_sq, ext_zero]
  dB_sq := by rw [← ext_comp, S.dB_sq, ext_zero]
  i_chain := by rw [← ext_comp, ← ext_comp, S.i_chain]
  p_chain := by rw [← ext_comp, ← ext_comp, S.p_chain]
  p_i := by rw [← ext_comp, S.p_i, ext_id]
  homotopy := by rw [← ext_comp, ← ext_id, ← ext_sub, S.homotopy, ext_add, ext_comp, ext_comp]
  K_i := by rw [← ext_comp, S.K_i, ext_zero]
  p_K := by rw [← ext_comp, S.p_K, ext_zero]
  K_K := by rw [← ext_comp, S.K_K, ext_zero]

/-- Multiplication by `κ`: the shift `(κx)_k = x_{k−1}`, `(κx)_0 = 0`. -/
def kappa : (ℕ → V) →ₗ[R] (ℕ → V) where
  toFun x k := if k = 0 then 0 else x (k - 1)
  map_add' x y := by funext k; by_cases h : k = 0 <;> simp [h]
  map_smul' r x := by funext k; by_cases h : k = 0 <;> simp [h]

/-- `κ` raises filtration degree by exactly one: `κx ∈ F^{m+1} ↔ x ∈ F^m`. -/
theorem kappa_mem_Fil_iff (m : ℕ) (x : ℕ → V) :
    (kappa (R := R)) x ∈ Fil R V (m + 1) ↔ x ∈ Fil R V m := by
  constructor
  · intro h k hk
    have := h (k + 1) (by omega)
    simpa [kappa] using this
  · intro h k hk
    by_cases hk0 : k = 0
    · simp [kappa, hk0]
    · simp only [kappa, LinearMap.coe_mk, AddHom.coe_mk, hk0, ↓reduceIte]
      exact h (k - 1) (by omega)

theorem kappa_raises : RaisesBy (kappa (R := R) (V := V)) 1 :=
  fun m x hx => (kappa_mem_Fil_iff m x).mpr hx

/-- A perturbation `κ · ext ℓ` (one binary-type vertex) raises degree by exactly one. -/
theorem kappa_ext_raises (ℓ : V →ₗ[R] V) : RaisesBy (kappa ∘ₗ ext ℓ) 1 :=
  fun m x hx => kappa_raises m _ (ext_raises ℓ m x hx)

theorem RaisesBy.comp {T : (ℕ → V) →ₗ[R] (ℕ → W)} {T' : (ℕ → W) →ₗ[R] (ℕ → U)} {r r' : ℕ}
    (h : RaisesBy T r) (h' : RaisesBy T' r') : RaisesBy (T' ∘ₗ T) (r + r') :=
  fun m x hx => by
    have := h' (m + r) (T x) (h m x hx)
    rwa [add_assoc] at this

/-- **P2 Lem "The perturbation raises filtration degree"**, abstractly: if `δ` raises degree by
one and `K` preserves it, then `δK` and `Kδ` raise it by one. -/
theorem filtration_raise {δ K : (ℕ → V) →ₗ[R] (ℕ → V)} (hδ : RaisesBy δ 1) (hK : RaisesBy K 0) :
    RaisesBy (δ ∘ₗ K) 1 ∧ RaisesBy (K ∘ₗ δ) 1 :=
  ⟨by simpa using hK.comp hδ, by simpa using hδ.comp hK⟩

/-! ### The geometric series -/

section Geom

variable (T : End R (ℕ → V))

theorem pow_raises (hT : RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → V)) 1) (k : ℕ) :
    RaisesBy (((-T) ^ k : End R (ℕ → V)) : (ℕ → V) →ₗ[R] (ℕ → V)) k := by
  induction k with
  | zero => intro m x hx; simpa using hx
  | succ k ih =>
    intro m x hx
    rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, ← add_assoc]
    exact Submodule.neg_mem _ (hT _ _ (ih m x hx))

/-- The partial sums `s_n = Σ_{k<n} (−T)^k`. -/
def psumT (n : ℕ) : End R (ℕ → V) := ∑ k ∈ Finset.range n, (-T) ^ k

/-- The coefficientwise sum of the geometric series: `(Σ_k (−T)^k x)_m = (s_{m+1} x)_m`. -/
def geomInv (T : End R (ℕ → V)) : End R (ℕ → V) where
  toFun x m := psumT T (m + 1) x m
  map_add' x y := by funext m; simp
  map_smul' r x := by funext m; simp

theorem geomInv_apply (x : ℕ → V) (m : ℕ) : geomInv T x m = psumT T (m + 1) x m := rfl

variable {T}

theorem psumT_succ_sub (hT : RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → V)) 1) (n : ℕ) (x : ℕ → V) :
    psumT T (n + 1) x - psumT T n x ∈ Fil R V n := by
  simp only [psumT, Finset.sum_range_succ, LinearMap.add_apply, add_sub_cancel_left]
  have := pow_raises T hT n 0 x (Fil_zero x)
  simpa using this

theorem psumT_sub (hT : RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → V)) 1) (n j : ℕ) (x : ℕ → V) :
    psumT T (n + j) x - psumT T n x ∈ Fil R V n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := psumT_succ_sub hT (n + j) x
    have : psumT T (n + (j + 1)) x - psumT T n x =
        (psumT T (n + j + 1) x - psumT T (n + j) x) + (psumT T (n + j) x - psumT T n x) := by
      rw [← add_assoc]; abel
    rw [this]
    exact Submodule.add_mem _ (Fil_mono (by omega) h) ih

/-- `Σ_k (−T)^k x ≡ s_n x (mod F^n)`. -/
theorem geomInv_sub_psumT (hT : RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → V)) 1) (n : ℕ) (x : ℕ → V) :
    geomInv T x - psumT T n x ∈ Fil R V n := by
  rw [sub_mem_Fil_iff]
  intro k hk
  rw [geomInv_apply]
  have h := psumT_sub hT (k + 1) (n - (k + 1)) x
  rw [show k + 1 + (n - (k + 1)) = n by omega, sub_mem_Fil_iff] at h
  exact (h k (Nat.lt_succ_self k)).symm

theorem one_add_mul_psumT (n : ℕ) : (1 + T) * psumT T n = 1 - (-T) ^ n := by
  have := mul_neg_geom_sum (-T) n
  rwa [sub_neg_eq_add] at this

theorem psumT_mul_one_add (n : ℕ) : psumT T n * (1 + T) = 1 - (-T) ^ n := by
  have := geom_sum_mul_neg (-T) n
  rwa [sub_neg_eq_add] at this

/-- **The geometric series inverts `id + T`** (right inverse). -/
theorem one_add_geomInv (hT : RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → V)) 1) :
    (1 + T) * geomInv T = 1 := by
  refine LinearMap.ext fun x => funext fun m => ?_
  have hdiff := geomInv_sub_psumT hT (m + 1) x
  have hT' : T (geomInv T x) - T (psumT T (m + 1) x) ∈ Fil R V (m + 1 + 1) := by
    rw [← map_sub]; exact hT (m + 1) _ hdiff
  have e1 := (sub_mem_Fil_iff.mp hdiff) m (Nat.lt_succ_self m)
  have e2 := (sub_mem_Fil_iff.mp hT') m (by omega)
  have e3 := congrArg (fun f : End R (ℕ → V) => f x m) (one_add_mul_psumT (T := T) (m + 1))
  have e4 := pow_raises T hT (m + 1) 0 x (Fil_zero x) m (by omega)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
    LinearMap.sub_apply, Pi.sub_apply] at e3 ⊢
  rw [e1, e2, e3, e4, sub_zero]

/-- **The geometric series inverts `id + T`** (left inverse). -/
theorem geomInv_one_add (hT : RaisesBy (T : (ℕ → V) →ₗ[R] (ℕ → V)) 1) :
    geomInv T * (1 + T) = 1 := by
  refine LinearMap.ext fun x => funext fun m => ?_
  have e3 := congrArg (fun f : End R (ℕ → V) => f x m) (psumT_mul_one_add (T := T) (m + 1))
  have e4 := pow_raises T hT (m + 1) 0 x (Fil_zero x) m (by omega)
  simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.sub_apply, Pi.sub_apply] at e3
  rw [mul_apply_eq_comp, geomInv_apply, e3, e4, sub_zero, one_apply_eq_self]

end Geom

/-! ### The filtered HPL -/

section FilteredHPL

variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}

/-- **The HPL in the complete filtered setting.** If `K` preserves the filtration and `δ` raises
it, then `X = Σ_k (−δK)^k` (coefficientwise) inverts `id + δK`. -/
def filteredPerturbation (S : SDR dA dB) (hK : RaisesBy S.K 0) (δ : (ℕ → V) →ₗ[R] (ℕ → V))
    (hδ : RaisesBy δ 1) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) : S.Perturbation where
  δ := δ
  sq := sq
  X := geomInv ((δ : End R (ℕ → V)) * S.K)
  X_left := geomInv_one_add (filtration_raise hδ hK).1
  X_right := one_add_geomInv (filtration_raise hδ hK).1

variable (S : SDR dA dB) (hK : RaisesBy S.K 0) (δ : (ℕ → V) →ₗ[R] (ℕ → V)) (hδ : RaisesBy δ 1)
  (sq : (dA + δ) ∘ₗ (dA + δ) = 0)

/-- `p_δ = p Σ_k (−δK)^k`, the series converging coefficientwise. -/
theorem filtered_pδ (x : ℕ → V) :
    (filteredPerturbation S hK δ hδ sq).pδ x = S.p (geomInv ((δ : End R (ℕ → V)) * S.K) x) :=
  SDR.Perturbation.pδ_eq _ x

/-- `K_δ = K Σ_k (−δK)^k`. -/
theorem filtered_Kδ (x : ℕ → V) :
    (filteredPerturbation S hK δ hδ sq).Kδ x = S.K (geomInv ((δ : End R (ℕ → V)) * S.K) x) :=
  SDR.Perturbation.Kδ_eq _ x

/-- `i_δ = Σ_k (−Kδ)^k i`, the series converging coefficientwise. -/
theorem filtered_iδ (b : ℕ → W) :
    (filteredPerturbation S hK δ hδ sq).iδ b = geomInv ((S.K : End R (ℕ → V)) * δ) (S.i b) := by
  set P := filteredPerturbation S hK δ hδ sq
  set v : End R (ℕ → V) := 1 - (S.K : End R (ℕ → V)) * P.Aop
  have hv : (1 + (S.K : End R (ℕ → V)) * δ) * v = 1 := by
    refine LinearMap.ext fun y => ?_
    have := P.invKδ_right y
    simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, v,
      LinearMap.sub_apply] at this ⊢
    exact this
  have hu : geomInv ((S.K : End R (ℕ → V)) * δ) * (1 + (S.K : End R (ℕ → V)) * δ) = 1 :=
    geomInv_one_add (filtration_raise hδ hK).2
  rw [SDR.Perturbation.inverse_unique hu hv]
  rfl

/-- Each coefficient of the series is a finite sum: the `κ^m`-coefficient of `Σ_k (−T)^k x`
only involves `k ≤ m` (P2 Rem "Smallness"). -/
theorem geomInv_coeff_finite (T : End R (ℕ → V)) (x : ℕ → V) (m : ℕ) :
    geomInv T x m = ∑ k ∈ Finset.range (m + 1), ((-T) ^ k) x m := by
  simp [geomInv_apply, psumT, Finset.sum_apply]

end FilteredHPL

end SRFormal
