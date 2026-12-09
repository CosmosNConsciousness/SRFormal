/-
# The HPL coefficientwise in `ϰ` (P2 §6.6.1, text of 9 December)

P2: "… so \cite[Thm.~1.5]{Berglund2014} applies, coefficientwise in $\varkappa$. Each coefficient
is a finite computation: the component of $\delta$ extending $\ell_{k}$ lowers arity by $k-1$ and
carries $\varkappa^{k-1}$, while $\hat K$, $\hat S(i)$ and $\hat S(p)$ preserve arity, so at a fixed
power of $\varkappa$ only finitely many terms of the perturbation series contribute to each
$\mathrm{Sym}^{m}$."

The `ϰ`-graded object is `Π_n Π_m X_m`, modelled as `ℕ → ∀ m, X m`: `x n m` is the coefficient
of `ϰ^n` in arity `m`. (`X m` is `Sym^m` or `A^{⊗m}`.)

1. **δ from arity-lowering components** (`deltaK`). Given components `D j m : X_{m+j+1} → X_m`
   (the part of the coderivation of `ℓ_{j+2}` that lands in arity `m`), δ is
   `(δx)_{n,m} = Σ_{j<n} D_{j,m} (x_{n−j−1, m+j+1})`. Each coefficient is a **finite sum by
   construction**: no completion is needed to define δ on `Π_n Π_m`, because `ℓ_k` carries
   `ϰ^{k−1}`. Its terms keep `n + m` fixed (`deltaK_apply`), and δ raises the `ϰ`-filtration by
   one (`deltaK_raises`).
2. **Cone-locality** (`ConeLocal`). A map is cone-local if its `(n, m)`-coefficient depends only
   on the inputs `x_{n', m'}` with `n' ≤ n` and `n' + m' = n + m`, a set of `n + 1` components.
   Arity-preserving maps (`K̂`, `Ŝ(i)`, `Ŝ(p)`, `∂̂`) and δ are cone-local, and the class is
   closed under sums, composition and the coefficientwise geometric series. So **every output of
   the HPL is cone-local** (`hpl_coneLocal`): at `ϰ^n` the `Sym^m`-coefficient of `i_δ`, `p_δ`,
   `K_δ`, `∂_B^δ` depends on `n + 1` input components, through the `n + 1` terms `k ≤ n` of the
   series (`hpl_iδ_coeff`). This is P2's sentence.
3. **The coderivation of `ℓ_k`** (`coder`). For `f : V^{⊗(j+1)} → V`, the arity-`m` component
   `Σ_r ε^{⊗r} ⊗ f ⊗ 1^{⊗s} : V^{⊗(m+j)} → V^{⊗m}` lowers arity by `j`, and is an odd coderivation
   of deconcatenation (`coder_deconcat`). `deltaL ℓ` is δ built from a family `ℓ_k`, and it is an
   odd coderivation of the `ϰ`-graded deconcatenation coproduct
   `Π_n Π_m V^{⊗m} → Π_n Π_{p,q} V^{⊗p} ⊗ V^{⊗q}` (`deltaL_coder`), coefficientwise.
4. **Card 198's nilpotence hypotheses, discharged** (`SDR.CoalgNumber.nil₂_of_smul`, `nil_of_smul`,
   `iδ_coalg_ϰ`, `pδ_coalg_ϰ`, `dBδ_coder_ϰ`). Over a base ring in which `ϰ` is nilpotent (the
   `ϰ`-truncated object, `ϰ^{J+1} = 0`), `δ = ϰ • δ'` makes both composites of Props A, B
   nilpotent, so Props A–C hold with only the coderivation hypothesis. On `Π_n` itself the
   composites raise the filtration (`deltaK_comp_raises`), so their powers vanish coefficientwise.
-/
import SRFormal.HPL.CoalgHomotopy
import SRFormal.HPL.CoalgTransfer

namespace SRFormal

open LinearMap TensorProduct TensorPow

universe u

/-! ### 1. δ from arity-lowering components -/

section Graded

variable {R : Type u} [CommRing R]
variable {X Y Z : ℕ → Type*} [∀ m, AddCommGroup (X m)] [∀ m, Module R (X m)]
  [∀ m, AddCommGroup (Y m)] [∀ m, Module R (Y m)] [∀ m, AddCommGroup (Z m)] [∀ m, Module R (Z m)]

/-- **δ on the `ϰ`-graded object `Π_n Π_m X_m`** from components `D j m : X_{m+j+1} → X_m`, the
part of the coderivation of `ℓ_{j+2}` (weight `ϰ^{j+1}`) landing in arity `m`:
`(δx)_{n,m} = Σ_{j<n} D_{j,m} x_{n−j−1, m+j+1}`. -/
def deltaK (D : ∀ j m, X (m + (j + 1)) →ₗ[R] X m) : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, X m) where
  toFun x n m := ∑ j ∈ Finset.range n, D j m (x (n - (j + 1)) (m + (j + 1)))
  map_add' x y := by funext n m; simp [Finset.sum_add_distrib]
  map_smul' r x := by funext n m; simp [Finset.smul_sum]

/-- Each coefficient of δ is a finite sum of `n` terms, and each term keeps `ϰ`-power plus arity
fixed: `(n − j − 1) + (m + j + 1) = n + m`. -/
theorem deltaK_apply (D : ∀ j m, X (m + (j + 1)) →ₗ[R] X m) (x : ℕ → ∀ m, X m) (n m : ℕ) :
    deltaK D x n m = ∑ j ∈ Finset.range n, D j m (x (n - (j + 1)) (m + (j + 1))) := rfl

/-- **δ raises the `ϰ`-filtration by one** (P2 Lem "The perturbation raises filtration degree",
for δ built from the `ℓ_k`). -/
theorem deltaK_raises (D : ∀ j m, X (m + (j + 1)) →ₗ[R] X m) : RaisesBy (deltaK D) 1 := by
  intro M x hx k hk
  funext m
  simp only [deltaK_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hx (k - (j + 1)) (by omega)]
  simp

/-- An arity-preserving map, extended coefficientwise in `ϰ` (`K̂`, `Ŝ(i)`, `Ŝ(p)`, `∂̂`). -/
def diag (f : ∀ m, X m →ₗ[R] Y m) : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m) :=
  SRFormal.ext (LinearMap.piMap f)

@[simp] theorem diag_apply (f : ∀ m, X m →ₗ[R] Y m) (x : ℕ → ∀ m, X m) (n m : ℕ) :
    diag f x n m = f m (x n m) := rfl

/-- δ with one factor of `ϰ` removed: `(δ'x)_{n,m} = Σ_{j≤n} D_{j,m} x_{n−j, m+j+1}`. -/
def deltaK0 (D : ∀ j m, X (m + (j + 1)) →ₗ[R] X m) : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, X m) where
  toFun x n m := ∑ j ∈ Finset.range (n + 1), D j m (x (n - j) (m + (j + 1)))
  map_add' x y := by funext n m; simp [Finset.sum_add_distrib]
  map_smul' r x := by funext n m; simp [Finset.smul_sum]

/-- **`δ = ϰ · δ'`**: every component of δ carries at least one factor of `ϰ` (`ℓ_k` carries
`ϰ^{k−1}`, `k ≥ 2`). This is the form used to discharge card 198's nilpotence hypotheses. -/
theorem deltaK_eq_kappa (D : ∀ j m, X (m + (j + 1)) →ₗ[R] X m) :
    deltaK D = kappa ∘ₗ deltaK0 D := by
  refine LinearMap.ext fun x => funext fun n => funext fun m => ?_
  cases n with
  | zero => simp [deltaK_apply, kappa]
  | succ n =>
    simp only [deltaK_apply, LinearMap.comp_apply, kappa, deltaK0, LinearMap.coe_mk,
      AddHom.coe_mk, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]

/-! ### 2. Cone-locality -/

/-- The cone of `(n, m)`: the `n + 1` index pairs `(n', m')` with `n' ≤ n` and `n' + m' = n + m`. -/
def InCone (n m n' m' : ℕ) : Prop := n' ≤ n ∧ n' + m' = n + m

theorem InCone.trans {n m n' m' n'' m'' : ℕ} (h : InCone n m n' m') (h' : InCone n' m' n'' m'') :
    InCone n m n'' m'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **Cone-local**: the `(n, m)`-coefficient of `T x` depends only on the coefficients of `x` in
the cone of `(n, m)`. -/
def ConeLocal (T : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)) : Prop :=
  ∀ n m (x : ℕ → ∀ m, X m), (∀ n' m', InCone n m n' m' → x n' m' = 0) → T x n m = 0

theorem ConeLocal.eq {T : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)} (hT : ConeLocal T) {n m : ℕ}
    {x y : ℕ → ∀ m, X m} (h : ∀ n' m', InCone n m n' m' → x n' m' = y n' m') :
    T x n m = T y n m := by
  have := hT n m (x - y) fun n' m' h' => by simp [h n' m' h']
  simpa [sub_eq_zero] using this

theorem ConeLocal.comp {T : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)}
    {T' : (ℕ → ∀ m, Y m) →ₗ[R] (ℕ → ∀ m, Z m)} (hT : ConeLocal T) (hT' : ConeLocal T') :
    ConeLocal (T' ∘ₗ T) := fun n m x hx =>
  hT' n m (T x) fun n' m' h => hT n' m' x fun n'' m'' h' => hx n'' m'' (h.trans h')

theorem ConeLocal.add {T T' : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)} (hT : ConeLocal T)
    (hT' : ConeLocal T') : ConeLocal (T + T') := fun n m x hx => by
  simp [hT n m x hx, hT' n m x hx]

theorem ConeLocal.neg {T : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)} (hT : ConeLocal T) :
    ConeLocal (-T) := fun n m x hx => by simp [hT n m x hx]

theorem ConeLocal.sub {T T' : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)} (hT : ConeLocal T)
    (hT' : ConeLocal T') : ConeLocal (T - T') := by
  rw [sub_eq_add_neg]; exact hT.add hT'.neg

theorem coneLocal_zero : ConeLocal (0 : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)) :=
  fun _ _ _ _ => rfl

theorem coneLocal_id : ConeLocal (LinearMap.id : (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, X m)) :=
  fun n m _ hx => hx n m ⟨le_rfl, rfl⟩

theorem ConeLocal.sum {ι : Type*} (s : Finset ι) {T : ι → (ℕ → ∀ m, X m) →ₗ[R] (ℕ → ∀ m, Y m)}
    (hT : ∀ i ∈ s, ConeLocal (T i)) : ConeLocal (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coneLocal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

/-- Arity-preserving maps are cone-local. -/
theorem diag_coneLocal (f : ∀ m, X m →ₗ[R] Y m) : ConeLocal (diag f) := fun n m x hx => by
  simp [hx n m ⟨le_rfl, rfl⟩]

/-- **δ is cone-local**: its term `j` reads `x_{n−j−1, m+j+1}`, which lies in the cone. -/
theorem deltaK_coneLocal (D : ∀ j m, X (m + (j + 1)) →ₗ[R] X m) : ConeLocal (deltaK D) :=
  fun n m x hx => by
    simp only [deltaK_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hx _ _ ⟨Nat.sub_le _ _, by omega⟩, map_zero]

theorem ConeLocal.pow {T : Module.End R (ℕ → ∀ m, X m)} (hT : ConeLocal (T : (ℕ → ∀ m, X m) →ₗ[R] _))
    (k : ℕ) : ConeLocal ((T ^ k : Module.End R (ℕ → ∀ m, X m)) : (ℕ → ∀ m, X m) →ₗ[R] _) := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_eq_id]; exact coneLocal_id
  | succ k ih => rw [pow_succ', Module.End.mul_eq_comp]; exact ih.comp hT

/-- **The coefficientwise geometric series is cone-local**: its `(n, m)`-coefficient is the
partial sum `Σ_{k ≤ n} (−T)^k`, a finite sum of cone-local maps. -/
theorem geomInv_coneLocal {T : Module.End R (ℕ → ∀ m, X m)}
    (hT : ConeLocal (T : (ℕ → ∀ m, X m) →ₗ[R] _)) :
    ConeLocal ((geomInv T : Module.End R (ℕ → ∀ m, X m)) : (ℕ → ∀ m, X m) →ₗ[R] _) :=
  fun n m x hx => by
    rw [geomInv_apply]
    exact ConeLocal.sum _ (fun k _ => hT.neg.pow k) n m x hx

/-! ### The HPL on `Π_n Π_m`, coefficientwise -/

variable {A B : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
  [∀ m, AddCommGroup (B m)] [∀ m, Module R (B m)]
variable {dA : ∀ m, A m →ₗ[R] A m} {dB : ∀ m, B m →ₗ[R] B m}

/-- The SDR of `Π_m A_m` onto `Π_m B_m`, extended coefficientwise in `ϰ` (P2's lifted retract:
`K̂`, `Ŝ(i)`, `Ŝ(p)`, `∂̂` arity by arity). -/
abbrev gradedSDR (S : ∀ m, SDR (dA m) (dB m)) := (SDR.pi S).ext

theorem gradedSDR_K_raises (S : ∀ m, SDR (dA m) (dB m)) : RaisesBy (gradedSDR S).K 0 :=
  ext_raises _

/-- **The HPL with δ built from arity-lowering components**, on `Π_n Π_m`. -/
def gradedPerturbation (S : ∀ m, SDR (dA m) (dB m)) (D : ∀ j m, A (m + (j + 1)) →ₗ[R] A m)
    (sq : (SRFormal.ext (LinearMap.piMap dA) + deltaK D) ∘ₗ
      (SRFormal.ext (LinearMap.piMap dA) + deltaK D) = 0) : (gradedSDR S).Perturbation :=
  filteredPerturbation (gradedSDR S) (gradedSDR_K_raises S) (deltaK D) (deltaK_raises D) sq

variable (S : ∀ m, SDR (dA m) (dB m)) (D : ∀ j m, A (m + (j + 1)) →ₗ[R] A m)
  (sq : (SRFormal.ext (LinearMap.piMap dA) + deltaK D) ∘ₗ
      (SRFormal.ext (LinearMap.piMap dA) + deltaK D) = 0)

theorem gradedSDR_i_coneLocal : ConeLocal (gradedSDR S).i := diag_coneLocal _
theorem gradedSDR_p_coneLocal : ConeLocal (gradedSDR S).p := diag_coneLocal _
theorem gradedSDR_K_coneLocal : ConeLocal (gradedSDR S).K := diag_coneLocal _

theorem gradedPerturbation_Aop_coneLocal : ConeLocal (gradedPerturbation S D sq).Aop := by
  have hδK : ConeLocal (((deltaK D : Module.End R (ℕ → ∀ m, A m)) * (gradedSDR S).K :
      Module.End R (ℕ → ∀ m, A m)) : (ℕ → ∀ m, A m) →ₗ[R] _) :=
    (gradedSDR_K_coneLocal S).comp (deltaK_coneLocal D)
  exact (deltaK_coneLocal D).comp (geomInv_coneLocal hδK)

/-- **P2's finiteness sentence**: every output of the HPL on `Π_n Π_m` is cone-local. At a fixed
power `ϰ^n`, the arity-`m` coefficient of `i_δ b`, `p_δ x`, `K_δ x` and `∂_B^δ b` depends only on
the `n + 1` input components in the cone of `(n, m)`. -/
theorem hpl_coneLocal :
    ConeLocal (gradedPerturbation S D sq).iδ ∧ ConeLocal (gradedPerturbation S D sq).pδ ∧
      ConeLocal (gradedPerturbation S D sq).Kδ ∧ ConeLocal (gradedPerturbation S D sq).dBδ := by
  have hA := gradedPerturbation_Aop_coneLocal S D sq
  have hi := gradedSDR_i_coneLocal S
  have hp := gradedSDR_p_coneLocal S
  have hK := gradedSDR_K_coneLocal S
  refine ⟨hi.sub ((hi.comp hA).comp hK), hp.sub ((hK.comp hA).comp hp),
    hK.sub ((hK.comp hA).comp hK), (diag_coneLocal dB).add ((hi.comp hA).comp hp)⟩

/-- **Only finitely many terms of the perturbation series contribute** at `ϰ^n`: the coefficient
of `i_δ b` is the sum of the `n + 1` terms `(−K̂δ)^k Ŝ(i) b`, `k ≤ n`, each of which is
cone-local; terms with `k > n` vanish there, since each δ raises the `ϰ`-power. -/
theorem hpl_iδ_coeff (b : ℕ → ∀ m, B m) (n m : ℕ) :
    (gradedPerturbation S D sq).iδ b n m =
      ∑ k ∈ Finset.range (n + 1),
        (((-(((gradedSDR S).K : Module.End R (ℕ → ∀ m, A m)) * deltaK D)) ^ k)
          ((gradedSDR S).i b)) n m := by
  rw [show (gradedPerturbation S D sq).iδ b = _ from filtered_iδ _ _ _ _ _ b,
    geomInv_coeff_finite]
  simp [Finset.sum_apply]

theorem hpl_term_vanishes (x : ℕ → ∀ m, A m) {n k : ℕ} (hk : n < k) :
    (((-(((gradedSDR S).K : Module.End R (ℕ → ∀ m, A m)) * deltaK D)) ^ k) x) n = 0 :=
  pow_raises _ (filtration_raise (deltaK_raises D) (gradedSDR_K_raises S)).2 k 0 x (Fil_zero x)
    n (by omega)

/-- The composites of card 198's nilpotence hypotheses raise the `ϰ`-filtration when δ is built
from the `ℓ_k` and the other factors preserve arity: their powers vanish coefficientwise. -/
theorem deltaK_comp_raises (f g : ∀ m, A m →ₗ[R] A m) :
    RaisesBy (deltaK D ∘ₗ diag f ∘ₗ diag g) 1 := by
  have h := ((ext_raises (piMap g)).comp (ext_raises (piMap f))).comp (deltaK_raises D)
  simpa [diag] using h

end Graded


/-! ### P2's object: `Ŝ(A[1]) = Π_m Sym^m`, coefficientwise in `ϰ` -/

section Hat

variable {R : Type u} [Field R] [CharZero R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign)

/-- **P2's finiteness sentence on `Ŝ(A[1]) = Π_m Sym^m`**: for δ given by components
`D j m : Sym^{m+j+1} → Sym^m` (the part of the coderivation of `ℓ_{j+2}`, weight `ϰ^{j+1}`,
landing in arity `m`) and the lifted retract `(Ŝ(i), Ŝ(p), K̂)` of card 190 (`symSDR`, whose
product is `hatSDR`), every output of the HPL is cone-local: at `ϰ^n` the `Sym^m`-coefficient
depends on `n + 1` input components, through the `n + 1` terms `k ≤ n` of the series. -/
theorem hat_hpl_coneLocal
    (D : ∀ j m, LinearMap.range (SDR.symA σ (m + (j + 1))) →ₗ[R] LinearMap.range (SDR.symA σ m)) :
    ∀ sq, ConeLocal (gradedPerturbation (fun m => SDR.symSDR σ m) D sq).iδ ∧
      ConeLocal (gradedPerturbation (fun m => SDR.symSDR σ m) D sq).pδ ∧
      ConeLocal (gradedPerturbation (fun m => SDR.symSDR σ m) D sq).Kδ ∧
      ConeLocal (gradedPerturbation (fun m => SDR.symSDR σ m) D sq).dBδ :=
  fun sq => hpl_coneLocal (fun m => SDR.symSDR σ m) D sq

end Hat

/-! ### 3. The coderivation extending `ℓ_k` -/

section Coder

variable {R : Type u} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The output of `ε^{⊗r} ⊗ f ⊗ 1^{⊗s}` on the pure tensor `g` of arity `m + j`, with `f` of
arity `j + 1` in output slot `r` (so `s = m − 1 − r`). -/
def coderFun (ε : V →ₗ[R] V) {j m : ℕ} (f : T R V (j + 1) →ₗ[R] V) (r : Fin m)
    (g : Fin (m + j) → V) : Fin m → V := fun i =>
  if (i : ℕ) < r then ε (g ⟨i, by omega⟩)
  else if (i : ℕ) = r then
    f (PiTensorProduct.tprod R fun t : Fin (j + 1) => g ⟨r + t, by omega⟩)
  else g ⟨i + j, by omega⟩

/-- Changing one input of `coderFun` changes one output slot, linearly. -/
theorem coderFun_update (ε : V →ₗ[R] V) {j m : ℕ} (f : T R V (j + 1) →ₗ[R] V) (r : Fin m)
    [DecidableEq (Fin (m + j))] (g : Fin (m + j) → V) (a : Fin (m + j)) :
    ∃ (o : Fin m) (v : V →ₗ[R] V), ∀ w,
      coderFun ε f r (Function.update g a w) = Function.update (coderFun ε f r g) o (v w) := by
  classical
  have gc : ∀ (b : Fin (m + j)) (w : V), Function.update g a w b = if (b : ℕ) = a then w else g b :=
    fun b w => by rw [Function.update_apply]; simp only [Fin.ext_iff]
  by_cases h1 : (a : ℕ) < r
  · have hne : ∀ t : Fin (j + 1), ¬ ((r : ℕ) + t = a) := fun t => by omega
    refine ⟨⟨a, by omega⟩, ε, fun w => funext fun i => ?_⟩
    rw [Function.update_apply]
    simp only [coderFun, gc, Fin.ext_iff, hne, ite_false]
    split_ifs <;> first | rfl | omega
  by_cases h2 : (a : ℕ) ≤ r + j
  · refine ⟨r, f ∘ₗ (PiTensorProduct.tprod R).toLinearMap
      (fun t : Fin (j + 1) => g ⟨r + t, by omega⟩) ⟨a - r, by omega⟩, fun w => funext fun i => ?_⟩
    have hu : Function.update (fun t : Fin (j + 1) => g ⟨r + t, by omega⟩) ⟨a - r, by omega⟩ w =
        fun t : Fin (j + 1) => if (r : ℕ) + (t : ℕ) = a then w else g ⟨r + t, by omega⟩ := by
      funext t
      rw [Function.update_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    rw [Function.update_apply]
    simp only [coderFun, gc, Fin.ext_iff, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
      hu]
    split_ifs <;> first | rfl | omega
  · have hne : ∀ t : Fin (j + 1), ¬ ((r : ℕ) + t = a) := fun t => by omega
    refine ⟨⟨a - j, by omega⟩, LinearMap.id, fun w => funext fun i => ?_⟩
    rw [Function.update_apply]
    simp only [coderFun, gc, Fin.ext_iff, LinearMap.id_apply, hne, ite_false]
    split_ifs <;> first | rfl | omega

/-- `g ↦ ε^{⊗r} ⊗ f ⊗ 1^{⊗s} (g)`, multilinear. -/
noncomputable def coderML (ε : V →ₗ[R] V) {j m : ℕ} (f : T R V (j + 1) →ₗ[R] V) (r : Fin m) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (m + j) => V) (T R V m) where
  toFun g := PiTensorProduct.tprod R (coderFun ε f r g)
  map_update_add' g a x y := by
    obtain ⟨o, v, hv⟩ := coderFun_update ε f r g a
    simp only [hv, map_add, MultilinearMap.map_update_add]
  map_update_smul' g a c x := by
    obtain ⟨o, v, hv⟩ := coderFun_update ε f r g a
    simp only [hv, map_smul, MultilinearMap.map_update_smul]

/-- **The arity-`m` component of the coderivation extending `f : V^{⊗(j+1)} → V`**:
`Σ_{r+1+s=m} ε^{⊗r} ⊗ f ⊗ 1^{⊗s} : V^{⊗(m+j)} → V^{⊗m}`. It lowers arity by `j`. -/
noncomputable def coder (ε : V →ₗ[R] V) {j : ℕ} (f : T R V (j + 1) →ₗ[R] V) (m : ℕ) :
    T R V (m + j) →ₗ[R] T R V m :=
  ∑ r : Fin m, PiTensorProduct.lift (coderML ε f r)

theorem coder_tprod (ε : V →ₗ[R] V) {j : ℕ} (f : T R V (j + 1) →ₗ[R] V) (m : ℕ)
    (g : Fin (m + j) → V) :
    coder ε f m (PiTensorProduct.tprod R g) =
      ∑ r : Fin m, PiTensorProduct.tprod R (coderFun ε f r g) := by
  simp [coder, coderML]

/-- The identification `V^{⊗a} = V^{⊗b}` for `a = b`. -/
noncomputable def castT {a b : ℕ} (h : a = b) : T R V a →ₗ[R] T R V b :=
  (PiTensorProduct.reindex R (fun _ => V) (finCongr h)).toLinearMap

theorem castT_tprod {a b : ℕ} (h : a = b) (g : Fin a → V) :
    castT h (PiTensorProduct.tprod R g) = PiTensorProduct.tprod R (fun i => g (Fin.cast h.symm i)) := by
  simp [castT, PiTensorProduct.reindex_tprod]

theorem castT_dep (x : ∀ m, T R V m) {a b : ℕ} (h : a = b) : castT h (x a) = x b := by
  subst h
  simp [castT]

/-- **The coderivation of `f` is an odd coderivation of deconcatenation**, componentwise:
`Δ_{p,q} D_f = (D_f ⊗ 1) Δ_{p+j,q} + (ε^{⊗p} ⊗ D_f) Δ_{p,q+j}` on `V^{⊗(p+q+j)}`. -/
theorem coder_deconcat (ε : V →ₗ[R] V) {j : ℕ} (f : T R V (j + 1) →ₗ[R] V) (p q : ℕ) :
    deconcat p q ∘ₗ coder ε f (p + q) =
      TensorProduct.map (coder ε f p) LinearMap.id ∘ₗ deconcat (p + j) q ∘ₗ
          castT (by omega : p + q + j = p + j + q) +
        TensorProduct.map (pw p ε) (coder ε f q) ∘ₗ deconcat p (q + j) ∘ₗ
          castT (by omega : p + q + j = p + (q + j)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
    coder_tprod, castT_tprod, deconcat_tprod, map_sum, TensorProduct.map_tmul,
    LinearMap.id_apply, pw_tprod, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    funext k
    simp only [coderFun, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | (congr 1; ext; simp; omega)
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    · funext i
      simp only [coderFun, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> first | omega | congr 2
    · funext k
      simp only [coderFun, Fin.val_natAdd]
      split_ifs <;> first | omega | (congr 2; done) | (congr 2; ext; simp; done) |
        (congr 1; ext; simp; omega) | (congr 2; ext t; congr 1; ext; simp; omega)

/-- **δ built from a family `ℓ_k : V^{⊗k} → V`**: the component of `ℓ_{j+2}` (weight `ϰ^{j+1}`,
lowering arity by `j + 1`) landing in arity `m` is `coder ε ℓ_{j+2} m`. -/
noncomputable def deltaL (ε : V →ₗ[R] V) (ℓ : ∀ k, T R V k →ₗ[R] V) :
    (ℕ → ∀ m, T R V m) →ₗ[R] (ℕ → ∀ m, T R V m) :=
  deltaK fun j m => coder ε (ℓ (j + 2)) m

/-- The `ϰ`-linear deconcatenation coproduct `Π_n Π_m V^{⊗m} → Π_n Π_{p,q} V^{⊗p} ⊗ V^{⊗q}`. Its
target is the completed tensor product, coefficientwise in `ϰ` and arity. -/
noncomputable def gradedDeconcat :
    (ℕ → ∀ m, T R V m) →ₗ[R] (ℕ → ∀ p q, T R V p ⊗[R] T R V q) where
  toFun x n p q := deconcat p q (x n (p + q))
  map_add' x y := by funext n p q; simp
  map_smul' c x := by funext n p q; simp

/-- `δ ⊗ 1 + ε ⊗ δ` on `Π_n Π_{p,q} V^{⊗p} ⊗ V^{⊗q}`, coefficientwise (a finite sum at each
`(n, p, q)`). -/
noncomputable def gradedOddExt (ε : V →ₗ[R] V) (ℓ : ∀ k, T R V k →ₗ[R] V) :
    (ℕ → ∀ p q, T R V p ⊗[R] T R V q) →ₗ[R] (ℕ → ∀ p q, T R V p ⊗[R] T R V q) where
  toFun y n p q := ∑ j ∈ Finset.range n,
    (TensorProduct.map (coder ε (ℓ (j + 2)) p) LinearMap.id (y (n - (j + 1)) (p + (j + 1)) q) +
      TensorProduct.map (pw p ε) (coder ε (ℓ (j + 2)) q) (y (n - (j + 1)) p (q + (j + 1))))
  map_add' x y := by funext n p q; simp [Finset.sum_add_distrib]; abel
  map_smul' c x := by funext n p q; simp [Finset.smul_sum]

/-- **δ built from the `ℓ_k` is an odd coderivation** of the `ϰ`-graded deconcatenation
coproduct: `Δ δ = (δ ⊗ 1 + ε ⊗ δ) Δ`, coefficientwise. (Card 198's `δ_coder`, for deconcatenation
and with the coproduct valued in the completed tensor product.) -/
theorem deltaL_coder (ε : V →ₗ[R] V) (ℓ : ∀ k, T R V k →ₗ[R] V) :
    gradedDeconcat ∘ₗ deltaL ε ℓ = gradedOddExt ε ℓ ∘ₗ gradedDeconcat := by
  refine LinearMap.ext fun x => funext fun n => funext fun p => funext fun q => ?_
  simp only [LinearMap.comp_apply, gradedDeconcat, gradedOddExt, deltaL, deltaK_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := LinearMap.congr_fun (coder_deconcat ε (ℓ (j + 2)) p q) (x (n - (j + 1)) (p + q + (j + 1)))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, castT_dep] at this
  exact this

/-- δ built from the `ℓ_k` raises the `ϰ`-filtration and is cone-local. -/
theorem deltaL_raises (ε : V →ₗ[R] V) (ℓ : ∀ k, T R V k →ₗ[R] V) :
    RaisesBy (deltaL ε ℓ) 1 ∧ ConeLocal (deltaL ε ℓ) :=
  ⟨deltaK_raises _, deltaK_coneLocal _⟩

end Coder

/-! ### 4. Card 198's nilpotence hypotheses, from `δ = ϰ · δ'` -/

section Kappa

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} {σ : S.Sign}

theorem oddExt_smul {M : Type*} [AddCommGroup M] [Module R M] (ε f : M →ₗ[R] M) (c : R) :
    oddExt ε (c • f) = c • oddExt ε f := by
  simp [oddExt, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_add]

namespace SDR.CoalgNumber

variable (C : SDR.CoalgNumber σ) (P : S.Perturbation)

/-- **Prop A's nilpotence hypothesis holds** when `δ = ϰ • δ'` and `ϰ^n = 0` in the base ring
(the `ϰ`-truncated object): `(H₂ (D_K)₂ (δ)₂)^n = ϰ^n • (H₂ (D_K)₂ (δ')₂)^n = 0`. -/
theorem nil₂_of_smul (c : R) (n : ℕ) (hc : c ^ n = 0) (δ' : A →ₗ[R] A) (hδ : P.δ = c • δ') :
    ∀ y, ∃ k, ((C.H₂ ∘ₗ oddExt σ.εA C.DK ∘ₗ oddExt σ.εA P.δ) ^ k) y = 0 := by
  intro y
  refine ⟨n, ?_⟩
  have h : C.H₂ ∘ₗ oddExt σ.εA C.DK ∘ₗ oddExt σ.εA P.δ =
      c • (C.H₂ ∘ₗ oddExt σ.εA C.DK ∘ₗ oddExt σ.εA δ') := by
    rw [hδ, oddExt_smul, LinearMap.comp_smul, LinearMap.comp_smul]
  rw [h, smul_pow, hc, zero_smul, LinearMap.zero_apply]

/-- **Prop B's nilpotence hypothesis holds** when `δ = ϰ • δ'` and `ϰ^n = 0`. -/
theorem nil_of_smul (c : R) (n : ℕ) (hc : c ^ n = 0) (δ' : A →ₗ[R] A) (hδ : P.δ = c • δ') :
    ∀ x, ∃ k, ((P.δ ∘ₗ C.DK ∘ₗ C.H) ^ k) x = 0 := by
  intro x
  refine ⟨n, ?_⟩
  have h : P.δ ∘ₗ C.DK ∘ₗ C.H = c • (δ' ∘ₗ C.DK ∘ₗ C.H) := by
    rw [hδ, LinearMap.smul_comp]
  rw [h, smul_pow, hc, zero_smul, LinearMap.zero_apply]

/-- If `δ'` is an odd coderivation, so is `ϰ • δ'`. -/
theorem coder_of_smul (c : R) (δ' : A →ₗ[R] A) (hδ : P.δ = c • δ')
    (δ'_coder : ∀ x, C.ΔA (δ' x) = oddExt σ.εA δ' (C.ΔA x)) :
    ∀ x, C.ΔA (P.δ x) = oddExt σ.εA P.δ (C.ΔA x) := by
  intro x
  rw [hδ, oddExt_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, δ'_coder]

/-- **Prop A with no nilpotence hypothesis**, on the `ϰ`-truncated object (`ϰ^n = 0`), for
`δ = ϰ • δ'` with `δ'` an odd coderivation. -/
theorem iδ_coalg_ϰ (c : R) (n : ℕ) (hc : c ^ n = 0) (δ' : A →ₗ[R] A) (hδ : P.δ = c • δ')
    (δ'_coder : ∀ x, C.ΔA (δ' x) = oddExt σ.εA δ' (C.ΔA x)) (b : B) :
    C.ΔA (P.iδ b) = TensorProduct.map P.iδ P.iδ (C.ΔB b) :=
  C.iδ_coalg P (C.coder_of_smul P c δ' hδ δ'_coder) (C.nil₂_of_smul P c n hc δ' hδ) b

/-- **Prop B with no nilpotence hypothesis**, on the `ϰ`-truncated object. -/
theorem pδ_coalg_ϰ (c : R) (n : ℕ) (hc : c ^ n = 0) (δ' : A →ₗ[R] A) (hδ : P.δ = c • δ')
    (δ'_coder : ∀ x, C.ΔA (δ' x) = oddExt σ.εA δ' (C.ΔA x)) (x : A) :
    C.ΔB (P.pδ x) = TensorProduct.map P.pδ P.pδ (C.ΔA x) :=
  C.pδ_coalg P (C.coder_of_smul P c δ' hδ δ'_coder) (C.nil_of_smul P c n hc δ' hδ) x

/-- **Prop C with no nilpotence hypothesis**, on the `ϰ`-truncated object. -/
theorem dBδ_coder_ϰ (c : R) (n : ℕ) (hc : c ^ n = 0) (δ' : A →ₗ[R] A) (hδ : P.δ = c • δ')
    (δ'_coder : ∀ x, C.ΔA (δ' x) = oddExt σ.εA δ' (C.ΔA x)) (b : B) :
    C.ΔB (P.dBδ b) = oddExt σ.εB P.dBδ (C.ΔB b) :=
  C.dBδ_coder P (C.coder_of_smul P c δ' hδ δ'_coder) (C.nil₂_of_smul P c n hc δ' hδ) b

end SDR.CoalgNumber

end Kappa

end SRFormal
