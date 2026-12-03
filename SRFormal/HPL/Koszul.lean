/-
# The Koszul-signed symmetric group action on tensor powers (P2 §6.6, sec:sdr-lift)

P2: "Since ∂, id and (ip)^{⊗m} commute with the symmetric group action, conjugating by π_m and
ι_m preserves this identity". The action is the sign-twisted one: on homogeneous factors,
`σ · (x₁ ⊗ ⋯ ⊗ x_m) = ε(σ; x) x_{σ⁻¹1} ⊗ ⋯ ⊗ x_{σ⁻¹m}`, with `ε(σ; x)` the product of
`(−1)^{|x_i||x_j|}` over the pairs `i < j` that `σ` inverts. Here the degree is read mod 2 from an
involution `ε = (−1)^deg`, with `2` invertible:

* `par ε b`: the projectors `½(1 ± ε)` onto even and odd elements;
* `kz σ c`: the Koszul sign for parities `c : Fin m → Bool`;
* `kz_mul`: the cocycle identity `kz (στ) c = kz τ c · kz σ (c ∘ τ⁻¹)`;
* `rho ε : Perm (Fin m) →* End (A^{⊗m})`: the action, `reindex σ ∘ Σ_c kz σ c · ⨂ par (c l)`;
* `rho_homog`: on homogeneous pure tensors it is the Koszul rule;
* `kSum_rho`: it commutes with `Σ_k ε^{⊗<k} ⊗ d ⊗ 1^{⊗>k}` for any `d` anticommuting with `ε`
  (in particular `∂_m`);
* `pw_rho`: it commutes with `f^{⊗m}` for `f` commuting with the involutions (`i`, `p`).
-/
import SRFormal.HPL.TensorPow

namespace SRFormal

open LinearMap TensorPow

universe u

variable {R : Type u} [CommRing R]

namespace Koszul

/-! ### Signs -/

/-- `(−1)^b`. -/
def sgn (b : Bool) : R := if b then -1 else 1

@[simp] theorem sgn_false : sgn (R := R) false = 1 := rfl
@[simp] theorem sgn_true : sgn (R := R) true = -1 := rfl

theorem sgn_xor (x y : Bool) : sgn (R := R) (xor x y) = sgn x * sgn y := by
  cases x <;> cases y <;> simp [sgn]

theorem sgn_not (x : Bool) : sgn (R := R) (!x) = -sgn x := by cases x <;> simp [sgn]

theorem sgn_mul_self (x : Bool) : sgn (R := R) x * sgn x = 1 := by cases x <;> simp [sgn]

variable {m : ℕ}

/-- Whether `σ` inverts the pair `i, j`. -/
def flipd (σ : Equiv.Perm (Fin m)) (i j : Fin m) : Bool := xor (decide (i < j)) (decide (σ i < σ j))

theorem flipd_symm (σ : Equiv.Perm (Fin m)) (i j : Fin m) : flipd σ i j = flipd σ j i := by
  unfold flipd
  rcases lt_trichotomy i j with h | h | h
  · have h' : σ i ≠ σ j := σ.injective.ne h.ne
    rcases lt_or_gt_of_ne h' with h'' | h'' <;>
      simp [h, h.not_gt, h'', h''.not_gt]
  · subst h; simp
  · have h' : σ i ≠ σ j := σ.injective.ne h.ne'
    rcases lt_or_gt_of_ne h' with h'' | h'' <;>
      simp [h, h.not_gt, h'', h''.not_gt]

@[simp] theorem flipd_self (σ : Equiv.Perm (Fin m)) (i : Fin m) : flipd σ i i = false := by
  simp [flipd]

theorem flipd_mul (σ τ : Equiv.Perm (Fin m)) (i j : Fin m) :
    flipd (σ * τ) i j = xor (flipd τ i j) (flipd σ (τ i) (τ j)) := by
  have key : ∀ a b c : Bool, xor a c = xor (xor a b) (xor b c) := by decide
  exact key _ _ _

/-- **The Koszul sign** of `σ` on factors of parities `c`: `(−1)` to the number of pairs `j < i`
of odd factors that `σ` inverts. -/
def kz (σ : Equiv.Perm (Fin m)) (c : Fin m → Bool) : R :=
  ∏ i, ∏ j, if j < i then sgn (c i && c j && flipd σ i j) else 1

/-- Splitting a double product into the pairs below the diagonal, symmetrized, and the diagonal. -/
theorem prod_pairs (F : Fin m → Fin m → R) :
    ∏ i, ∏ j, F i j = (∏ i, ∏ j, if j < i then F i j * F j i else 1) * ∏ i, F i i := by
  have hpt : ∀ i j, F i j = (if j < i then F i j else 1) * (if i < j then F i j else 1) *
      (if i = j then F i j else 1) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst h; simp
    · simp [h, h.ne', h.not_gt]
  have hsw : (∏ i, ∏ j, if i < j then F i j else 1) = ∏ i, ∏ j, if j < i then F j i else 1 :=
    Finset.prod_comm
  calc ∏ i, ∏ j, F i j
      = (∏ i, ∏ j, if j < i then F i j else 1) * (∏ i, ∏ j, if i < j then F i j else 1) *
          ∏ i, ∏ j, if i = j then F i j else 1 := by
        simp_rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ =>
          Finset.prod_congr rfl fun j _ => hpt i j
    _ = _ := by
        rw [hsw]
        simp_rw [Finset.prod_ite_eq, Finset.mem_univ, ite_true]
        congr 1
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> simp

/-- For `Q` symmetric, the product over pairs does not depend on the order used
to pick one element of each pair. -/
theorem prod_pairs_perm (τ : Equiv.Perm (Fin m)) (Q : Fin m → Fin m → R)
    (hQ : ∀ i j, Q i j = Q j i) :
    (∏ i, ∏ j, if τ j < τ i then Q i j else 1) = ∏ i, ∏ j, if j < i then Q i j else 1 := by
  rw [prod_pairs (fun i j => if τ j < τ i then Q i j else 1),
    prod_pairs (fun i j => if j < i then Q i j else 1)]
  simp only [lt_irrefl, ite_false, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j < i
  · simp only [h, h.not_gt, ite_true, ite_false, mul_one]
    rcases lt_or_gt_of_ne (τ.injective.ne (ne_of_lt h)) with h' | h'
    · simp [h', h'.not_gt]
    · simp [h', h'.not_gt, hQ j i]
  · simp [h]

/-- **The cocycle identity** `kz (στ) c = kz τ c · kz σ (c ∘ τ⁻¹)`. -/
theorem kz_mul (σ τ : Equiv.Perm (Fin m)) (c : Fin m → Bool) :
    kz (R := R) (σ * τ) c = kz τ c * kz σ (fun l => c (τ.symm l)) := by
  have h2 : kz σ (fun l => c (τ.symm l)) =
      ∏ i, ∏ j, if j < i then sgn (R := R) (c i && c j && flipd σ (τ i) (τ j)) else 1 := by
    unfold kz
    rw [← Equiv.prod_comp τ]
    simp_rw [← Equiv.prod_comp τ (fun j => if j < τ _ then _ else _)]
    simp only [Equiv.symm_apply_apply]
    exact prod_pairs_perm τ (fun i j => sgn (R := R) (c i && c j && flipd σ (τ i) (τ j)))
      (fun i j => by rw [flipd_symm, Bool.and_comm (c i)])
  rw [h2, kz, kz, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [flipd_mul, ← sgn_xor]; congr 1; cases c i <;> cases c j <;> rfl
  · simp

theorem flipd_one (i j : Fin m) : flipd 1 i j = false := by
  unfold flipd; simp only [Equiv.Perm.one_apply]; exact Bool.xor_self _

@[simp] theorem kz_one (c : Fin m → Bool) : kz (1 : Equiv.Perm (Fin m)) c = (1 : R) := by
  simp [kz, flipd_one]

/-- `(∏_{j<k} sgn c_j) · kz σ (c with c_k flipped) = kz σ c · ∏_{σ j < σ k} sgn c_j`: the sign
rule for moving an odd operator past the factors, before and after permuting. -/
theorem kz_flip (σ : Equiv.Perm (Fin m)) (c : Fin m → Bool) (k : Fin m) :
    kz (R := R) σ (Function.update c k (!c k)) =
      kz σ c * ∏ j, sgn (R := R) (c j && flipd σ j k) := by
  set W : Fin m → Fin m → R := fun i j => if i = k then sgn (c j && flipd σ i j)
    else if j = k then sgn (c i && flipd σ i j) else 1 with hW
  have hpt : ∀ i j, j < i → sgn (R := R) (Function.update c k (!c k) i &&
      Function.update c k (!c k) j && flipd σ i j) = sgn (c i && c j && flipd σ i j) * W i j := by
    intro i j hji
    by_cases hi : i = k
    · subst hi
      have hj : j ≠ i := ne_of_lt hji
      simp only [Function.update_self, Function.update_of_ne hj, hW, ite_true]
      cases c i <;> cases c j <;> cases flipd σ i j <;> simp [sgn]
    · by_cases hj : j = k
      · subst hj
        simp only [Function.update_self, Function.update_of_ne hi, hW, hi, ite_true, ite_false]
        cases c i <;> cases c j <;> cases flipd σ i j <;> simp [sgn]
      · simp [Function.update_of_ne hi, Function.update_of_ne hj, hW, hi, hj]
  have h1 : kz (R := R) σ (Function.update c k (!c k)) =
      kz σ c * ∏ i, ∏ j, if j < i then W i j else 1 := by
    unfold kz
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · exact hpt i j h
    · simp
  rw [h1]
  congr 1
  set Q : Fin m → R := fun i => if k < i then sgn (c i && flipd σ i k) else 1 with hQ
  have hrow : ∀ i, (∏ j, if j < i then W i j else 1) =
      (if i = k then ∏ j, if j < k then sgn (R := R) (c j && flipd σ k j) else 1 else 1) * Q i := by
    intro i
    by_cases hi : i = k
    · subst hi; simp [hW, hQ]
    · have : ∀ j, (if j < i then W i j else 1) =
          if j = k then (if k < i then sgn (R := R) (c i && flipd σ i k) else 1) else 1 := by
        intro j
        by_cases hj : j = k
        · subst hj; by_cases h : j < i <;> simp [hW, hi, h]
        · simp [hW, hi, hj]
      simp only [this, Finset.prod_ite_eq', Finset.mem_univ, ite_true, hi, ite_false, one_mul, hQ]
  simp_rw [hrow, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [hQ]
  rcases lt_trichotomy j k with h | h | h
  · simp [h, h.not_gt, flipd_symm σ k j]
  · subst h; simp
  · simp [h, h.not_gt]

/-- The scalar identity behind `kSum_rho`. -/
theorem kz_flip_shift (σ : Equiv.Perm (Fin m)) (c : Fin m → Bool) (k : Fin m) :
    (∏ j, if j < k then sgn (R := R) (c j) else 1) * kz σ (Function.update c k (!c k)) =
      kz σ c * ∏ j, if σ j < σ k then sgn (R := R) (c j) else 1 := by
  rw [kz_flip, mul_left_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h1 : j < k <;> by_cases h2 : σ j < σ k <;>
    simp [flipd, h1, h2] <;> cases c j <;> simp [sgn]

/-! ### The action -/

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [Invertible (2 : R)]

/-- The projectors `½(1 + (−1)^b ε)` (even part for `b = false`, odd part for `b = true`). -/
noncomputable def par (ε : M →ₗ[R] M) (b : Bool) : M →ₗ[R] M :=
  (⅟2 : R) • (LinearMap.id + sgn (R := R) b • ε)

theorem par_apply (ε : M →ₗ[R] M) (b : Bool) (x : M) :
    par ε b x = (⅟2 : R) • (x + sgn (R := R) b • ε x) := rfl

theorem par_add (ε : M →ₗ[R] M) (x : M) : par ε false x + par ε true x = x := by
  simp only [par_apply, sgn_false, sgn_true, one_smul, neg_smul, one_smul, ← smul_add]
  rw [show x + ε x + (x + -ε x) = (2 : R) • x by rw [two_smul]; abel, smul_smul, invOf_mul_self,
    one_smul]

/-- An eigenvector of `ε` with eigenvalue `(−1)^c` is fixed by `par c` and killed by the other. -/
theorem par_of_eig {ε : M →ₗ[R] M} {c : Bool} {y : M} (h : ε y = sgn (R := R) c • y) (b : Bool) :
    par ε b y = if b = c then y else 0 := by
  rw [par_apply, h, smul_smul]
  cases b <;> cases c <;> simp [sgn] <;>
    rw [← two_smul R y, smul_smul, invOf_mul_self, one_smul]

theorem eig_par {ε : M →ₗ[R] M} (hε : ∀ x, ε (ε x) = x) (b : Bool) (x : M) :
    ε (par ε b x) = sgn (R := R) b • par ε b x := by
  simp only [par_apply, map_smul, map_add, hε, smul_add, smul_smul]
  cases b <;> simp [sgn, add_comm]

/-- Homogeneous families: every factor is an eigenvector of `ε`. -/
def Homog (ε : M →ₗ[R] M) (c : Fin m → Bool) (g : Fin m → M) : Prop :=
  ∀ l, ε (g l) = sgn (R := R) (c l) • g l

/-- Every pure tensor is a sum of homogeneous ones. -/
theorem tprod_decomp (ε : M →ₗ[R] M) (f : Fin m → M) :
    PiTensorProduct.tprod R f =
      ∑ c : Fin m → Bool, PiTensorProduct.tprod R (fun l => par ε (c l) (f l)) := by
  classical
  have : f = fun l => ∑ b : Bool, par ε b (f l) := by
    funext l; rw [Fintype.sum_bool, add_comm, par_add]
  conv_lhs => rw [this]
  exact MultilinearMap.map_sum _ _

/-- Linear maps out of `M^{⊗m}` agreeing on homogeneous pure tensors agree. -/
theorem ext_homog {X : Type*} [AddCommGroup X] [Module R X] {ε : M →ₗ[R] M}
    (hε : ∀ x, ε (ε x) = x) {φ ψ : T R M m →ₗ[R] X}
    (h : ∀ c g, Homog ε c g → φ (PiTensorProduct.tprod R g) = ψ (PiTensorProduct.tprod R g)) :
    φ = ψ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [tprod_decomp ε f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => h c _ fun l => eig_par hε (c l) (f l)

/-- `σ ↦ reindex σ ∘ Σ_c kz (R := R) σ c · ⨂_l par (c l)`. -/
noncomputable def rhoMap (ε : M →ₗ[R] M) (σ : Equiv.Perm (Fin m)) : T R M m →ₗ[R] T R M m :=
  (PiTensorProduct.reindex R (fun _ : Fin m => M) σ).toLinearMap ∘ₗ
    ∑ c : Fin m → Bool, kz (R := R) σ c • PiTensorProduct.map (fun l => par ε (c l))

theorem rhoMap_tprod (ε : M →ₗ[R] M) (σ : Equiv.Perm (Fin m)) (f : Fin m → M) :
    rhoMap ε σ (PiTensorProduct.tprod R f) = ∑ c : Fin m → Bool,
      kz (R := R) σ c • PiTensorProduct.tprod R (fun l => par ε (c (σ.symm l)) (f (σ.symm l))) := by
  simp [rhoMap, LinearMap.sum_apply, map_sum, PiTensorProduct.map_tprod,
    PiTensorProduct.reindex_tprod]

/-- **The Koszul rule** on homogeneous pure tensors. -/
theorem rho_homog {ε : M →ₗ[R] M} {c : Fin m → Bool} {g : Fin m → M} (hg : Homog ε c g)
    (σ : Equiv.Perm (Fin m)) :
    rhoMap ε σ (PiTensorProduct.tprod R g) = kz (R := R) σ c • PiTensorProduct.tprod R (fun l => g (σ.symm l)) := by
  classical
  rw [rhoMap_tprod, Finset.sum_eq_single c]
  · congr 2; funext l; rw [par_of_eig (hg _)]; simp
  · intro a _ ha
    obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
    rw [tprod_zero_of (σ l) (by simp [par_of_eig (hg l), hl]), smul_zero]
  · simp

theorem Homog.comp {ε : M →ₗ[R] M} {c : Fin m → Bool} {g : Fin m → M} (hg : Homog ε c g)
    (τ : Equiv.Perm (Fin m)) : Homog ε (fun l => c (τ.symm l)) (fun l => g (τ.symm l)) :=
  fun l => hg _

/-- **The Koszul-signed action** of `S_m` on `M^{⊗m}`, a group homomorphism. -/
noncomputable def rho (ε : M →ₗ[R] M) (hε : ∀ x, ε (ε x) = x) :
    Equiv.Perm (Fin m) →* Module.End R (T R M m) where
  toFun := rhoMap ε
  map_one' := ext_homog hε fun c g hg => by
    rw [rho_homog hg, kz_one, one_smul]; rfl
  map_mul' σ τ := ext_homog hε fun c g hg => by
    show rhoMap ε (σ * τ) (PiTensorProduct.tprod R g) =
      rhoMap ε σ (rhoMap ε τ (PiTensorProduct.tprod R g))
    rw [rho_homog hg (σ * τ), rho_homog hg τ, map_smul, rho_homog (hg.comp τ) σ, smul_smul, kz_mul]
    rfl

theorem rho_apply (ε : M →ₗ[R] M) (hε : ∀ x, ε (ε x) = x) (σ : Equiv.Perm (Fin m)) :
    rho ε hε σ = rhoMap ε σ := rfl

/-- `Σ_k ε^{⊗<k} ⊗ d ⊗ 1^{⊗>k}` on a homogeneous pure tensor. -/
theorem kSum_homog {ε d : M →ₗ[R] M} {c : Fin m → Bool} {g : Fin m → M} (hg : Homog ε c g) :
    kSum m ε d (PiTensorProduct.tprod R g) = ∑ k, (∏ j, if j < k then sgn (R := R) (c j) else 1) •
      PiTensorProduct.tprod R (Function.update g k (d (g k))) := by
  classical
  rw [kSum_tprod]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := MultilinearMap.map_smul_univ (PiTensorProduct.tprod R)
    (fun j => if j < k then sgn (R := R) (c j) else 1) (Function.update g k (d (g k)))
  simp only [RingHom.id_apply] at hs
  rw [← hs]
  congr 1; funext j
  rcases lt_trichotomy j k with h | h | h
  · simp [slot_lt _ _ _ h, h, Function.update_of_ne h.ne, hg j]
  · subst h; simp [slot_self]
  · simp [slot_gt _ _ _ h, h.not_gt, Function.update_of_ne h.ne']

omit [Invertible (2 : R)] in
theorem Homog.update {ε d : M →ₗ[R] M} (hd : ∀ x, ε (d x) = -d (ε x)) {c : Fin m → Bool}
    {g : Fin m → M} (hg : Homog ε c g) (k : Fin m) :
    Homog ε (Function.update c k (!c k)) (Function.update g k (d (g k))) := by
  classical
  intro l
  by_cases hl : l = k
  · subst hl; simp [hd, hg l, sgn_not]
  · simp [Function.update_of_ne hl, hg l]

/-- **The action commutes with the Koszul-signed differential** `Σ_k ε^{⊗<k} ⊗ d ⊗ 1^{⊗>k}`, for
any `d` anticommuting with `ε`. -/
theorem kSum_rho {ε d : M →ₗ[R] M} (hε : ∀ x, ε (ε x) = x) (hd : ∀ x, ε (d x) = -d (ε x))
    (σ : Equiv.Perm (Fin m)) :
    kSum m ε d ∘ₗ rho ε hε σ = rho ε hε σ ∘ₗ kSum m ε d := by
  classical
  refine ext_homog hε fun c g hg => ?_
  simp only [LinearMap.comp_apply, rho_apply]
  rw [rho_homog hg, map_smul, kSum_homog (hg.comp σ), kSum_homog hg, map_sum]
  simp_rw [map_smul, rho_homog (hg.update hd _), smul_smul, Finset.smul_sum, smul_smul]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · rw [kz_flip_shift, ← Equiv.prod_comp σ]
    simp
  · congr 1; funext l
    by_cases hl : l = σ k
    · subst hl; simp
    · have : σ.symm l ≠ k := fun h => hl (by rw [← h]; simp)
      simp [Function.update_of_ne hl, Function.update_of_ne this]

/-- **The action commutes with `f^{⊗m}`** for `f` intertwining the involutions (`i`, `p`). -/
theorem pw_rho {εM : M →ₗ[R] M} {εN : N →ₗ[R] N} (hεM : ∀ x, εM (εM x) = x)
    (hεN : ∀ x, εN (εN x) = x) (f : M →ₗ[R] N) (hf : ∀ x, f (εM x) = εN (f x))
    (σ : Equiv.Perm (Fin m)) :
    pw m f ∘ₗ rho εM hεM σ = rho εN hεN σ ∘ₗ pw m f := by
  refine ext_homog hεM fun c g hg => ?_
  have hfg : Homog εN c (fun l => f (g l)) := fun l => by rw [← hf, hg l, map_smul]
  simp only [LinearMap.comp_apply, rho_apply, rho_homog hg, map_smul, pw_tprod,
    rho_homog hfg]

end Koszul

end SRFormal
