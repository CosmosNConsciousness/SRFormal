/-
# The coproduct on `Sym` and the symmetrized coalgebra-homotopy condition (P2 §6.6, sec:sdr-lift)

P2: "… $\hat S(i)$, $\hat S(p)$, $\hat K$ … form a strong deformation retract of $\hat S(A[1])$
onto $\hat S(B[1])$ …" and "the perturbed data $i_\delta,p_\delta,K_\delta$ it returns are the
$L_\infty$-morphisms of \cite{Cattaneo2026}". Card 191 left open whether P2's symmetrized `K̂`
satisfies the *symmetrized* coalgebra-homotopy condition
`ΔK̂ = ½(K̂ ⊗ 1 + 1 ⊗ K̂ + îp̂ε ⊗ K̂ + K̂ ⊗ îp̂)Δ` on all of `Ŝ(A[1])`.

1. **Block permutations.** `leftPerm q τ = τ ⊕ 1` and `rightPerm p τ = 1 ⊕ τ` on `Fin (p + q)`;
   their Koszul signs are those of `τ` on the block (`kz_leftPerm`, `kz_rightPerm`), and
   deconcatenation intertwines them with `ρ(τ) ⊗ 1` and `1 ⊗ ρ(τ)` (`deconcat_rho_left`,
   `deconcat_rho_right`).
2. **The coproduct on `Sym`.** Deconcatenation maps symmetric tensors into `Sym^p ⊗ Sym^q`
   (`deconcat_symA`), giving `symCoprod p q : Sym^{p+q} → Sym^p ⊗ Sym^q`, the restriction of the
   tensor coalgebra's deconcatenation (`symCoprod_spec`). Under P2's identification of `Sym^m`
   with symmetric tensors (`π_m`, `ι_m`) this is the unshuffle coproduct divided by `C(p+q, p)`
   on the `(p,q)`-component; the conditions below are homogeneous in `Δ`, so the scalar does not
   matter.
3. **The condition.** `SymCoalgHomotopy σ`, componentwise on symmetric tensors, with `K̂` the
   homotopy of `symSDR` (`hatK`, `hatK_coe`). It holds when `K = 0`
   (`symCoalgHomotopy_of_K_eq_zero`).
4. **It fails.** For card 191's SDR over `ℚ` (`u` odd, `v` even, `∂u = v`, `Kv = u`, `B = 0`)
   the `(1,2)`-component on `z₃ = v ⊗ v ⊗ v` gives `1/3` against `1/2` for the coefficient of
   `u ⊗ (v ⊗ v)` (`not_symCoalgHomotopy`): `K̂ z₃ = π₃(u ⊗ v ⊗ v)` (`hatK_z3`), whose
   `u ⊗ v ⊗ v` coefficient is `1/3` (`φ3_sym_w3`), while the right side is `½ u ⊗ (v ⊗ v)`.
   Here `ip = 0`, so `K̂ = (1/m)·(the derivation extension of K)` on `Sym^m` and the condition
   asks `1/m = 1/(2p) = 1/(2q)`.
-/
import SRFormal.HPL.CoalgHomotopy

namespace SRFormal

open LinearMap TensorProduct TensorPow Koszul

universe u

/-! ### 1. Block permutations and deconcatenation -/

namespace TensorPow

variable {R : Type u} [CommRing R]

/-- `τ ⊕ 1` on `Fin (p + q)`: `τ` on the first `p` slots. -/
def leftPerm {p : ℕ} (q : ℕ) (τ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr τ 1)

/-- `1 ⊕ τ` on `Fin (p + q)`: `τ` on the last `q` slots. -/
def rightPerm (p : ℕ) {q : ℕ} (τ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr 1 τ)

variable {p q : ℕ}

@[simp] theorem leftPerm_castAdd (τ : Equiv.Perm (Fin p)) (i : Fin p) :
    leftPerm q τ (Fin.castAdd q i) = Fin.castAdd q (τ i) := by
  simp [leftPerm, Equiv.permCongr_apply]
@[simp] theorem leftPerm_natAdd (τ : Equiv.Perm (Fin p)) (j : Fin q) :
    leftPerm q τ (Fin.natAdd p j) = Fin.natAdd p j := by
  simp [leftPerm, Equiv.permCongr_apply]
@[simp] theorem rightPerm_castAdd (τ : Equiv.Perm (Fin q)) (i : Fin p) :
    rightPerm p τ (Fin.castAdd q i) = Fin.castAdd q i := by
  simp [rightPerm, Equiv.permCongr_apply]
@[simp] theorem rightPerm_natAdd (τ : Equiv.Perm (Fin q)) (j : Fin q) :
    rightPerm p τ (Fin.natAdd p j) = Fin.natAdd p (τ j) := by
  simp [rightPerm, Equiv.permCongr_apply]

@[simp] theorem leftPerm_symm_castAdd (τ : Equiv.Perm (Fin p)) (i : Fin p) :
    (leftPerm q τ).symm (Fin.castAdd q i) = Fin.castAdd q (τ.symm i) := by
  rw [Equiv.symm_apply_eq]; simp
@[simp] theorem leftPerm_symm_natAdd (τ : Equiv.Perm (Fin p)) (j : Fin q) :
    (leftPerm q τ).symm (Fin.natAdd p j) = Fin.natAdd p j := by
  rw [Equiv.symm_apply_eq]; simp
@[simp] theorem rightPerm_symm_castAdd (τ : Equiv.Perm (Fin q)) (i : Fin p) :
    (rightPerm p τ).symm (Fin.castAdd q i) = Fin.castAdd q i := by
  rw [Equiv.symm_apply_eq]; simp
@[simp] theorem rightPerm_symm_natAdd (τ : Equiv.Perm (Fin q)) (j : Fin q) :
    (rightPerm p τ).symm (Fin.natAdd p j) = Fin.natAdd p (τ.symm j) := by
  rw [Equiv.symm_apply_eq]; simp

theorem castAdd_lt_castAdd {i j : Fin p} : Fin.castAdd q i < Fin.castAdd q j ↔ i < j := by
  simp only [Fin.lt_def, Fin.val_castAdd]
theorem natAdd_lt_natAdd {i j : Fin q} : Fin.natAdd p i < Fin.natAdd p j ↔ i < j := by
  simp only [Fin.lt_def, Fin.val_natAdd]; omega
theorem not_natAdd_lt_castAdd (i : Fin p) (j : Fin q) : ¬ Fin.natAdd p j < Fin.castAdd q i := by
  simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
theorem castAdd_lt_natAdd (i : Fin p) (j : Fin q) : Fin.castAdd q i < Fin.natAdd p j := by
  simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega

/-- **The Koszul sign of a block permutation** `τ ⊕ 1` is that of `τ` on the first block. -/
theorem kz_leftPerm (τ : Equiv.Perm (Fin p)) (c : Fin (p + q) → Bool) :
    kz (R := R) (leftPerm q τ) c = kz τ (fun i => c (Fin.castAdd q i)) := by
  unfold kz
  rw [Fin.prod_univ_add]
  have hR : ∀ j : Fin q, (∏ i : Fin (p + q), if i < Fin.natAdd p j then
      sgn (R := R) (c (Fin.natAdd p j) && c i && flipd (leftPerm q τ) (Fin.natAdd p j) i)
      else 1) = 1 := by
    intro j
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with h
    · have : flipd (leftPerm q τ) (Fin.natAdd p j) i = false := by
        unfold flipd
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [not_natAdd_lt_castAdd]
        · simp
      simp [this]
    · rfl
  rw [Finset.prod_congr rfl (fun j _ => hR j), Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_add]
  have hb : (∏ j : Fin q, if Fin.natAdd p j < Fin.castAdd q i then
      sgn (R := R) (c (Fin.castAdd q i) && c (Fin.natAdd p j) &&
        flipd (leftPerm q τ) (Fin.castAdd q i) (Fin.natAdd p j)) else 1) = 1 :=
    Finset.prod_eq_one fun j _ => by simp [not_natAdd_lt_castAdd]
  rw [hb, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [flipd, castAdd_lt_castAdd]

/-- **The Koszul sign of a block permutation** `1 ⊕ τ` is that of `τ` on the second block. -/
theorem kz_rightPerm (τ : Equiv.Perm (Fin q)) (c : Fin (p + q) → Bool) :
    kz (R := R) (rightPerm p τ) c = kz τ (fun j => c (Fin.natAdd p j)) := by
  unfold kz
  rw [Fin.prod_univ_add]
  have hL : ∀ i : Fin p, (∏ j : Fin (p + q), if j < Fin.castAdd q i then
      sgn (R := R) (c (Fin.castAdd q i) && c j && flipd (rightPerm p τ) (Fin.castAdd q i) j)
      else 1) = 1 := by
    intro i
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with h
    · have : flipd (rightPerm p τ) (Fin.castAdd q i) j = false := by
        unfold flipd
        revert h
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · intro _; simp [castAdd_lt_castAdd]
        · intro h; exact absurd h (not_natAdd_lt_castAdd i b)
      simp [this]
    · rfl
  rw [Finset.prod_congr rfl (fun i _ => hL i), Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_add]
  have ha : (∏ i : Fin p, if Fin.castAdd q i < Fin.natAdd p j then
      sgn (R := R) (c (Fin.natAdd p j) && c (Fin.castAdd q i) &&
        flipd (rightPerm p τ) (Fin.natAdd p j) (Fin.castAdd q i)) else 1) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [castAdd_lt_natAdd, flipd, not_natAdd_lt_castAdd]
  rw [ha, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [flipd]

end TensorPow

/-! ### 2. Deconcatenation intertwines the block actions; the coproduct on `Sym` -/

namespace TensorPow

variable {R : Type u} [CommRing R] [Invertible (2 : R)]
variable {M : Type*} [AddCommGroup M] [Module R M] {ε : M →ₗ[R] M} (hε : ∀ x, ε (ε x) = x)
variable {p q : ℕ}

include hε in
/-- **Deconcatenation intertwines `τ ⊕ 1` with `τ ⊗ 1`** (Koszul signs included). -/
theorem deconcat_rho_left (τ : Equiv.Perm (Fin p)) :
    deconcat p q ∘ₗ rho ε hε (leftPerm q τ) =
      TensorProduct.map (rho ε hε τ) LinearMap.id ∘ₗ deconcat p q := by
  refine ext_homog hε fun c g hg => ?_
  simp only [LinearMap.comp_apply, rho_apply]
  rw [rho_homog hg, map_smul, deconcat_tprod, deconcat_tprod, TensorProduct.map_tmul,
    rho_homog (c := fun i => c (Fin.castAdd q i)) (fun l => hg _), kz_leftPerm,
    LinearMap.id_apply, ← TensorProduct.smul_tmul']
  simp

include hε in
/-- **Deconcatenation intertwines `1 ⊕ τ` with `1 ⊗ τ`** (no sign: the first block stays put). -/
theorem deconcat_rho_right (τ : Equiv.Perm (Fin q)) :
    deconcat p q ∘ₗ rho ε hε (rightPerm p τ) =
      TensorProduct.map LinearMap.id (rho ε hε τ) ∘ₗ deconcat p q := by
  refine ext_homog hε fun c g hg => ?_
  simp only [LinearMap.comp_apply, rho_apply]
  rw [rho_homog hg, map_smul, deconcat_tprod, deconcat_tprod, TensorProduct.map_tmul,
    rho_homog (c := fun j => c (Fin.natAdd p j)) (fun l => hg _), kz_rightPerm,
    LinearMap.id_apply, TensorProduct.tmul_smul]
  simp

end TensorPow

section Avg

variable {R : Type u} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem avg_fixed_by (uu : Rˣ) (ρ : G →* Module.End R M) (g : G) (x : M) :
    ρ g (avg uu ρ x) = avg uu ρ x := by
  simp only [avg, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
  congr 1
  simp_rw [← mul_apply_eq_comp, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

theorem rTensor_avg_of_fixed (uu : Rˣ) (hu : (uu : R) = Fintype.card G)
    (ρ : G →* Module.End R M) (y : M ⊗[R] N)
    (hy : ∀ g, TensorProduct.map (ρ g) LinearMap.id y = y) :
    TensorProduct.map (avg uu ρ) LinearMap.id y = y := by
  have e : TensorProduct.map (avg uu ρ) (LinearMap.id : N →ₗ[R] N) =
      LinearMap.rTensorHom N (avg uu ρ) := rfl
  have hy' : ∀ g, LinearMap.rTensorHom N (ρ g) y = y := hy
  rw [e, avg, map_smul, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, hy', Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.inv_mul, one_smul]

theorem lTensor_avg_of_fixed (uu : Rˣ) (hu : (uu : R) = Fintype.card G)
    (ρ : G →* Module.End R N) (y : M ⊗[R] N)
    (hy : ∀ g, TensorProduct.map LinearMap.id (ρ g) y = y) :
    TensorProduct.map LinearMap.id (avg uu ρ) y = y := by
  have e : TensorProduct.map (LinearMap.id : M →ₗ[R] M) (avg uu ρ) =
      LinearMap.lTensorHom M (avg uu ρ) := rfl
  have hy' : ∀ g, LinearMap.lTensorHom M (ρ g) y = y := hy
  rw [e, avg, map_smul, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, hy', Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.inv_mul, one_smul]

end Avg

namespace SDR

variable {R : Type u} [Field R] [CharZero R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign)

/-- **Deconcatenation maps symmetric tensors to `Sym^p ⊗ Sym^q`**: on the image of `π_{p+q}`,
`(π_p ⊗ π_q) ∘ Δ_{p,q} = Δ_{p,q}`. -/
theorem deconcat_symA (p q : ℕ) (x : T R A (p + q)) :
    TensorProduct.map (symA σ p) (symA σ q) (deconcat p q (symA σ (p + q) x)) =
      deconcat p q (symA σ (p + q) x) := by
  have hL : ∀ τ, TensorProduct.map (rhoA σ p τ) LinearMap.id
      (deconcat p q (symA σ (p + q) x)) = deconcat p q (symA σ (p + q) x) := fun τ => by
    have := LinearMap.congr_fun (deconcat_rho_left σ.εA_sq (q := q) τ) (symA σ (p + q) x)
    simp only [LinearMap.comp_apply] at this
    rw [← this, avg_fixed_by]
  have hR : ∀ τ, TensorProduct.map LinearMap.id (rhoA σ q τ)
      (deconcat p q (symA σ (p + q) x)) = deconcat p q (symA σ (p + q) x) := fun τ => by
    have := LinearMap.congr_fun (deconcat_rho_right σ.εA_sq (p := p) τ) (symA σ (p + q) x)
    simp only [LinearMap.comp_apply] at this
    rw [← this, avg_fixed_by]
  have e : TensorProduct.map (symA σ p) (symA σ q) =
      TensorProduct.map (symA σ p) LinearMap.id ∘ₗ TensorProduct.map LinearMap.id (symA σ q) := by
    rw [← TensorProduct.map_comp]; simp
  rw [e, LinearMap.comp_apply, lTensor_avg_of_fixed _ rfl _ _ hR,
    rTensor_avg_of_fixed _ rfl _ _ hL]

/-- **The coproduct on `Sym`**: deconcatenation of symmetric tensors,
`Sym^{p+q}(A[1]) → Sym^p(A[1]) ⊗ Sym^q(A[1])`. -/
noncomputable def symCoprod (p q : ℕ) :
    LinearMap.range (symA σ (p + q)) →ₗ[R]
      LinearMap.range (symA σ p) ⊗[R] LinearMap.range (symA σ q) :=
  TensorProduct.map (symA σ p).rangeRestrict (symA σ q).rangeRestrict ∘ₗ deconcat p q ∘ₗ
    (LinearMap.range (symA σ (p + q))).subtype

/-- It is the restriction of the deconcatenation of the tensor coalgebra. -/
theorem symCoprod_spec (p q : ℕ) (x : LinearMap.range (symA σ (p + q))) :
    TensorProduct.map (LinearMap.range (symA σ p)).subtype (LinearMap.range (symA σ q)).subtype
      (symCoprod σ p q x) = deconcat p q (x : T R A (p + q)) := by
  obtain ⟨_, y, rfl⟩ := x
  have hp : (LinearMap.range (symA σ p)).subtype ∘ₗ (symA σ p).rangeRestrict = symA σ p := rfl
  have hq : (LinearMap.range (symA σ q)).subtype ∘ₗ (symA σ q).rangeRestrict = symA σ q := rfl
  simp only [symCoprod, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp, hp, hq]
  exact deconcat_symA σ p q y

/-! ### 3. The symmetrized coalgebra-homotopy condition -/

/-- `K̂` on tensors, `π_m K_m π_m ∂_m π_m K_m`: the homotopy of `symSDR` (P2's `K̂ = π_m K_m ι_m`
after `K̂ ↦ K̂∂̂K̂`). -/
noncomputable def hatK (m : ℕ) : T R A m →ₗ[R] T R A m :=
  symA σ m ∘ₗ powK σ m ∘ₗ symA σ m ∘ₗ powDA σ m ∘ₗ symA σ m ∘ₗ powK σ m

theorem hatK_coe (m : ℕ) (x : LinearMap.range (symA σ m)) :
    ((symSDR σ m).K x : T R A m) = hatK σ m x := rfl

/-- **The symmetrized coalgebra-homotopy condition** (card 191, "Not settled"):
`ΔK̂ = ½(K̂ ⊗ 1 + 1 ⊗ K̂ + îp̂ε ⊗ K̂ + K̂ ⊗ îp̂)Δ` on symmetric tensors, componentwise, with the
Koszul sign `ε^{⊗p}` on `1 ⊗ K̂`. -/
def SymCoalgHomotopy : Prop :=
  ∀ (p q : ℕ) (x : T R A (p + q)), symA σ (p + q) x = x →
    deconcat p q (hatK σ (p + q) x) = (2 : R)⁻¹ •
      ((TensorProduct.map (hatK σ p) LinearMap.id + TensorProduct.map (pw p σ.εA) (hatK σ q) +
        TensorProduct.map (pw p (S.i ∘ₗ S.p ∘ₗ σ.εA)) (hatK σ q) +
        TensorProduct.map (hatK σ p) (pw q (S.i ∘ₗ S.p)) :
          T R A p ⊗[R] T R A q →ₗ[R] T R A p ⊗[R] T R A q) (deconcat p q x))

omit [CharZero R] in
/-- `Σ_k b^{⊗<k} ⊗ 0 ⊗ 1^{⊗>k} = 0`. -/
theorem kSum_zero (m : ℕ) (b : A →ₗ[R] A) : kSum m b (0 : A →ₗ[R] A) = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, kSum_tprod, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun k _ => tprod_zero_of k (by simp [slot_self])

/-- **Non-vacuity**: the condition holds when `K = 0` (e.g. the identity retract). -/
theorem symCoalgHomotopy_of_K_eq_zero (hK : S.K = 0) : SymCoalgHomotopy σ := by
  have h0 : ∀ m, hatK σ m = 0 := fun m => by
    simp [hatK, powK, hK, kSum_zero]
  intro p q x _
  simp [h0]

end SDR

/-! ### 4. The condition fails on `Sym³` -/

namespace SymCounterexample

open SDR

/-- `z₃ = v ⊗ v ⊗ v`, `w₃ = u ⊗ v ⊗ v`, `t₁ = v` (in `A^{⊗1}`). -/
noncomputable def z3 : T ℚ A 3 := PiTensorProduct.tprod ℚ (fun _ => v)
noncomputable def w3 : T ℚ A 3 := PiTensorProduct.tprod ℚ ![u, v, v]
noncomputable def t1 : T ℚ A 1 := PiTensorProduct.tprod ℚ (fun _ => v)
noncomputable def s1 : T ℚ A 1 := PiTensorProduct.tprod ℚ (fun _ => u)

/-- `K₃ z₃ = w₃`. -/
theorem K3_z3 : SDR.powK σ 3 z3 = w3 := by
  rw [z3, kSum_tprod, Fin.sum_univ_three]
  have h1 : PiTensorProduct.tprod ℚ (fun j => slot (1 : Fin 3) (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K
      LinearMap.id j v) = 0 :=
    tprod_zero_of (0 : Fin 3) (by rw [slot_lt _ _ _ (show (0 : Fin 3) < 1 by decide)]; simp [S])
  have h2 : PiTensorProduct.tprod ℚ (fun j => slot (2 : Fin 3) (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K
      LinearMap.id j v) = 0 :=
    tprod_zero_of (0 : Fin 3) (by rw [slot_lt _ _ _ (show (0 : Fin 3) < 2 by decide)]; simp [S])
  rw [h1, h2, add_zero, add_zero, w3]
  congr 1; funext j; fin_cases j
  · simp [slot_self, σ, S, K_apply, u, v]
  · simp [slot_gt _ _ _ (show (0 : Fin 3) < 1 by decide)]
  · simp [slot_gt _ _ _ (show (0 : Fin 3) < 2 by decide)]

/-- `∂₃ w₃ = z₃`. -/
theorem d3_w3 : SDR.powDA σ 3 w3 = z3 := by
  rw [w3, kSum_tprod, Fin.sum_univ_three]
  have h1 : PiTensorProduct.tprod ℚ (fun j => slot (1 : Fin 3) σ.εA d LinearMap.id j
      (![u, v, v] j)) = 0 :=
    tprod_zero_of (1 : Fin 3) (by rw [slot_self]; simp [d_apply, v])
  have h2 : PiTensorProduct.tprod ℚ (fun j => slot (2 : Fin 3) σ.εA d LinearMap.id j
      (![u, v, v] j)) = 0 :=
    tprod_zero_of (2 : Fin 3) (by rw [slot_self]; simp [d_apply, v])
  rw [h1, h2, add_zero, add_zero, z3]
  congr 1; funext j; fin_cases j
  · simp [slot_self, σ, d_apply, u, v]
  · simp [slot_gt _ _ _ (show (0 : Fin 3) < 1 by decide)]
  · simp [slot_gt _ _ _ (show (0 : Fin 3) < 2 by decide)]

theorem homog_z3 : Homog σ.εA (fun _ => false) (fun _ : Fin 3 => v) := fun l => by
  simp only [σ, ε_apply, v, sgn]; ext j; fin_cases j <;> simp

theorem homog_w3 : Homog σ.εA ![true, false, false] ![u, v, v] := fun l => by
  fin_cases l <;> simp only [σ, ε_apply, u, v, sgn] <;> (ext j; fin_cases j <;> simp)

theorem sym_z3 : SDR.symA σ 3 z3 = z3 :=
  avg_of_fixed _ rfl _ z3 fun τ => by
    rw [rho_apply, z3, rho_homog homog_z3]; simp [kz]

/-- **`K̂ z₃ = π₃ w₃`.** -/
theorem hatK_z3 : hatK σ 3 z3 = SDR.symA σ 3 w3 := by
  have hdsym : SDR.powDA σ 3 (SDR.symA σ 3 w3) = SDR.symA σ 3 (SDR.powDA σ 3 w3) :=
    avg_comm (SDR.factUnit 3) (SDR.rhoA σ 3) (SDR.rhoA σ 3) (SDR.powDA σ 3)
      (SDR.powEquivariant σ 3).dA_ρ w3
  simp only [hatK, LinearMap.comp_apply]
  rw [K3_z3, hdsym, d3_w3, sym_z3, sym_z3, K3_z3]

theorem sym1 (x : T ℚ A 1) : SDR.symA σ 1 x = x :=
  avg_of_fixed _ rfl _ x fun τ => by
    rw [Subsingleton.elim τ 1, map_one]; rfl

/-- **`K̂ v = u` on `Sym¹ = A`.** -/
theorem hatK_t1 : hatK σ 1 t1 = s1 := by
  have hK : SDR.powK σ 1 t1 = s1 := by
    rw [t1, kSum_tprod, Fin.sum_univ_one, s1]
    congr 1; funext j; fin_cases j; simp [slot_self, σ, S, K_apply, u, v]
  have hd : SDR.powDA σ 1 s1 = t1 := by
    rw [s1, kSum_tprod, Fin.sum_univ_one, t1]
    congr 1; funext j; fin_cases j; simp [slot_self, σ, d_apply, u, v]
  simp only [hatK, LinearMap.comp_apply, sym1]
  rw [hK, hd, hK]

/-! Coordinates. -/

/-- `x ↦ x₀` on `A^{⊗1}`. -/
noncomputable def φ1 : T ℚ A 1 →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 1) ℚ).compLinearMap
    (fun _ => LinearMap.proj 0))
/-- `x ⊗ y ↦ x₁ y₁` on `A^{⊗2}`. -/
noncomputable def φ2 : T ℚ A 2 →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    (fun _ => LinearMap.proj 1))
/-- `x ⊗ y ⊗ z ↦ x₀ y₁ z₁` on `A^{⊗3}`: the coefficient of `u ⊗ v ⊗ v`. -/
noncomputable def φ3 : T ℚ A 3 →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap
    (fun j => LinearMap.proj (if j = 0 then 0 else 1)))
/-- `a ⊗ b ↦ φ1 a · φ2 b` on `A^{⊗1} ⊗ A^{⊗2}`: the coefficient of `u ⊗ (v ⊗ v)`. -/
noncomputable def Φ : T ℚ A 1 ⊗[ℚ] T ℚ A 2 →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₂ φ2 ∘ₗ φ1)

theorem φ1_tprod (x : Fin 1 → A) : φ1 (PiTensorProduct.tprod ℚ x) = x 0 0 := by simp [φ1]
theorem φ2_tprod (x : Fin 2 → A) : φ2 (PiTensorProduct.tprod ℚ x) = x 0 1 * x 1 1 := by
  simp [φ2, Fin.prod_univ_two]
theorem φ3_tprod (x : Fin 3 → A) : φ3 (PiTensorProduct.tprod ℚ x) = x 0 0 * x 1 1 * x 2 1 := by
  simp [φ3, Fin.prod_univ_three]
theorem Φ_tmul (a : T ℚ A 1) (b : T ℚ A 2) : Φ (a ⊗ₜ b) = φ1 a * φ2 b := by simp [Φ]

theorem Φ_deconcat (x : T ℚ A 3) : Φ (deconcat 1 2 x) = φ3 x := by
  have : Φ ∘ₗ deconcat 1 2 = φ3 := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, deconcat_tprod, Φ_tmul,
      φ1_tprod, φ2_tprod]
    show _ = φ3 (PiTensorProduct.tprod ℚ (f : Fin 3 → A))
    rw [φ3_tprod, ← mul_assoc]; rfl
  exact LinearMap.congr_fun this x

/-- Only one odd factor: the Koszul sign is `1`. -/
theorem kz_w3 (τ : Equiv.Perm (Fin 3)) : kz (R := ℚ) τ ![true, false, false] = 1 := by
  unfold kz
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs with h
  · fin_cases i <;> fin_cases j <;> simp_all [sgn]
  · rfl

theorem φ3_rho_w3 (τ : Equiv.Perm (Fin 3)) :
    φ3 (SDR.rhoA σ 3 τ w3) = if τ.symm 0 = 0 then 1 else 0 := by
  rw [rho_apply, w3, rho_homog homog_w3, kz_w3, one_smul, φ3_tprod]
  have h01 : τ.symm 0 ≠ τ.symm 1 := τ.symm.injective.ne (by decide)
  have h02 : τ.symm 0 ≠ τ.symm 2 := τ.symm.injective.ne (by decide)
  have h12 : τ.symm 1 ≠ τ.symm 2 := τ.symm.injective.ne (by decide)
  generalize τ.symm 0 = a at *
  generalize τ.symm 1 = b at *
  generalize τ.symm 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [u, v]

theorem card_fix0 :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) => τ.symm 0 = 0)).card = 2 := by decide

/-- **The coefficient of `u ⊗ v ⊗ v` in `π₃ w₃` is `1/3`.** -/
theorem φ3_sym_w3 : φ3 (SDR.symA σ 3 w3) = 1 / 3 := by
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, φ3_rho_w3]
  rw [Finset.sum_boole, card_fix0]
  simp [SDR.factUnit, Fintype.card_perm]
  norm_num

/-- `Δ_{1,2} z₃ = v ⊗ (v ⊗ v)`. -/
theorem deconcat_z3 : deconcat 1 2 z3 = t1 ⊗ₜ z := by
  rw [z3, deconcat_tprod]; rfl

/-- **P2's `K̂` fails the symmetrized coalgebra-homotopy condition** on `Sym³`, at the
`(1,2)`-component on `z₃ = v ⊗ v ⊗ v`: the coefficient of `u ⊗ (v ⊗ v)` is `1/3` on the left
and `1/2` on the right. -/
theorem not_symCoalgHomotopy : ¬ SymCoalgHomotopy σ := by
  intro h
  have h3 := congrArg Φ (h 1 2 z3 sym_z3)
  rw [hatK_z3, Φ_deconcat, φ3_sym_w3, deconcat_z3] at h3
  simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_smul, map_add,
    Φ_tmul, hatK_t1, smul_eq_mul] at h3
  simp [s1, t1, z, φ1_tprod, φ2_tprod, pw_tprod, σ, S, ε_apply, u, v] at h3

end SymCounterexample

end SRFormal
