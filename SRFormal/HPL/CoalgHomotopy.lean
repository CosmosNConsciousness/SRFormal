/-
# Coderivations, coalgebra homotopies and the replacement `K ↦ K∂K` (P2 §6.6, sec:sdr-lift)

P2: "The replacement $\hat K\mapsto\hat K\partial\hat K$ preserves these identities and yields
$\hat K^{2}=0$." and "An $L_\infty$-structure on $A$ … is exactly a degree $+1$ coderivation $D$ of
$\hat S(A[1])$ with $D^{2}=0$ … with $\partial_{A}$ the coderivation extending
$\ell_{1}=Q_{\mathrm{free}}$".

1. **The tensor coalgebra.** `deconcat p q : A^{⊗(p+q)} → A^{⊗p} ⊗ A^{⊗q}` (deconcatenation).
   `kSum_deconcat`: `Σ_k b^{⊗<k} ⊗ c ⊗ 1^{⊗>k}` satisfies
   `Δ ∘ kSum = (kSum ⊗ 1 + b^{⊗p} ⊗ kSum) ∘ Δ`. With `(b, c) = (ε, ∂)` this says `∂_m` is the
   coderivation extending `∂` (`powDA_coder`); with `(b, c) = (ipε, K)` that the tensor-trick
   homotopy `K_m` is a coalgebra homotopy (`powK_coalg`).
2. **The replacement `K ↦ K∂K`, in general.** `KdK_eq`: `K∂K = K − K²∂` (no `K² = 0`), so the
   replacement changes nothing when `K² = 0`. `KdK_defect`: if `∂` is a coderivation of a
   coproduct `Δ` and `K` a coalgebra homotopy, then
   `Δ(K∂K) = (K∂K ⊗ 1 + ipε ⊗ K∂K)Δ − (K²ε ⊗ ∂ + ip∂ ⊗ K²)Δ`: `K∂K` is again a coalgebra homotopy
   exactly when the last term vanishes.
3. **P2's symmetrized `K̂` is not a coalgebra homotopy.** `sym2_not_coalgebra_homotopy`: for an
   SDR over `ℚ` of dimension 2 (with `K² = 0`, so no replacement), `K̂ = π₂ K₂ ι₂` on `Sym²`
   differs from `K₂` on a symmetric tensor. The `(1,1)`-component of the identity
   `ΔK̂ = (K̂ ⊗ 1 + îp̂ε ⊗ K̂)Δ` on `Sym²` (where `Δ_{1,1}` is the inclusion into `A ⊗ A`) is
   `π₂ K₂ z = K₂ z`, so it fails.
-/
import SRFormal.HPL.SymHat

namespace SRFormal

open LinearMap TensorProduct TensorPow Koszul

universe u

variable {R : Type u} [CommRing R]

/-! ### 1. Deconcatenation -/

namespace TensorPow

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **Deconcatenation** `A^{⊗(p+q)} → A^{⊗p} ⊗ A^{⊗q}`. -/
noncomputable def deconcat (p q : ℕ) : T R M (p + q) →ₗ[R] T R M p ⊗[R] T R M q :=
  (PiTensorProduct.tmulEquiv R M).symm.toLinearMap ∘ₗ
    (PiTensorProduct.reindex R (fun _ : Fin (p + q) => M) finSumFinEquiv.symm).toLinearMap

theorem deconcat_tprod (p q : ℕ) (f : Fin (p + q) → M) :
    deconcat p q (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (fun i => f (Fin.castAdd q i)) ⊗ₜ
        PiTensorProduct.tprod R (fun j => f (Fin.natAdd p j)) := by
  simp [deconcat, PiTensorProduct.reindex_tprod]

theorem slot_castAdd_castAdd {p q : ℕ} (k i : Fin p) (b c a : M →ₗ[R] M) :
    slot (Fin.castAdd q k) b c a (Fin.castAdd q i) = slot k b c a i := by
  simp only [slot, Fin.lt_def, Fin.ext_iff, Fin.val_castAdd]

theorem slot_castAdd_natAdd {p q : ℕ} (k : Fin p) (j : Fin q) (b c a : M →ₗ[R] M) :
    slot (Fin.castAdd q k) b c a (Fin.natAdd p j) = a := by
  simp only [slot, Fin.lt_def, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  have := k.isLt
  split_ifs <;> first | rfl | omega

theorem slot_natAdd_castAdd {p q : ℕ} (k : Fin q) (i : Fin p) (b c a : M →ₗ[R] M) :
    slot (Fin.natAdd p k) b c a (Fin.castAdd q i) = b := by
  simp only [slot, Fin.lt_def, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  have := i.isLt
  split_ifs <;> first | rfl | omega

theorem slot_natAdd_natAdd {p q : ℕ} (k j : Fin q) (b c a : M →ₗ[R] M) :
    slot (Fin.natAdd p k) b c a (Fin.natAdd p j) = slot k b c a j := by
  simp only [slot, Fin.lt_def, Fin.ext_iff, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

/-- **`kSum` and deconcatenation**: `Δ ∘ kSum = (kSum ⊗ 1 + b^{⊗p} ⊗ kSum) ∘ Δ`. -/
theorem kSum_deconcat (p q : ℕ) (b c : M →ₗ[R] M) :
    deconcat p q ∘ₗ kSum (p + q) b c =
      (TensorProduct.map (kSum p b c) LinearMap.id + TensorProduct.map (pw p b) (kSum q b c)) ∘ₗ
        deconcat p q := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, kSum_tprod, map_sum,
    deconcat_tprod, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, pw_tprod,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [slot_castAdd_castAdd, slot_castAdd_natAdd, LinearMap.id_apply]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [slot_natAdd_castAdd, slot_natAdd_natAdd]

end TensorPow

namespace SDR

variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign) [Invertible (2 : R)]

omit [Invertible (2 : R)] in
/-- **`∂_m` is a coderivation** of the tensor coalgebra (the coderivation extending `∂ = ℓ₁`). -/
theorem powDA_coder (p q : ℕ) :
    deconcat p q ∘ₗ powDA σ (p + q) =
      (TensorProduct.map (powDA σ p) LinearMap.id + TensorProduct.map (pw p σ.εA) (powDA σ q)) ∘ₗ
        deconcat p q :=
  kSum_deconcat p q _ _

omit [Invertible (2 : R)] in
/-- **The tensor-trick homotopy is a coalgebra homotopy** on the tensor coalgebra:
`Δ K = (K ⊗ 1 + (ipε)^{⊗p} ⊗ K) Δ`. -/
theorem powK_coalg (p q : ℕ) :
    deconcat p q ∘ₗ powK σ (p + q) =
      (TensorProduct.map (powK σ p) LinearMap.id +
        TensorProduct.map (pw p (S.i ∘ₗ S.p ∘ₗ σ.εA)) (powK σ q)) ∘ₗ deconcat p q :=
  kSum_deconcat p q _ _

end SDR

/-! ### 2. The replacement `K ↦ K∂K` -/

section Replacement

variable {C B : Type*} [AddCommGroup C] [Module R C] [AddCommGroup B] [Module R B]
variable (dC : C →ₗ[R] C) (dB : B →ₗ[R] B) (i : B →ₗ[R] C) (p : C →ₗ[R] B) (K : C →ₗ[R] C)
  (εC : C →ₗ[R] C) (εB : B →ₗ[R] B)

/-- `K∂K = K − K²∂`, from (SDR2) and `K i = 0` alone. -/
theorem KdK_eq (homotopy : ∀ x, x - i (p x) = dC (K x) + K (dC x)) (K_i : ∀ b, K (i b) = 0)
    (x : C) : K (dC (K x)) = K x - K (K (dC x)) := by
  have h := congrArg K (homotopy x)
  rw [map_sub, K_i, sub_zero, map_add] at h
  rw [eq_sub_iff_add_eq]; exact h.symm

/-- **The coalgebra-homotopy defect of `K∂K`.** If `∂` is a coderivation of `Δ` and `K` a
coalgebra homotopy, `Δ(K∂K) = (K∂K ⊗ 1 + ipε ⊗ K∂K)Δ − (K²ε ⊗ ∂ + ip∂ ⊗ K²)Δ`. No `K² = 0`. -/
theorem KdK_defect (Δ : C →ₗ[R] C ⊗[R] C)
    (hεεC : ∀ x, εC (εC x) = x) (hεεB : ∀ b, εB (εB b) = b) (hεdC : ∀ x, εC (dC x) = -dC (εC x))
    (hεdB : ∀ b, εB (dB b) = -dB (εB b)) (hεK : ∀ x, εC (K x) = -K (εC x))
    (hεi : ∀ b, εC (i b) = i (εB b)) (hεp : ∀ x, εB (p x) = p (εC x))
    (i_chain : ∀ b, dC (i b) = i (dB b)) (p_chain : ∀ x, dB (p x) = p (dC x))
    (p_i : ∀ b, p (i b) = b) (K_i : ∀ b, K (i b) = 0) (p_K : ∀ x, p (K x) = 0)
    (coder : Δ ∘ₗ dC = (TensorProduct.map dC LinearMap.id + TensorProduct.map εC dC) ∘ₗ Δ)
    (coalg : Δ ∘ₗ K = (TensorProduct.map K LinearMap.id + TensorProduct.map (i ∘ₗ p ∘ₗ εC) K) ∘ₗ Δ) :
    Δ ∘ₗ (K ∘ₗ dC ∘ₗ K) =
      (TensorProduct.map (K ∘ₗ dC ∘ₗ K) LinearMap.id +
          TensorProduct.map (i ∘ₗ p ∘ₗ εC) (K ∘ₗ dC ∘ₗ K)) ∘ₗ Δ -
        (TensorProduct.map (K ∘ₗ K ∘ₗ εC) dC + TensorProduct.map (i ∘ₗ p ∘ₗ dC) (K ∘ₗ K)) ∘ₗ Δ := by
  have pdK : ∀ x, p (dC (K x)) = 0 := fun x => by rw [← p_chain, p_K, map_zero]
  have hL : Δ ∘ₗ (K ∘ₗ dC ∘ₗ K) =
      ((TensorProduct.map K LinearMap.id + TensorProduct.map (i ∘ₗ p ∘ₗ εC) K) ∘ₗ
        (TensorProduct.map dC LinearMap.id + TensorProduct.map εC dC) ∘ₗ
        (TensorProduct.map K LinearMap.id + TensorProduct.map (i ∘ₗ p ∘ₗ εC) K)) ∘ₗ Δ := by
    have hc1 := fun y => LinearMap.congr_fun coalg y
    have hc2 := fun y => LinearMap.congr_fun coder y
    simp only [LinearMap.comp_apply] at hc1 hc2
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply]
    rw [hc1, hc2, hc1]
  rw [hL, ← LinearMap.sub_comp]
  congr 1
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add, map_neg, TensorProduct.neg_tmul, hεK,
    hεi, hεp, i_chain, p_i, K_i, p_K, pdK, map_zero, TensorProduct.zero_tmul, hεεB, hεεC,
    p_chain, hεdC]
  abel

end Replacement

/-! ### 3. P2's symmetrized `K̂` is not a coalgebra homotopy -/

namespace SymCounterexample

/-- `A = ℚ²` with basis `u` (odd) and `v` (even); `∂u = v`, `Kv = u`; it retracts onto `B = 0`. -/
abbrev A := Fin 2 → ℚ
abbrev B := Fin 0 → ℚ

def u : A := ![1, 0]
def v : A := ![0, 1]

/-- `∂ u = v`. -/
noncomputable def d : A →ₗ[ℚ] A := Matrix.toLin' !![0, 0; 1, 0]
/-- `K v = u`. -/
noncomputable def K : A →ₗ[ℚ] A := Matrix.toLin' !![0, 1; 0, 0]
/-- `ε = (−1)^deg`: `ε u = −u`, `ε v = v`. -/
noncomputable def ε : A →ₗ[ℚ] A := Matrix.toLin' !![-1, 0; 0, 1]

theorem d_apply (x : A) : d x = ![0, x 0] := by
  ext j; fin_cases j <;> simp [d, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem K_apply (x : A) : K x = ![x 1, 0] := by
  ext j; fin_cases j <;> simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem ε_apply (x : A) : ε x = ![-x 0, x 1] := by
  ext j; fin_cases j <;> simp [ε, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem vec_ext {x y : A} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext j; fin_cases j <;> assumption

/-- The SDR of `A` onto `0` (with `K² = 0`). -/
noncomputable def S : SDR d (0 : B →ₗ[ℚ] B) where
  i := 0
  p := 0
  K := K
  dA_sq := LinearMap.ext fun x => vec_ext (by simp [d_apply]) (by simp [d_apply])
  dB_sq := by simp
  i_chain := by simp
  p_chain := by simp
  p_i := LinearMap.ext fun b => Subsingleton.elim _ _
  homotopy := LinearMap.ext fun x => vec_ext (by simp [d_apply, K_apply]) (by simp [d_apply, K_apply])
  K_i := by simp
  p_K := by simp
  K_K := LinearMap.ext fun x => vec_ext (by simp [K_apply]) (by simp [K_apply])

/-- Its Koszul sign. -/
noncomputable def σ : S.Sign where
  εA := ε
  εB := 0
  εA_sq x := vec_ext (by simp [ε_apply]) (by simp [ε_apply])
  εB_sq b := Subsingleton.elim _ _
  εA_d x := vec_ext (by simp [ε_apply, d_apply]) (by simp [ε_apply, d_apply])
  εB_d b := by simp
  εA_K x := vec_ext (by simp [S, ε_apply, K_apply]) (by simp [S, ε_apply, K_apply])
  εA_i b := by simp [S]
  εB_p x := by simp [S]

/-- The symmetric tensor `z = v ⊗ v` and `w = u ⊗ v`. -/
noncomputable def z : T ℚ A 2 := PiTensorProduct.tprod ℚ (fun _ => v)
noncomputable def w : T ℚ A 2 := PiTensorProduct.tprod ℚ ![u, v]

/-- The functional `x ⊗ y ↦ x₀ y₁`. -/
noncomputable def φ : T ℚ A 2 →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    (fun j => LinearMap.proj j))

theorem φ_tprod (x : Fin 2 → A) : φ (PiTensorProduct.tprod ℚ x) = x 0 0 * x 1 1 := by
  simp [φ, Fin.prod_univ_two]

theorem homog_z : Homog σ.εA (fun _ => false) (fun _ : Fin 2 => v) := fun l => by
  simp only [σ, ε_apply, v, sgn]; ext j; fin_cases j <;> simp

theorem homog_w : Homog σ.εA ![true, false] ![u, v] := fun l => by
  fin_cases l <;> simp only [σ, ε_apply, u, v, sgn] <;> (ext j; fin_cases j <;> simp)

theorem kz_false (τ : Equiv.Perm (Fin 2)) : kz (R := ℚ) τ (fun _ => false) = 1 := by
  simp [kz]

/-- `K₂ z = w`: the tensor homotopy sends `v ⊗ v` to `u ⊗ v`. -/
theorem K2_z : SDR.powK σ 2 z = w := by
  rw [z, kSum_tprod, Fin.sum_univ_two]
  have h1 : PiTensorProduct.tprod ℚ (fun j => slot (1 : Fin 2) (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K
      LinearMap.id j v) = 0 :=
    tprod_zero_of (0 : Fin 2) (by rw [slot_lt _ _ _ (show (0 : Fin 2) < 1 by decide)]; simp [S])
  rw [h1, add_zero, w]
  congr 1; funext j; fin_cases j
  · simp [slot_self, σ, S, K_apply, u, v]
  · simp [slot_gt _ _ _ (show (0 : Fin 2) < 1 by decide)]

/-- `∂₂ w = z`. -/
theorem d2_w : SDR.powDA σ 2 w = z := by
  rw [w, kSum_tprod, Fin.sum_univ_two]
  have h1 : PiTensorProduct.tprod ℚ (fun j => slot (1 : Fin 2) σ.εA d LinearMap.id j (![u, v] j))
      = 0 :=
    tprod_zero_of (1 : Fin 2) (by rw [slot_self]; simp [d_apply, v])
  rw [h1, add_zero, z]
  congr 1; funext j; fin_cases j
  · simp [slot_self, σ, d_apply, u, v]
  · simp [slot_gt _ _ _ (show (0 : Fin 2) < 1 by decide)]

theorem rho_z (τ : Equiv.Perm (Fin 2)) : SDR.rhoA σ 2 τ z = z := by
  rw [rho_apply, z, rho_homog homog_z, kz_false, one_smul]

theorem rho_avg {G : Type*} [Group G] [Fintype G] {M : Type*} [AddCommGroup M] [Module ℚ M]
    (uu : ℚˣ) (ρ : G →* Module.End ℚ M) (g : G) (x : M) : ρ g (avg uu ρ x) = avg uu ρ x := by
  simp only [avg, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
  congr 1
  simp_rw [← Module.End.mul_apply, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

theorem avg_of_fixed {G : Type*} [Group G] [Fintype G] {M : Type*} [AddCommGroup M] [Module ℚ M]
    (uu : ℚˣ) (hu : (uu : ℚ) = Fintype.card G) (ρ : G →* Module.End ℚ M) (x : M)
    (hx : ∀ g, ρ g x = x) : avg uu ρ x = x := by
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← hu, Units.inv_mul, one_smul]

theorem sym_z : SDR.symA σ 2 z = z :=
  avg_of_fixed _ rfl _ z rho_z

/-- **`π₂ K₂ z ≠ K₂ z`**: `K₂` does not keep the symmetric tensor `v ⊗ v` symmetric. -/
theorem sym_K2_z_ne : SDR.symA σ 2 (SDR.powK σ 2 z) ≠ SDR.powK σ 2 z := by
  intro h
  rw [K2_z] at h
  have h1 : SDR.rhoA σ 2 (Equiv.swap 0 1) w = w := by
    rw [← h, rho_avg]
  rw [w, rho_apply, rho_homog homog_w] at h1
  have := congrArg φ h1
  rw [map_smul, φ_tprod, φ_tprod] at this
  simp [Equiv.swap_apply_of_ne_of_ne, u, v] at this

/-- **P2's lifted homotopy on `Sym²`** (after `K̂ ↦ K̂∂K̂`) sends `z` to `π₂ w`. -/
theorem hatK_z : ((SDR.symSDR σ 2).K ⟨z, ⟨z, sym_z⟩⟩ : T ℚ A 2) = SDR.symA σ 2 w := by
  have hE := SDR.powEquivariant σ 2
  have hdsym : SDR.powDA σ 2 (SDR.symA σ 2 w) = SDR.symA σ 2 (SDR.powDA σ 2 w) :=
    avg_comm (SDR.factUnit 2) (SDR.rhoA σ 2) (SDR.rhoA σ 2) (SDR.powDA σ 2) hE.dA_ρ w
  have hz : ((⟨z, ⟨z, sym_z⟩⟩ : LinearMap.range (SDR.symA σ 2)) : T ℚ A 2) = z := rfl
  rw [SDR.symSDR_K_coe, hz, K2_z, hdsym, d2_w, sym_z, sym_z, K2_z]

/-- **P2's `K̂` is not a coalgebra homotopy.** The `(1,1)`-component on `Sym²` of
`ΔK̂ = (K̂ ⊗ 1 + îp̂ε ⊗ K̂)Δ` (with `Δ_{1,1}` the inclusion `Sym² ⊂ A ⊗ A`, and `K̂ = K` on
`Sym¹ = A`) reads `ι₂ K̂ z = K₂ ι₂ z`; it fails at `z = v ⊗ v`. -/
theorem sym2_not_coalgebra_homotopy :
    ((SDR.symSDR σ 2).K ⟨z, ⟨z, sym_z⟩⟩ : T ℚ A 2) ≠ SDR.powK σ 2 z := by
  rw [hatK_z, ← K2_z]
  exact sym_K2_z_ne

end SymCounterexample

end SRFormal
