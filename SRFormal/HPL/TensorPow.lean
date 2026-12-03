/-
# The tensor-power SDR on `⨂[R] (_ : Fin m), A` (P2 §6.6, sec:sdr-lift)

Card 53 built the SDR on tensor powers by iterating binary tensor products. Here it is built
directly on the `m`-fold tensor power indexed by `Fin m`, where the symmetric group acts by
reindexing (`HPL/Koszul.lean`):

* `kSum m b c = Σ_k b^{⊗<k} ⊗ c ⊗ 1^{⊗>k}`;
* `∂_m = kSum m ε ∂` (the Koszul-signed differential, `ε = (−1)^deg`);
* `K_m = kSum m (ipε) K` (P2's `Σ_{r+1+s=m} (ip)^{⊗r} ⊗ K ⊗ 1^{⊗s}`, signs written out);
* `i_m = i^{⊗m}`, `p_m = p^{⊗m}`.

**`powSDR`**: these form an SDR (SDR1, SDR2 by the telescoping identity, and the side conditions
`K i = 0`, `p K = 0`, `K² = 0`), for every `m`, assuming `2` is invertible in `R`.
-/
import SRFormal.HPL.SymLift

namespace SRFormal

open LinearMap

universe u

variable {R : Type u} [CommRing R]

namespace TensorPow

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The `m`-fold tensor power. -/
abbrev T (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (m : ℕ) :=
  PiTensorProduct R (fun _ : Fin m => M)

/-- The slot pattern: `b` before `k`, `c` at `k`, `a` after. -/
def slot {m : ℕ} (k : Fin m) (b c a : M →ₗ[R] M) : Fin m → (M →ₗ[R] M) :=
  fun j => if j < k then b else if j = k then c else a

theorem slot_lt {m : ℕ} {k j : Fin m} (b c a : M →ₗ[R] M) (h : j < k) : slot k b c a j = b := by
  simp [slot, h]
theorem slot_self {m : ℕ} (k : Fin m) (b c a : M →ₗ[R] M) : slot k b c a k = c := by
  simp [slot]
theorem slot_gt {m : ℕ} {k j : Fin m} (b c a : M →ₗ[R] M) (h : k < j) : slot k b c a j = a := by
  simp [slot, not_lt.2 h.le, h.ne']

/-- `Σ_k b^{⊗<k} ⊗ c ⊗ 1^{⊗>k}` on the `m`-fold tensor power. -/
noncomputable def kSum (m : ℕ) (b c : M →ₗ[R] M) : T R M m →ₗ[R] T R M m :=
  ∑ k, PiTensorProduct.map (slot k b c LinearMap.id)

theorem kSum_tprod (m : ℕ) (b c : M →ₗ[R] M) (f : Fin m → M) :
    kSum m b c (PiTensorProduct.tprod R f) =
      ∑ k, PiTensorProduct.tprod R (fun j => slot k b c LinearMap.id j (f j)) := by
  simp [kSum, LinearMap.sum_apply, PiTensorProduct.map_tprod]

/-- `f^{⊗m}`. -/
noncomputable def pw (m : ℕ) (f : M →ₗ[R] N) : T R M m →ₗ[R] T R N m :=
  PiTensorProduct.map (fun _ => f)

@[simp] theorem pw_tprod (m : ℕ) (f : M →ₗ[R] N) (x : Fin m → M) :
    pw m f (PiTensorProduct.tprod R x) = PiTensorProduct.tprod R (fun j => f (x j)) := by
  simp [pw, PiTensorProduct.map_tprod]

/-- Two pure tensors differing by a sign in one slot. -/
theorem tprod_neg_of {m : ℕ} {F G : Fin m → M} (l : Fin m) (hl : G l = -F l)
    (h : ∀ j, j ≠ l → G j = F j) :
    PiTensorProduct.tprod R G = -PiTensorProduct.tprod R F := by
  have : G = Function.update F l (-F l) := by
    funext j
    by_cases hj : j = l
    · subst hj; simp [hl]
    · simp [Function.update_of_ne hj, h j hj]
  rw [this, MultilinearMap.map_update_neg, Function.update_eq_self]

theorem tprod_zero_of {m : ℕ} {F : Fin m → M} (l : Fin m) (hl : F l = 0) :
    PiTensorProduct.tprod R F = 0 :=
  MultilinearMap.map_coord_zero _ l hl

/-- With `2` invertible, `S = −S` forces `S = 0`. -/
theorem eq_zero_of_eq_neg [Invertible (2 : R)] {x : N} (h : x = -x) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
  have := congrArg (fun y => (⅟2 : R) • y) h2
  simpa [smul_smul] using this

end TensorPow

namespace SDR

open TensorPow

variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign)

include σ in
theorem sign_ipε (x : A) : σ.εA (S.i (S.p (σ.εA x))) = S.i (S.p x) := by
  rw [σ.εA_i, σ.εB_p, σ.εA_sq]

include σ in
theorem d_ipε (x : A) : dA (S.i (S.p (σ.εA x))) = -S.i (S.p (σ.εA (dA x))) := by
  rw [S.i_chain_apply, S.p_chain_apply]
  have : dA (σ.εA x) = -σ.εA (dA x) := by rw [σ.εA_d, neg_neg]
  rw [this, map_neg, map_neg]

variable [Invertible (2 : R)]

/-- The differential `∂_m = Σ_k ε^{⊗<k} ⊗ ∂ ⊗ 1^{⊗>k}` on `A^{⊗m}`. -/
noncomputable abbrev powDA (m : ℕ) : T R A m →ₗ[R] T R A m := kSum m σ.εA dA
/-- The differential on `B^{⊗m}`. -/
noncomputable abbrev powDB (m : ℕ) : T R B m →ₗ[R] T R B m := kSum m σ.εB dB
/-- `K_m = Σ_k (ipε)^{⊗<k} ⊗ K ⊗ 1^{⊗>k}`. -/
noncomputable abbrev powK (m : ℕ) : T R A m →ₗ[R] T R A m := kSum m (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K

/-- `∂_m² = 0`, for any `ε` anticommuting with `d` with `ε² = 1` and `d² = 0`. -/
theorem kSum_sq (m : ℕ) (ε d : A →ₗ[R] A)
    (hεd : ∀ x, ε (d x) = -d (ε x)) (hdd : ∀ x, d (d x) = 0) :
    kSum m ε d ∘ₗ kSum m ε d = 0 := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, kSum_tprod, map_sum,
    LinearMap.zero_apply]
  set X : Fin m → Fin m → T R A m := fun k l => PiTensorProduct.tprod R
    (fun j => slot l ε d LinearMap.id j (slot k ε d LinearMap.id j (f j))) with hX
  change ∑ k, ∑ l, X k l = 0
  have hdiag : ∀ k, X k k = 0 := fun k => tprod_zero_of k (by simp [slot_self, hdd])
  have hlt : ∀ k l, k < l → X k l = -X l k := by
    intro k l hkl
    apply tprod_neg_of k
    · simp [slot_self, slot_lt _ _ _ hkl, hεd]
    · intro j hj
      rcases lt_trichotomy j k with h | h | h
      · simp [slot_lt _ _ _ h, slot_lt _ _ _ (h.trans hkl)]
      · exact absurd h hj
      · rcases lt_trichotomy j l with h' | h' | h'
        · simp [slot_gt _ _ _ h, slot_lt _ _ _ h']
        · subst h'; simp [slot_gt _ _ _ h, slot_self]
        · simp [slot_gt _ _ _ h, slot_gt _ _ _ h']
  have hanti : ∀ k l, X k l = -X l k := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · exact hlt k l h
    · subst h; rw [hdiag, neg_zero]
    · rw [hlt l k h, neg_neg]
  apply eq_zero_of_eq_neg (R := R)
  calc ∑ k, ∑ l, X k l = ∑ k, ∑ l, -X l k := by simp_rw [← hanti]
    _ = -∑ l, ∑ k, X l k := by rw [Finset.sum_comm]; simp
    _ = -∑ k, ∑ l, X k l := rfl

omit [Invertible (2 : R)] in
/-- A map commuting with the slot maps commutes with `kSum`. -/
theorem kSum_comp_pw {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (m : ℕ) (f : M →ₗ[R] N) (b c : M →ₗ[R] M) (b' c' : N →ₗ[R] N)
    (hb : ∀ x, b' (f x) = f (b x)) (hc : ∀ x, c' (f x) = f (c x)) :
    kSum m b' c' ∘ₗ pw m f = pw m f ∘ₗ kSum m b c := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pw_tprod, kSum_tprod,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (funext fun j => ?_)
  unfold slot; split_ifs <;> simp [hb, hc]

/-- **The tensor-power SDR** on `A^{⊗m}` onto `B^{⊗m}`, with `∂_m = Σ_k ε^{⊗<k} ⊗ ∂ ⊗ 1^{⊗>k}`
and `K_m = Σ_k (ipε)^{⊗<k} ⊗ K ⊗ 1^{⊗>k}`. -/
noncomputable def powSDR (m : ℕ) : SDR (powDA σ m) (powDB σ m) where
  i := pw m S.i
  p := pw m S.p
  K := powK σ m
  dA_sq := kSum_sq m σ.εA dA σ.εA_d S.dA_sq_apply
  dB_sq := kSum_sq m σ.εB dB σ.εB_d S.dB_sq_apply
  i_chain := kSum_comp_pw m S.i σ.εB dB σ.εA dA σ.εA_i S.i_chain_apply
  p_chain := kSum_comp_pw m S.p σ.εA dA σ.εB dB σ.εB_p S.p_chain_apply
  p_i := PiTensorProduct.ext (MultilinearMap.ext fun x => by simp [S.p_i_apply])
  homotopy := by
    classical
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, pw_tprod, kSum_tprod, map_sum]
    set Y : Fin m → Fin m → T R A m := fun k l => PiTensorProduct.tprod R
      (fun j => slot l σ.εA dA LinearMap.id j
        (slot k (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K LinearMap.id j (f j))) with hY
    set Z : Fin m → Fin m → T R A m := fun l k => PiTensorProduct.tprod R
      (fun j => slot k (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K LinearMap.id j
        (slot l σ.εA dA LinearMap.id j (f j))) with hZ
    change _ = ∑ k, ∑ l, Y k l + ∑ l, ∑ k, Z l k
    have hoff : ∀ k l, l ≠ k → Y k l + Z l k = 0 := by
      intro k l hlk
      rw [add_eq_zero_iff_eq_neg]
      rcases lt_or_gt_of_ne hlk with hl | hl
      · apply tprod_neg_of l
        · simp [slot_self, slot_lt _ _ _ hl, d_ipε σ]
        · intro j hj
          rcases lt_trichotomy j l with h | h | h
          · simp [slot_lt _ _ _ h, slot_lt _ _ _ (h.trans hl), sign_ipε σ, σ.εA_sq]
          · exact absurd h hj
          · rcases lt_trichotomy j k with h' | h' | h'
            · simp [slot_gt _ _ _ h, slot_lt _ _ _ h']
            · subst h'; simp [slot_gt _ _ _ h, slot_self]
            · simp [slot_gt _ _ _ h, slot_gt _ _ _ h']
      · apply tprod_neg_of k
        · simp [slot_self, slot_lt _ _ _ hl, σ.εA_K]
        · intro j hj
          rcases lt_trichotomy j k with h | h | h
          · simp [slot_lt _ _ _ h, slot_lt _ _ _ (h.trans hl), sign_ipε σ, σ.εA_sq]
          · exact absurd h hj
          · rcases lt_trichotomy j l with h' | h' | h'
            · simp [slot_gt _ _ _ h, slot_lt _ _ _ h']
            · subst h'; simp [slot_gt _ _ _ h, slot_self]
            · simp [slot_gt _ _ _ h, slot_gt _ _ _ h']
    set Tn : ℕ → T R A m := fun n => PiTensorProduct.tprod R
      (fun j => if (j : ℕ) < n then S.i (S.p (f j)) else f j) with hTn
    have hdiag : ∀ k : Fin m, Y k k + Z k k = Tn k - Tn (k + 1) := by
      intro k
      set H : Fin m → A := fun j => if j < k then S.i (S.p (f j)) else f j with hH
      have hYk : (fun j => slot k σ.εA dA LinearMap.id j
          (slot k (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K LinearMap.id j (f j))) =
          Function.update H k (dA (S.K (f k))) := by
        funext j
        rcases lt_trichotomy j k with h | h | h
        · simp [slot_lt _ _ _ h, Function.update_of_ne h.ne, hH, h, sign_ipε σ]
        · subst h; simp [slot_self]
        · simp [slot_gt _ _ _ h, Function.update_of_ne h.ne', hH, not_lt.2 h.le]
      have hZk : (fun j => slot k (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K LinearMap.id j
          (slot k σ.εA dA LinearMap.id j (f j))) =
          Function.update H k (S.K (dA (f k))) := by
        funext j
        rcases lt_trichotomy j k with h | h | h
        · simp [slot_lt _ _ _ h, Function.update_of_ne h.ne, hH, h, σ.εA_sq]
        · subst h; simp [slot_self]
        · simp [slot_gt _ _ _ h, Function.update_of_ne h.ne', hH, not_lt.2 h.le]
      have hT0 : Tn k = PiTensorProduct.tprod R (Function.update H k (f k)) := by
        simp only [hTn]; congr 1; funext j
        by_cases h : j = k
        · subst h; simp
        · rw [Function.update_of_ne h]; simp only [hH, Fin.lt_def]
      have hT1 : Tn (k + 1) = PiTensorProduct.tprod R (Function.update H k (S.i (S.p (f k)))) := by
        simp only [hTn]; congr 1; funext j
        by_cases h : j = k
        · subst h; simp
        · rw [Function.update_of_ne h]
          have : (j : ℕ) < k + 1 ↔ j < k := by
            rw [Fin.lt_def]; constructor
            · intro h'; exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h') (fun e => h (Fin.ext e))
            · intro h'; omega
          simp [hH, this]
      simp only [hY, hZ]
      rw [hYk, hZk, hT0, hT1, ← MultilinearMap.map_update_add, ← MultilinearMap.map_update_sub]
      congr 2
      have := S.homotopy_apply (f k)
      rw [this]
    have hsum : ∀ k, ∑ l, (Y k l + Z l k) = Y k k + Z k k := by
      intro k
      rw [Finset.sum_eq_single k (fun l _ hl => hoff k l hl) (by simp)]
    calc PiTensorProduct.tprod R f - PiTensorProduct.tprod R (fun j => S.i (S.p (f j)))
        = Tn 0 - Tn m := by simp [hTn]
      _ = ∑ n ∈ Finset.range m, (Tn n - Tn (n + 1)) := (Finset.sum_range_sub' Tn m).symm
      _ = ∑ k : Fin m, (Tn k - Tn (k + 1)) :=
          (Fin.sum_univ_eq_sum_range (fun n => Tn n - Tn (n + 1)) m).symm
      _ = ∑ k, ∑ l, (Y k l + Z l k) := by simp_rw [hsum, hdiag]
      _ = ∑ k, ∑ l, Y k l + ∑ k, ∑ l, Z l k := by
          rw [← Finset.sum_add_distrib]; simp_rw [Finset.sum_add_distrib]
      _ = ∑ k, ∑ l, Y k l + ∑ l, ∑ k, Z l k := by
          rw [Finset.sum_comm (f := fun k l => Z l k)]
  K_i := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pw_tprod, kSum_tprod,
      LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun k _ => tprod_zero_of k (by simp [slot_self, S.K_i_apply])
  p_K := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, kSum_tprod, map_sum,
      pw_tprod, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun k _ => tprod_zero_of k (by simp [slot_self, S.p_K_apply])
  K_K := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, kSum_tprod, map_sum,
      LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    rcases lt_trichotomy l k with h | h | h
    · exact tprod_zero_of l (by simp [slot_self, slot_lt _ _ _ h, S.K_i_apply])
    · subst h; exact tprod_zero_of l (by simp [slot_self, S.K_K_apply])
    · exact tprod_zero_of k (by simp [slot_self, slot_lt _ _ _ h, σ.εA_K, S.p_K_apply])

end SDR

end SRFormal
