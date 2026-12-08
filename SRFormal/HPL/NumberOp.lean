/-
# P2's `K̂` is `D_K / N` on `Sym^m` (P2 §6.6, sec:sdr-lift; `docs/HPLCoalgebra.md` §3)

P2: "$\hat K := \bigoplus_{m\geq0}\ \pi_{m}\circ\bigl(\sum_{r+1+s=m}(ip)^{\otimes r}\otimes K\otimes
\id^{\otimes s}\bigr)\circ\iota_{m}$ … form a strong deformation retract of $\hat S(A[1])$ onto
$\hat S(B[1])$, after replacing $\hat K$ by $\hat K\,\partial\,\hat K$ if necessary to secure
$\hat K^{2}=0$".

Here `K̂ = π_m K_m` on symmetric tensors (`khat`, P2's formula as written, with no replacement).
Write `e = ip`, `u = 1 − ip` (the projection onto `ker p`), and for `s ⊆ {0,…,m−1}` let
`sel s = ⨂_j (u if j ∈ s else e)`. These are orthogonal idempotents with sum `1`
(`sel_comp_sel`, `sum_sel`). Then:

* `numOp = Σ_s |s|·sel s` is the number operator `N = D_{1−ip}` (`kSum_id_u`): it counts the
  factors lying in `ker p`. `hOp = Σ_s |s|⁻¹·sel s` inverts it off `(ip)^{⊗m}` (`numOp_hOp`).
* **Lemma 1** (`khat_numOp`, `numOp_khat`): on `Sym^m`, `K̂ N = N K̂ = D_K`, where
  `D_K = Σ_k ε^{⊗<k} ⊗ K ⊗ 1^{⊗>k}` is the derivation extension of `K`; equivalently
  `K̂ = D_K H` (`khat_eq`), and `K̂ x = (1/n) D_K x` when `N x = n x`, `n ≠ 0` (`khat_eigen`).
* **Corollaries** on `Sym^m`, every `m`: `K̂² = 0` (`khat_sq`), `K̂ ∂ K̂ = K̂` (`khat_d_khat`),
  `∂K̂ + K̂∂ = 1 − (ip)^{⊗m}` (`khat_homotopy`), `K̂ î = 0` (`khat_pw_i`), `p̂ K̂ = 0`
  (`pw_p_khat`). So P2's `K̂` already satisfies the side conditions, and the replacement
  `K̂ ↦ K̂∂K̂` is the identity: the homotopy of `symSDR` (`K̂∂̂K̂`) equals `K̂` (`hatK_eq_khat`).

Over a field of characteristic `0`, for any signed SDR. The proof of Lemma 1: `K_m` applied to
`sel s x` puts `K` on the first factor in `ker p` (`powK_sel`); after symmetrizing, which factor
does not matter (a transposition fixing `s`, `symA_kslot_sel`); `N` weights `sel s` by `|s|`.
-/
import SRFormal.HPL.SymCoproduct

namespace SRFormal

open LinearMap TensorProduct TensorPow Koszul

universe u

section FSum

variable {R : Type u} [CommRing R] {ι M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem comp_fsum (s : Finset ι) (g : N →ₗ[R] P) (f : ι → M →ₗ[R] N) :
    g ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, g ∘ₗ f i :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply, map_sum]

theorem fsum_comp (s : Finset ι) (f : ι → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

end FSum

namespace TensorPow

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem map_comp_map {m : ℕ} (f g : Fin m → (M →ₗ[R] M)) :
    PiTensorProduct.map f ∘ₗ PiTensorProduct.map g =
      PiTensorProduct.map (fun j => f j ∘ₗ g j) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp [PiTensorProduct.map_tprod]

theorem map_eq_zero_of {m : ℕ} (f : Fin m → (M →ₗ[R] M)) (k : Fin m) (hk : f k = 0) :
    PiTensorProduct.map f = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  exact tprod_zero_of k (by simp [hk])

/-- `⨂_j (a if j ∈ s else b)`. -/
noncomputable def sel {m : ℕ} (s : Finset (Fin m)) (a b : M →ₗ[R] M) : T R M m →ₗ[R] T R M m :=
  PiTensorProduct.map (fun j => if j ∈ s then a else b)

theorem sel_tprod {m : ℕ} (s : Finset (Fin m)) (a b : M →ₗ[R] M) (f : Fin m → M) :
    sel s a b (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (fun j => (if j ∈ s then a else b) (f j)) := by
  rw [sel, PiTensorProduct.map_tprod]

/-- For orthogonal idempotents `a`, `b`, the `sel s` are orthogonal idempotents. -/
theorem sel_comp_sel {m : ℕ} (s t : Finset (Fin m)) {a b : M →ₗ[R] M} (haa : a ∘ₗ a = a)
    (hbb : b ∘ₗ b = b) (hab : a ∘ₗ b = 0) (hba : b ∘ₗ a = 0) :
    sel s a b ∘ₗ sel t a b = if s = t then sel s a b else 0 := by
  classical
  unfold sel
  rw [map_comp_map]
  split_ifs with h
  · subst h; congr 1; funext j; split_ifs <;> assumption
  · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ s ↔ j ∈ t) := by
      by_contra hc; push Not at hc; exact h (Finset.ext hc)
    apply map_eq_zero_of _ j
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht, hab, hba] at hj ⊢

/-- For `a + b = 1`, `Σ_s sel s = 1` (multilinear expansion). -/
theorem sum_sel {m : ℕ} {a b : M →ₗ[R] M} (hab : a + b = LinearMap.id) :
    ∑ s : Finset (Fin m), sel s a b = LinearMap.id := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.id_apply]
  have hf : f = (fun j => a (f j)) + (fun j => b (f j)) := by
    funext j
    show f j = a (f j) + b (f j)
    rw [← LinearMap.add_apply, hab, LinearMap.id_apply]
  conv_rhs => rw [hf, MultilinearMap.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sel_tprod]
  congr 1; funext j
  by_cases h : j ∈ s <;> simp [Finset.piecewise, h]

/-- `sel s` commutes with `kSum` when its two factors commute with those of `kSum`. -/
theorem sel_comm_kSum {m : ℕ} (s : Finset (Fin m)) {a b β γ : M →ₗ[R] M}
    (h1 : a ∘ₗ β = β ∘ₗ a) (h2 : a ∘ₗ γ = γ ∘ₗ a) (h3 : b ∘ₗ β = β ∘ₗ b)
    (h4 : b ∘ₗ γ = γ ∘ₗ b) :
    sel s a b ∘ₗ kSum m β γ = kSum m β γ ∘ₗ sel s a b := by
  classical
  unfold kSum
  rw [comp_fsum, fsum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold sel
  rw [map_comp_map, map_comp_map]
  congr 1; funext j
  unfold slot
  split_ifs <;> first | assumption | simp

/-- One summand of `kSum` on a homogeneous pure tensor. -/
theorem kslot_homog [Invertible (2 : R)] {m : ℕ} {ε d : M →ₗ[R] M} {c : Fin m → Bool}
    {g : Fin m → M} (hg : Homog ε c g) (k : Fin m) :
    PiTensorProduct.map (slot k ε d LinearMap.id) (PiTensorProduct.tprod R g) =
      (∏ j, if j < k then sgn (R := R) (c j) else 1) •
        PiTensorProduct.tprod R (Function.update g k (d (g k))) := by
  classical
  rw [PiTensorProduct.map_tprod]
  have hs := MultilinearMap.map_smul_univ (PiTensorProduct.tprod R)
    (fun j => if j < k then sgn (R := R) (c j) else 1) (Function.update g k (d (g k)))
  simp only [RingHom.id_apply] at hs
  rw [← hs]
  congr 1; funext j
  rcases lt_trichotomy j k with h | h | h
  · simp [slot_lt _ _ _ h, h, Function.update_of_ne h.ne, hg j]
  · subst h; simp [slot_self]
  · simp [slot_gt _ _ _ h, h.not_gt, Function.update_of_ne h.ne']

/-- **One slot is equivariant**: `ρ(τ)` carries the `k`-th summand of `kSum` to the `τ k`-th. -/
theorem kslot_rho [Invertible (2 : R)] {m : ℕ} {ε d : M →ₗ[R] M} (hε : ∀ x, ε (ε x) = x)
    (hd : ∀ x, ε (d x) = -d (ε x)) (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    PiTensorProduct.map (slot (τ k) ε d LinearMap.id) ∘ₗ rho ε hε τ =
      rho ε hε τ ∘ₗ PiTensorProduct.map (slot k ε d LinearMap.id) := by
  classical
  refine ext_homog hε fun c g hg => ?_
  simp only [LinearMap.comp_apply, rho_apply]
  rw [rho_homog hg, map_smul, kslot_homog (hg.comp τ), kslot_homog hg, map_smul,
    rho_homog (hg.update hd _), smul_smul, smul_smul]
  congr 1
  · rw [kz_flip_shift, ← Equiv.prod_comp τ]
    simp
  · congr 1; funext l
    by_cases hl : l = τ k
    · subst hl; simp
    · have : τ.symm l ≠ k := fun h => hl (by rw [← h]; simp)
      simp [Function.update_of_ne hl, Function.update_of_ne this]

/-- **`sel` is equivariant**: `ρ(τ) ∘ sel s = sel (τ s) ∘ ρ(τ)`, for even `a`, `b`. -/
theorem sel_rho [Invertible (2 : R)] {m : ℕ} {ε : M →ₗ[R] M} (hε : ∀ x, ε (ε x) = x)
    {a b : M →ₗ[R] M} (ha : ∀ x, a (ε x) = ε (a x)) (hb : ∀ x, b (ε x) = ε (b x))
    (s : Finset (Fin m)) (τ : Equiv.Perm (Fin m)) :
    sel (s.map τ.toEmbedding) a b ∘ₗ rho ε hε τ = rho ε hε τ ∘ₗ sel s a b := by
  classical
  refine ext_homog hε fun c g hg => ?_
  have hsg : Homog ε c (fun j => (if j ∈ s then a else b) (g j)) := fun l => by
    by_cases h : l ∈ s <;> simp [h, ← ha, ← hb, hg l]
  simp only [LinearMap.comp_apply, rho_apply, rho_homog hg, map_smul, sel_tprod,
    rho_homog hsg]
  congr 2; funext l
  simp [Finset.mem_map_equiv]

/-- **`∂D_K + D_K∂ = D_{∂K+K∂}`**: the anticommutator of two odd derivation extensions. -/
theorem kSum_anticomm (m : ℕ) (ε d K : M →ₗ[R] M) (hε : ∀ x, ε (ε x) = x)
    (hεd : ∀ x, ε (d x) = -d (ε x)) (hεK : ∀ x, ε (K x) = -K (ε x)) :
    kSum m ε d ∘ₗ kSum m ε K + kSum m ε K ∘ₗ kSum m ε d =
      kSum m LinearMap.id (d ∘ₗ K + K ∘ₗ d) := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
    kSum_tprod, map_sum]
  set X : Fin m → Fin m → T R M m := fun k l => PiTensorProduct.tprod R
    (fun j => slot l ε d LinearMap.id j (slot k ε K LinearMap.id j (f j))) with hX
  set Z : Fin m → Fin m → T R M m := fun l k => PiTensorProduct.tprod R
    (fun j => slot k ε K LinearMap.id j (slot l ε d LinearMap.id j (f j))) with hZ
  change ∑ k, ∑ l, X k l + ∑ l, ∑ k, Z l k = _
  have hoff : ∀ k l, l ≠ k → X k l + Z l k = 0 := by
    intro k l hlk
    rw [add_eq_zero_iff_eq_neg]
    rcases lt_or_gt_of_ne hlk with hl | hl
    · apply tprod_neg_of l
      · simp [slot_self, slot_lt _ _ _ hl, hεd]
      · intro j hj
        rcases lt_trichotomy j l with h | h | h
        · simp [slot_lt _ _ _ h, slot_lt _ _ _ (h.trans hl)]
        · exact absurd h hj
        · rcases lt_trichotomy j k with h' | h' | h'
          · simp [slot_gt _ _ _ h, slot_lt _ _ _ h']
          · subst h'; simp [slot_gt _ _ _ h, slot_self]
          · simp [slot_gt _ _ _ h, slot_gt _ _ _ h']
    · apply tprod_neg_of k
      · simp [slot_self, slot_lt _ _ _ hl, hεK]
      · intro j hj
        rcases lt_trichotomy j k with h | h | h
        · simp [slot_lt _ _ _ h, slot_lt _ _ _ (h.trans hl)]
        · exact absurd h hj
        · rcases lt_trichotomy j l with h' | h' | h'
          · simp [slot_gt _ _ _ h, slot_lt _ _ _ h']
          · subst h'; simp [slot_gt _ _ _ h, slot_self]
          · simp [slot_gt _ _ _ h, slot_gt _ _ _ h']
  have hdiag : ∀ k, X k k + Z k k = PiTensorProduct.tprod R
      (fun j => slot k LinearMap.id (d ∘ₗ K + K ∘ₗ d) LinearMap.id j (f j)) := by
    intro k
    have e1 : (fun j => slot k ε d LinearMap.id j (slot k ε K LinearMap.id j (f j))) =
        Function.update f k (d (K (f k))) := by
      funext j
      rcases lt_trichotomy j k with h | h | h
      · simp [slot_lt _ _ _ h, Function.update_of_ne h.ne, hε]
      · subst h; simp [slot_self]
      · simp [slot_gt _ _ _ h, Function.update_of_ne h.ne']
    have e2 : (fun j => slot k ε K LinearMap.id j (slot k ε d LinearMap.id j (f j))) =
        Function.update f k (K (d (f k))) := by
      funext j
      rcases lt_trichotomy j k with h | h | h
      · simp [slot_lt _ _ _ h, Function.update_of_ne h.ne, hε]
      · subst h; simp [slot_self]
      · simp [slot_gt _ _ _ h, Function.update_of_ne h.ne']
    have e3 : (fun j => slot k LinearMap.id (d ∘ₗ K + K ∘ₗ d) LinearMap.id j (f j)) =
        Function.update f k (d (K (f k)) + K (d (f k))) := by
      funext j
      rcases lt_trichotomy j k with h | h | h
      · simp [slot_lt _ _ _ h, Function.update_of_ne h.ne]
      · subst h; simp [slot_self]
      · simp [slot_gt _ _ _ h, Function.update_of_ne h.ne']
    simp only [hX, hZ]
    rw [e1, e2, e3, MultilinearMap.map_update_add]
  rw [Finset.sum_comm (f := fun l k => Z l k), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single k (fun l _ hl => hoff k l hl) (by simp),
    hdiag]

end TensorPow

section Avg

variable {R : Type u} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The average absorbs the action on the right. -/
theorem avg_apply_rho (uu : Rˣ) (ρ : G →* Module.End R M) (g : G) (x : M) :
    avg uu ρ (ρ g x) = avg uu ρ x := by
  simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  simp_rw [← mul_apply_eq_comp, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

end Avg

namespace SDR

variable {R : Type u} [Field R] [CharZero R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign)

set_option linter.unusedSectionVars false

/-! ### The decomposition `A = im(ip) ⊕ ker p` on tensor powers -/

section Decomp

variable (S)

/-- `ip`, the projection onto `H = im(ip)`. -/
abbrev eA : A →ₗ[R] A := S.i ∘ₗ S.p
/-- `1 − ip`, the projection onto `ker p`. -/
abbrev uA : A →ₗ[R] A := LinearMap.id - S.i ∘ₗ S.p

/-- `sel s = ⨂_j (1 − ip if j ∈ s else ip)`: the `s`-summand of `A^{⊗m}`. -/
noncomputable abbrev selA (m : ℕ) (s : Finset (Fin m)) : T R A m →ₗ[R] T R A m :=
  sel s (uA S) (eA S)

/-- `Σ_s c(|s|)·sel s`. -/
noncomputable def selSum (m : ℕ) (c : ℕ → R) : T R A m →ₗ[R] T R A m :=
  ∑ s : Finset (Fin m), c s.card • selA S m s

/-- **The number operator** `N`: `|s|` on the `s`-summand. -/
noncomputable abbrev numOp (m : ℕ) : T R A m →ₗ[R] T R A m := selSum S m (fun n => (n : R))

/-- Its inverse off `(ip)^{⊗m}`: `|s|⁻¹` on the `s`-summand (`0⁻¹ = 0`). -/
noncomputable abbrev hOp (m : ℕ) : T R A m →ₗ[R] T R A m := selSum S m (fun n => (n : R)⁻¹)

theorem eA_eA : eA S ∘ₗ eA S = eA S := LinearMap.ext fun x => by simp [S.p_i_apply]
theorem uA_uA : uA S ∘ₗ uA S = uA S := LinearMap.ext fun x => by simp [S.p_i_apply]
theorem uA_eA : uA S ∘ₗ eA S = 0 := LinearMap.ext fun x => by simp [S.p_i_apply]
theorem eA_uA : eA S ∘ₗ uA S = 0 := LinearMap.ext fun x => by simp [S.p_i_apply]
theorem uA_add_eA : uA S + eA S = LinearMap.id := by simp

theorem selA_comp (m : ℕ) (s t : Finset (Fin m)) :
    selA S m s ∘ₗ selA S m t = if s = t then selA S m s else 0 :=
  sel_comp_sel s t (uA_uA S) (eA_eA S) (uA_eA S) (eA_uA S)

theorem sum_selA (m : ℕ) : ∑ s : Finset (Fin m), selA S m s = LinearMap.id :=
  sum_sel (uA_add_eA S)

theorem selSum_comp_selA (m : ℕ) (c : ℕ → R) (t : Finset (Fin m)) :
    selSum S m c ∘ₗ selA S m t = c t.card • selA S m t := by
  classical
  rw [selSum, fsum_comp]
  simp_rw [LinearMap.smul_comp, selA_comp]
  simp

theorem selA_comp_selSum (m : ℕ) (c : ℕ → R) (t : Finset (Fin m)) :
    selA S m t ∘ₗ selSum S m c = c t.card • selA S m t := by
  classical
  rw [selSum, comp_fsum]
  simp_rw [LinearMap.comp_smul, selA_comp]
  simp

theorem selSum_comp_selSum (m : ℕ) (c c' : ℕ → R) :
    selSum S m c ∘ₗ selSum S m c' = selSum S m (fun n => c n * c' n) := by
  conv_lhs => rw [selSum, fsum_comp]
  simp_rw [LinearMap.smul_comp, selA_comp_selSum, smul_smul]
  rfl

theorem selSum_one (m : ℕ) : selSum S m (fun _ => 1) = LinearMap.id := by
  simp [selSum, sum_selA]

theorem selA_empty (m : ℕ) : selA S m ∅ = pw m (S.i ∘ₗ S.p) := by
  unfold selA sel pw; simp

/-- `N H = H N = 1 − (ip)^{⊗m}`. -/
theorem numOp_hOp (m : ℕ) : numOp S m ∘ₗ hOp S m = LinearMap.id - pw m (S.i ∘ₗ S.p) := by
  classical
  rw [selSum_comp_selSum, ← selA_empty, ← sum_selA S m, selSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m))),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
  simp only [Finset.card_empty, Nat.cast_zero, inv_zero, mul_zero, zero_smul, zero_add,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun s hs => ?_
  have : (s.card : R) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Finset.card_eq_zero]; exact (Finset.mem_erase.1 hs).1
  rw [mul_inv_cancel₀ this, one_smul]

theorem hOp_numOp (m : ℕ) : hOp S m ∘ₗ numOp S m = LinearMap.id - pw m (S.i ∘ₗ S.p) := by
  rw [selSum_comp_selSum, ← numOp_hOp, selSum_comp_selSum]
  simp_rw [mul_comm]

theorem pw_ip_hOp (m : ℕ) : pw m (S.i ∘ₗ S.p) ∘ₗ hOp S m = 0 := by
  rw [← selA_empty, selA_comp_selSum]; simp

/-- **`N = D_{1−ip}`**: the number operator is the (even) derivation extension of `1 − ip`, which
counts the factors lying in `ker p`. -/
theorem kSum_id_u (m : ℕ) : kSum m LinearMap.id (uA S) = numOp S m := by
  classical
  have hk : ∀ (k : Fin m) (t : Finset (Fin m)),
      PiTensorProduct.map (slot k LinearMap.id (uA S) LinearMap.id) ∘ₗ selA S m t =
        if k ∈ t then selA S m t else 0 := by
    intro k t
    unfold selA sel
    rw [map_comp_map]
    split_ifs with hkt
    · congr 1; funext j
      rcases lt_trichotomy j k with h | h | h
      · simp only [slot_lt _ _ _ h]; exact LinearMap.id_comp _
      · subst h; simp only [slot_self, hkt, ite_true]; exact uA_uA S
      · simp only [slot_gt _ _ _ h]; exact LinearMap.id_comp _
    · apply map_eq_zero_of _ k
      simp [slot_self, hkt, uA_eA]
  conv_lhs => rw [← LinearMap.comp_id (kSum m _ _), ← sum_selA S m]
  rw [comp_fsum]
  simp only [numOp, selSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [kSum, fsum_comp]
  simp_rw [hk]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R]

end Decomp

/-! ### Commutation -/

/-- `D_K = Σ_k ε^{⊗<k} ⊗ K ⊗ 1^{⊗>k}`, the derivation extension of `K`. -/
noncomputable abbrev DK (m : ℕ) : T R A m →ₗ[R] T R A m := kSum m σ.εA S.K

/-- **P2's `K̂`** on `Sym^m`, as written: `π_m ∘ Σ_{r+1+s=m} (ip)^{⊗r} ⊗ K ⊗ 1^{⊗s}`. -/
noncomputable abbrev khat (m : ℕ) : T R A m →ₗ[R] T R A m := symA σ m ∘ₗ powK σ m

include σ in
theorem eA_comm_ε : eA S ∘ₗ σ.εA = σ.εA ∘ₗ eA S :=
  LinearMap.ext fun x => by simp [σ.εA_i, σ.εB_p]

include σ in
theorem uA_comm_ε : uA S ∘ₗ σ.εA = σ.εA ∘ₗ uA S := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, eA_comm_ε σ]; simp

theorem eA_comm_K : eA S ∘ₗ S.K = S.K ∘ₗ eA S :=
  LinearMap.ext fun x => by simp [S.p_K_apply, S.K_i_apply]

theorem uA_comm_K : uA S ∘ₗ S.K = S.K ∘ₗ uA S := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, eA_comm_K]; simp

theorem eA_comm_d : eA S ∘ₗ dA = dA ∘ₗ eA S :=
  LinearMap.ext fun x => by simp [S.i_chain_apply, S.p_chain_apply]

theorem uA_comm_d : uA S ∘ₗ dA = dA ∘ₗ uA S := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, eA_comm_d]; simp

include σ in
theorem eA_comm_eε : eA S ∘ₗ (S.i ∘ₗ S.p ∘ₗ σ.εA) = (S.i ∘ₗ S.p ∘ₗ σ.εA) ∘ₗ eA S :=
  LinearMap.ext fun x => by simp [S.p_i_apply, σ.εA_i, σ.εB_p]

include σ in
theorem uA_comm_eε : uA S ∘ₗ (S.i ∘ₗ S.p ∘ₗ σ.εA) = (S.i ∘ₗ S.p ∘ₗ σ.εA) ∘ₗ uA S :=
  LinearMap.ext fun x => by simp [S.p_i_apply, σ.εA_i, σ.εB_p]

/-- `sel s` commutes with `D_K`, `∂_m` and `K_m`. -/
theorem selA_comm_DK (m : ℕ) (s : Finset (Fin m)) :
    selA S m s ∘ₗ DK σ m = DK σ m ∘ₗ selA S m s :=
  sel_comm_kSum s (uA_comm_ε σ) uA_comm_K (eA_comm_ε σ) eA_comm_K

theorem selA_comm_powDA (m : ℕ) (s : Finset (Fin m)) :
    selA S m s ∘ₗ powDA σ m = powDA σ m ∘ₗ selA S m s :=
  sel_comm_kSum s (uA_comm_ε σ) uA_comm_d (eA_comm_ε σ) eA_comm_d

theorem selA_comm_powK (m : ℕ) (s : Finset (Fin m)) :
    selA S m s ∘ₗ powK σ m = powK σ m ∘ₗ selA S m s :=
  sel_comm_kSum s (uA_comm_eε σ) uA_comm_K (eA_comm_eε σ) eA_comm_K

theorem selSum_comm {m : ℕ} (c : ℕ → R) (L : T R A m →ₗ[R] T R A m)
    (h : ∀ s, selA S m s ∘ₗ L = L ∘ₗ selA S m s) :
    selSum S m c ∘ₗ L = L ∘ₗ selSum S m c := by
  rw [selSum, fsum_comp, comp_fsum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, h]

theorem selSum_rho (m : ℕ) (c : ℕ → R) (τ : Equiv.Perm (Fin m)) :
    selSum S m c ∘ₗ rhoA σ m τ = rhoA σ m τ ∘ₗ selSum S m c := by
  have ha : ∀ x, uA S (σ.εA x) = σ.εA (uA S x) := fun x =>
    LinearMap.congr_fun (uA_comm_ε σ) x
  have hb : ∀ x, eA S (σ.εA x) = σ.εA (eA S x) := fun x =>
    LinearMap.congr_fun (eA_comm_ε σ) x
  rw [selSum, fsum_comp, comp_fsum]
  simp_rw [LinearMap.smul_comp, LinearMap.comp_smul, ← sel_rho σ.εA_sq ha hb _ τ]
  exact (Fintype.sum_equiv (Equiv.finsetCongr τ) _ _
    (fun s => by simp [Equiv.finsetCongr_apply])).symm

theorem selSum_symA (m : ℕ) (c : ℕ → R) (x : T R A m) :
    selSum S m c (symA σ m x) = symA σ m (selSum S m c x) :=
  avg_comm _ _ _ _ (fun g y => LinearMap.congr_fun (selSum_rho σ m c g) y) x

theorem DK_symA (m : ℕ) (x : T R A m) : DK σ m (symA σ m x) = symA σ m (DK σ m x) :=
  avg_comm _ _ _ _ (fun g y => LinearMap.congr_fun (kSum_rho σ.εA_sq σ.εA_K g) y) x

theorem powDA_symA (m : ℕ) (x : T R A m) : powDA σ m (symA σ m x) = symA σ m (powDA σ m x) :=
  avg_comm _ _ _ _ (fun g y => LinearMap.congr_fun (kSum_rho σ.εA_sq σ.εA_d g) y) x

theorem symA_symA (m : ℕ) (x : T R A m) : symA σ m (symA σ m x) = symA σ m x :=
  LinearMap.congr_fun (avg_idem _ rfl (rhoA σ m)) x

theorem rho_of_sym {m : ℕ} {x : T R A m} (hx : symA σ m x = x) (τ : Equiv.Perm (Fin m)) :
    rhoA σ m τ x = x := by
  rw [← hx]; exact avg_fixed_by _ _ τ x

/-! ### Lemma 1 -/

/-- `K_m` on the `s`-summand puts `K` on the first factor in `ker p`. -/
theorem powK_sel (m : ℕ) (t : Finset (Fin m)) (ht : t.Nonempty) :
    powK σ m ∘ₗ selA S m t =
      PiTensorProduct.map (slot (t.min' ht) σ.εA S.K LinearMap.id) ∘ₗ selA S m t := by
  classical
  rw [powK, kSum, fsum_comp]
  rw [Finset.sum_eq_single (t.min' ht)]
  · unfold selA sel
    rw [map_comp_map, map_comp_map]
    congr 1; funext j
    rcases lt_trichotomy j (t.min' ht) with h | h | h
    · have hj : j ∉ t := fun hj => absurd (t.min'_le j hj) (not_le.2 h)
      simp only [slot_lt _ _ _ h, hj, ite_false]
      exact LinearMap.ext fun x => by simp [S.p_i_apply, σ.εA_i, σ.εB_p]
    · subst h; simp [slot_self]
    · simp [slot_gt _ _ _ h]
  · intro k _ hk
    unfold selA sel
    rw [map_comp_map]
    by_cases hkt : k ∈ t
    · have hlt : t.min' ht < k := lt_of_le_of_ne (t.min'_le k hkt) (Ne.symm hk)
      apply map_eq_zero_of _ (t.min' ht)
      simp only [slot_lt _ _ _ hlt, Finset.min'_mem, ite_true]
      exact LinearMap.ext fun x => by simp [S.p_i_apply, σ.εA_i, σ.εB_p]
    · apply map_eq_zero_of _ k
      simp only [slot_self, hkt, ite_false]
      exact LinearMap.ext fun x => by simp [S.K_i_apply]
  · simp

theorem powK_sel_empty (m : ℕ) : powK σ m ∘ₗ selA S m ∅ = 0 := by
  classical
  rw [powK, kSum, fsum_comp]
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold selA sel
  rw [map_comp_map]
  apply map_eq_zero_of _ k
  simp only [slot_self, Finset.notMem_empty, ite_false]
  exact LinearMap.ext fun x => by simp [S.K_i_apply]

theorem kslot_sel_of_not_mem (m : ℕ) (t : Finset (Fin m)) (k : Fin m) (hk : k ∉ t) :
    PiTensorProduct.map (slot k σ.εA S.K LinearMap.id) ∘ₗ selA S m t = 0 := by
  unfold selA sel
  rw [map_comp_map]
  apply map_eq_zero_of _ k
  simp only [slot_self, hk, ite_false]
  exact LinearMap.ext fun x => by simp [S.K_i_apply]

/-- **After symmetrizing, which factor of `ker p` carries `K` does not matter.** -/
theorem symA_kslot_sel (m : ℕ) (t : Finset (Fin m)) {k k' : Fin m} (hk : k ∈ t) (hk' : k' ∈ t)
    {x : T R A m} (hx : symA σ m x = x) :
    symA σ m (PiTensorProduct.map (slot k' σ.εA S.K LinearMap.id) (selA S m t x)) =
      symA σ m (PiTensorProduct.map (slot k σ.εA S.K LinearMap.id) (selA S m t x)) := by
  classical
  set τ := Equiv.swap k k'
  have hτt : t.map τ.toEmbedding = t := by
    ext l
    rw [Finset.mem_map_equiv, Equiv.symm_swap]
    rcases eq_or_ne l k with h | h
    · subst h; simp [Equiv.swap_apply_left, hk, hk']
    · rcases eq_or_ne l k' with h' | h'
      · subst h'; simp [Equiv.swap_apply_right, hk, hk']
      · simp [Equiv.swap_apply_of_ne_of_ne h h']
  have ha : ∀ y, uA S (σ.εA y) = σ.εA (uA S y) := fun y => LinearMap.congr_fun (uA_comm_ε σ) y
  have hb : ∀ y, eA S (σ.εA y) = σ.εA (eA S y) := fun y => LinearMap.congr_fun (eA_comm_ε σ) y
  have h1 := LinearMap.congr_fun (sel_rho σ.εA_sq ha hb t τ) x
  have h2 := LinearMap.congr_fun (kslot_rho σ.εA_sq σ.εA_K τ k) (selA S m t x)
  simp only [LinearMap.comp_apply, hτt] at h1 h2
  have hτk : τ k = k' := Equiv.swap_apply_left k k'
  rw [hτk] at h2
  have hρx : rho σ.εA σ.εA_sq τ x = x := rho_of_sym σ hx τ
  rw [hρx] at h1
  rw [← h1] at h2
  change symA σ m _ = _
  rw [show selA S m t x = sel t (uA S) (eA S) x from rfl, h2]
  exact avg_apply_rho _ _ τ _

/-- **Lemma 1**: on `Sym^m`, `K̂ N = D_K`. -/
theorem khat_numOp (m : ℕ) {x : T R A m} (hx : symA σ m x = x) :
    khat σ m (numOp S m x) = DK σ m x := by
  classical
  have hD : DK σ m x = symA σ m (DK σ m x) := by rw [← DK_symA, hx]
  have hxs : DK σ m x = ∑ t : Finset (Fin m), DK σ m (selA S m t x) := by
    conv_lhs => rw [← LinearMap.id_apply (R := R) x, ← sum_selA S m]
    rw [LinearMap.sum_apply, map_sum]
  have hN : numOp S m x = ∑ t : Finset (Fin m), (t.card : R) • selA S m t x := by
    simp only [numOp, selSum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hDsum : ∀ y, DK σ m y = ∑ k, PiTensorProduct.map (slot k σ.εA S.K LinearMap.id) y :=
    fun y => by show kSum m σ.εA S.K y = _; rw [kSum, LinearMap.sum_apply]
  have hterm : ∀ t : Finset (Fin m), (t.card : R) • symA σ m (powK σ m (selA S m t x)) =
      symA σ m (DK σ m (selA S m t x)) := by
    intro t
    rw [hDsum, map_sum]
    rcases t.eq_empty_or_nonempty with ht | ht
    · subst ht
      rw [Finset.card_empty, Nat.cast_zero, zero_smul]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← LinearMap.comp_apply (PiTensorProduct.map _) (selA S m ∅),
        kslot_sel_of_not_mem σ m ∅ k (Finset.notMem_empty k)]
      simp
    · rw [← LinearMap.comp_apply (powK σ m), powK_sel σ m t ht, LinearMap.comp_apply]
      have hsplit : ∀ k : Fin m,
          symA σ m (PiTensorProduct.map (slot k σ.εA S.K LinearMap.id) (selA S m t x)) =
            if k ∈ t then
              symA σ m (PiTensorProduct.map (slot (t.min' ht) σ.εA S.K LinearMap.id)
                (selA S m t x))
            else 0 := by
        intro k
        split_ifs with hk
        · exact symA_kslot_sel σ m t (t.min'_mem ht) hk hx
        · rw [← LinearMap.comp_apply (PiTensorProduct.map _) (selA S m t),
            kslot_sel_of_not_mem σ m t k hk]
          simp
      rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul R]
  rw [hN, hD, hxs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul]; exact hterm t

/-- `N` commutes with `K_m`, `D_K` and `∂_m`. -/
theorem numOp_comm_powK (m : ℕ) : numOp S m ∘ₗ powK σ m = powK σ m ∘ₗ numOp S m :=
  selSum_comm _ _ (selA_comm_powK σ m)

/-- **Lemma 1**, other side: on `Sym^m`, `N K̂ = D_K`. -/
theorem numOp_khat (m : ℕ) {x : T R A m} (hx : symA σ m x = x) :
    numOp S m (khat σ m x) = DK σ m x := by
  rw [khat, LinearMap.comp_apply, selSum_symA, ← LinearMap.comp_apply (numOp S m),
    numOp_comm_powK, LinearMap.comp_apply]
  exact khat_numOp σ m hx

theorem symA_hOp {m : ℕ} {x : T R A m} (hx : symA σ m x = x) : symA σ m (hOp S m x) = hOp S m x := by
  rw [← selSum_symA, hx]

theorem symA_khat (m : ℕ) (x : T R A m) : symA σ m (khat σ m x) = khat σ m x := by
  simp only [khat, LinearMap.comp_apply, symA_symA]

/-- **`K̂ = D_K H`** on `Sym^m`: `K̂ = D_K / N` off `(ip)^{⊗m}`, and `0` on it. -/
theorem khat_eq (m : ℕ) {x : T R A m} (hx : symA σ m x = x) :
    khat σ m x = DK σ m (hOp S m x) := by
  have hdec : x = pw m (S.i ∘ₗ S.p) x + numOp S m (hOp S m x) := by
    rw [← LinearMap.comp_apply (numOp S m), numOp_hOp, LinearMap.sub_apply, LinearMap.id_apply,
      add_sub_cancel]
  conv_lhs => rw [hdec]
  rw [map_add, khat_numOp σ m (symA_hOp σ hx), ← selA_empty]
  simp only [khat, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (powK σ m), powK_sel_empty]
  simp

/-- `K̂ = (1/n) D_K` on the `N`-eigenspace of eigenvalue `n ≠ 0`. -/
theorem khat_eigen (m : ℕ) {x : T R A m} (hx : symA σ m x = x) {n : R} (hn : n ≠ 0)
    (hNx : numOp S m x = n • x) : khat σ m x = n⁻¹ • DK σ m x := by
  rw [← khat_numOp σ m hx, hNx, map_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem hOp_comm_DK (m : ℕ) : hOp S m ∘ₗ DK σ m = DK σ m ∘ₗ hOp S m :=
  selSum_comm _ _ (selA_comm_DK σ m)

theorem hOp_comm_powDA (m : ℕ) : hOp S m ∘ₗ powDA σ m = powDA σ m ∘ₗ hOp S m :=
  selSum_comm _ _ (selA_comm_powDA σ m)

theorem DK_sq (m : ℕ) : DK σ m ∘ₗ DK σ m = 0 :=
  kSum_sq m σ.εA S.K σ.εA_K S.K_K_apply

/-- `∂_m D_K + D_K ∂_m = N`. -/
theorem powDA_DK_anticomm (m : ℕ) :
    powDA σ m ∘ₗ DK σ m + DK σ m ∘ₗ powDA σ m = numOp S m := by
  rw [kSum_anticomm m σ.εA dA S.K σ.εA_sq σ.εA_d σ.εA_K, ← kSum_id_u]
  congr 1
  exact S.homotopy.symm

/-! ### The corollaries -/

/-- **`K̂² = 0`** on `Sym^m`, for P2's `K̂` as written. -/
theorem khat_sq (m : ℕ) {x : T R A m} (hx : symA σ m x = x) : khat σ m (khat σ m x) = 0 := by
  rw [khat_eq σ m (symA_khat σ m x), khat_eq σ m hx, ← LinearMap.comp_apply (hOp S m),
    hOp_comm_DK, LinearMap.comp_apply, ← LinearMap.comp_apply (DK σ m), DK_sq]
  rfl

/-- **`K̂ ∂ K̂ = K̂`** on `Sym^m`: P2's replacement `K̂ ↦ K̂∂K̂` is the identity. -/
theorem khat_d_khat (m : ℕ) {x : T R A m} (hx : symA σ m x = x) :
    khat σ m (powDA σ m (khat σ m x)) = khat σ m x := by
  have hs : symA σ m (powDA σ m (khat σ m x)) = powDA σ m (khat σ m x) := by
    rw [← powDA_symA, symA_khat]
  rw [khat_eq σ m hs, khat_eq σ m hx]
  -- `D_K H ∂ D_K H = D_K ∂ D_K H² = D_K N H² = D_K H (1 − (ip)^{⊗m}) = D_K H`
  have e1 : hOp S m (powDA σ m (DK σ m (hOp S m x))) =
      powDA σ m (DK σ m (hOp S m (hOp S m x))) := by
    rw [← LinearMap.comp_apply (hOp S m), hOp_comm_powDA, LinearMap.comp_apply,
      ← LinearMap.comp_apply (hOp S m) (DK σ m), hOp_comm_DK, LinearMap.comp_apply]
  rw [e1]
  have e2 : DK σ m (powDA σ m (DK σ m (hOp S m (hOp S m x)))) =
      DK σ m (numOp S m (hOp S m (hOp S m x))) := by
    rw [← powDA_DK_anticomm σ m, LinearMap.add_apply, map_add, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply (DK σ m) (DK σ m), DK_sq]
    simp
  rw [e2, ← LinearMap.comp_apply (numOp S m), numOp_hOp, LinearMap.sub_apply, LinearMap.id_apply,
    ← LinearMap.comp_apply (pw m _), pw_ip_hOp]
  simp

/-- **The SDR identity for P2's `K̂`**: `∂K̂ + K̂∂ = 1 − îp̂` on `Sym^m`. -/
theorem khat_homotopy (m : ℕ) {x : T R A m} (hx : symA σ m x = x) :
    powDA σ m (khat σ m x) + khat σ m (powDA σ m x) = x - pw m (S.i ∘ₗ S.p) x := by
  have hs : symA σ m (powDA σ m x) = powDA σ m x := by rw [← powDA_symA, hx]
  rw [khat_eq σ m hx, khat_eq σ m hs, ← LinearMap.comp_apply (hOp S m), hOp_comm_powDA,
    LinearMap.comp_apply, ← LinearMap.comp_apply (powDA σ m), ← LinearMap.comp_apply (DK σ m),
    ← LinearMap.add_apply, powDA_DK_anticomm, ← LinearMap.comp_apply (numOp S m), numOp_hOp]
  rfl

/-- `K̂ î = 0`. -/
theorem khat_pw_i (m : ℕ) (y : T R B m) : khat σ m (pw m S.i y) = 0 := by
  have : powK σ m ∘ₗ pw m S.i = 0 := by
    rw [powK, kSum, fsum_comp]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pw_tprod,
      PiTensorProduct.map_tprod, LinearMap.zero_apply]
    exact tprod_zero_of k (by simp [slot_self, S.K_i_apply])
  rw [khat, LinearMap.comp_apply, ← LinearMap.comp_apply (powK σ m), this]
  simp

/-- `p̂ K̂ = 0`. -/
theorem pw_p_khat (m : ℕ) (x : T R A m) : pw m S.p (khat σ m x) = 0 := by
  have hp : pw m S.p ∘ₗ powK σ m = 0 := by
    rw [powK, kSum, comp_fsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pw_tprod,
      PiTensorProduct.map_tprod, LinearMap.zero_apply]
    exact tprod_zero_of k (by simp [slot_self, S.p_K_apply])
  rw [khat, LinearMap.comp_apply,
    avg_comm _ _ (rhoB σ m) (pw m S.p)
      (fun g y => LinearMap.congr_fun (pw_rho σ.εA_sq σ.εB_sq S.p (fun a => (σ.εB_p a).symm) g) y),
    ← LinearMap.comp_apply (pw m S.p), hp]
  simp

/-- **The replacement is the identity**: the homotopy of `symSDR` (`π K_m π ∂ π K_m`, P2's `K̂`
after `K̂ ↦ K̂∂K̂`) equals P2's `K̂` on `Sym^m`. -/
theorem hatK_eq_khat (m : ℕ) {x : T R A m} (hx : symA σ m x = x) :
    hatK σ m x = khat σ m x := by
  have h1 : symA σ m (powDA σ m (khat σ m x)) = powDA σ m (khat σ m x) := by
    rw [← powDA_symA, symA_khat]
  change symA σ m (powK σ m (symA σ m (powDA σ m (khat σ m x)))) = _
  rw [h1]
  exact khat_d_khat σ m hx

theorem symSDR_K_eq_khat (m : ℕ) (x : LinearMap.range (symA σ m)) :
    ((symSDR σ m).K x : T R A m) = khat σ m x := by
  obtain ⟨_, y, rfl⟩ := x
  rw [hatK_coe]
  exact hatK_eq_khat σ m (symA_symA σ m y)

end SDR

end SRFormal
