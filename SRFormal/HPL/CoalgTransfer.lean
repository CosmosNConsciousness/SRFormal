/-
# The perturbed data are coalgebra maps (P2 §6.6, sec:sdr-lift; `docs/HPLCoalgebra.md` §5)

P2: "… and the perturbed data $i_\delta,p_\delta,K_\delta$ it returns are the $L_\infty$-morphisms
of \cite{Cattaneo2026}."

An `L∞`-morphism is a coalgebra map of the symmetric coalgebras that is also a chain map for the
codifferentials; the HPL (card 33, `SDR.Perturbation.perturbed`) gives the chain-map part. This
file proves the coalgebra part, for any coalgebra structure on the two sides of an SDR that has a
**number operator** in the sense of `HPL/NumberOp.lean`:

* `Δ_A`, `Δ_B` (reduced coproducts), with `î`, `p̂` coalgebra maps and `∂` a coderivation;
* an even coderivation `N` and an odd coderivation `D_K` with `N K̂ = K̂ N = D_K` (Lemma 1),
  `N î = 0`, `p̂ N = 0`;
* `H` with `N H = 1 − îp̂` on `A`, and `H₂` with `H₂ (N ⊗ 1 + 1 ⊗ N) = 1 − îp̂ ⊗ îp̂` on `A ⊗ A`
  (`N` is invertible off the `n = 0` summand);

and any perturbation `δ` that is an odd coderivation, with `δ D_K H` and `H₂ (D_K)₂ (δ)₂` locally
nilpotent (in P2, `δ` has no linear part and lowers the arity, while `D_K`, `H`, `H₂` keep it).
Then (`SDR.CoalgNumber`):

* **Prop A** (`iδ_coalg`): `Δ_A i_δ = (i_δ ⊗ i_δ) Δ_B`;
* **Prop B** (`pδ_coalg`): `Δ_B p_δ = (p_δ ⊗ p_δ) Δ_A`;
* **Prop C** (`dBδ_coder`): `∂_B^δ` is a coderivation, `Δ_B ∂_B^δ = (∂_B^δ ⊗ 1 + ε ⊗ ∂_B^δ) Δ_B`.

The proofs are by operators, not by the partition formula of `HPLCoalgebra.md`: the defect
`X = Δ_A i_δ − (i_δ ⊗ i_δ)Δ_B` satisfies `(N ⊗ 1 + 1 ⊗ N) X = −(D_K)₂(δ)₂ X` and
`(îp̂ ⊗ îp̂) X = 0`, so `X = −H₂(D_K)₂(δ)₂ X`, and nilpotence gives `X = 0`. Dually
`Y = Δ_B p_δ − (p_δ ⊗ p_δ)Δ_A` satisfies `Y (N + δ D_K) = 0` and `Y îp̂ = 0`, so
`Y = −Y δ D_K H = 0`. Signs: `f ⊗ 1 + ε ⊗ f` for odd `f` (`oddExt`), with `ε = (−1)^deg`.
No characteristic assumption is needed here; characteristic `0` enters through `H`, `H₂`.
-/
import SRFormal.HPL.NumberOp

namespace SRFormal

open LinearMap TensorProduct

universe u

section Ext

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `f ⊗ 1 + ε ⊗ f`: an odd `f` extended to `M ⊗ M` with the Koszul sign. -/
noncomputable def oddExt (ε f : M →ₗ[R] M) : M ⊗[R] M →ₗ[R] M ⊗[R] M :=
  TensorProduct.map f LinearMap.id + TensorProduct.map ε f

/-- `f ⊗ 1 + 1 ⊗ f`: an even `f` extended to `M ⊗ M`. -/
noncomputable def evenExt (f : M →ₗ[R] M) : M ⊗[R] M →ₗ[R] M ⊗[R] M :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f

@[simp] theorem oddExt_tmul (ε f : M →ₗ[R] M) (x y : M) :
    oddExt ε f (x ⊗ₜ y) = f x ⊗ₜ y + ε x ⊗ₜ f y := by
  simp [oddExt]

@[simp] theorem evenExt_tmul (f : M →ₗ[R] M) (x y : M) :
    evenExt f (x ⊗ₜ y) = f x ⊗ₜ y + x ⊗ₜ f y := by
  simp [evenExt]

/-- If `T y = −y` and some power of `T` kills `y`, then `y = 0`. -/
theorem eq_zero_of_neg_fixed (T : Module.End R M) {y : M} (hy : T y = -y)
    (hT : ∃ n, (T ^ n) y = 0) : y = 0 := by
  have key : ∀ n : ℕ, (T ^ n) y = (-1 : R) ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, hy, map_neg, ih, pow_succ, mul_smul, neg_one_smul, smul_neg]
  obtain ⟨n, hn⟩ := hT
  rw [key n] at hn
  have := congrArg (fun z => (-1 : R) ^ n • z) hn
  simpa [smul_smul, ← mul_pow] using this

/-- If `Y = −Y ∘ T` and `T` is locally nilpotent, then `Y = 0`. -/
theorem eq_zero_of_comp_neg {N : Type*} [AddCommGroup N] [Module R N] (Y : M →ₗ[R] N)
    (T : Module.End R M) (hY : ∀ x, Y x = -Y (T x)) (hT : ∀ x, ∃ n, (T ^ n) x = 0) : Y = 0 := by
  have key : ∀ (n : ℕ) x, Y x = (-1 : R) ^ n • Y ((T ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [ih x, hY ((T ^ n) x), pow_succ' T, mul_apply_eq_comp, pow_succ, mul_smul,
        neg_one_smul]
  ext x
  obtain ⟨n, hn⟩ := hT x
  rw [key n x, hn, map_zero, smul_zero, LinearMap.zero_apply]

end Ext

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- **A coalgebra structure with a number operator** on the two sides of a signed SDR: reduced
coproducts `Δ_A`, `Δ_B` with `î`, `p̂` coalgebra maps and `∂` a coderivation; the number operator
`N` (an even coderivation) and `D_K` (an odd coderivation) with `N K = K N = D_K` (Lemma 1,
`SDR.khat_numOp`, `SDR.numOp_khat`), `N î = 0`, `p̂ N = 0`; and inverses `H` of `N` on `A` and
`H₂` of `N ⊗ 1 + 1 ⊗ N` on `A ⊗ A`, off the `n = 0` summands. -/
structure SDR.CoalgNumber {S : SDR dA dB} (σ : S.Sign) where
  ΔA : A →ₗ[R] A ⊗[R] A
  ΔB : B →ₗ[R] B ⊗[R] B
  N : A →ₗ[R] A
  DK : A →ₗ[R] A
  H : A →ₗ[R] A
  H₂ : A ⊗[R] A →ₗ[R] A ⊗[R] A
  i_coalg : ∀ b, ΔA (S.i b) = TensorProduct.map S.i S.i (ΔB b)
  p_coalg : ∀ x, ΔB (S.p x) = TensorProduct.map S.p S.p (ΔA x)
  d_coder : ∀ x, ΔA (dA x) = oddExt σ.εA dA (ΔA x)
  N_coder : ∀ x, ΔA (N x) = evenExt N (ΔA x)
  DK_coder : ∀ x, ΔA (DK x) = oddExt σ.εA DK (ΔA x)
  εA_DK : ∀ x, σ.εA (DK x) = -DK (σ.εA x)
  N_K : ∀ x, N (S.K x) = DK x
  K_N : ∀ x, S.K (N x) = DK x
  N_i : ∀ b, N (S.i b) = 0
  p_N : ∀ x, S.p (N x) = 0
  N_H : ∀ x, N (H x) = x - S.i (S.p x)
  H₂_N : ∀ y, H₂ (evenExt N y) = y - TensorProduct.map (S.i ∘ₗ S.p) (S.i ∘ₗ S.p) y

namespace SDR.Perturbation

variable {S : SDR dA dB} (P : S.Perturbation)

/-- `δ i_δ = 𝒜 i`. -/
theorem δ_iδ (b : B) : P.δ (P.iδ b) = P.Aop (S.i b) := by
  rw [P.iδ_apply, map_sub, ← P.A1 (S.i b)]; abel

/-- **`i_δ = î − K̂ δ i_δ`**, the fixed-point form. -/
theorem iδ_fix (b : B) : P.iδ b = S.i b - S.K (P.δ (P.iδ b)) := by
  rw [P.δ_iδ]; rfl

theorem p_iδ (b : B) : S.p (P.iδ b) = b := by
  simp [S.p_i_apply, S.p_K_apply]

/-- `p_δ δ K = p 𝒜 K`. -/
theorem pδ_δK (x : A) : P.pδ (P.δ (S.K x)) = S.p (P.Aop (S.K x)) := by
  have h := congrArg S.p (P.A2 (S.K x))
  rw [map_add] at h
  rw [P.pδ_apply, ← h]; abel

/-- **`p_δ = p̂ − p_δ δ K̂`**, the fixed-point form. -/
theorem pδ_fix (x : A) : P.pδ x = S.p x - P.pδ (P.δ (S.K x)) := by
  rw [P.pδ_δK]; rfl

/-- `p_δ K̂ = 0` (`HPLCoalgebra.md`, Lemma 2). -/
theorem pδ_K (x : A) : P.pδ (S.K x) = 0 := by
  simp [S.p_K_apply, S.K_K_apply]

theorem pδ_i (b : B) : P.pδ (S.i b) = b := by
  simp [S.p_i_apply, S.K_i_apply]

/-- `∂_B^δ = p̂ (∂ + δ) i_δ`. -/
theorem dBδ_eq_p (b : B) : P.dBδ b = S.p (dA (P.iδ b)) + S.p (P.δ (P.iδ b)) := by
  rw [P.dBδ_apply, ← S.p_chain_apply, p_iδ, δ_iδ]

end SDR.Perturbation

namespace SDR.CoalgNumber

variable {S : SDR dA dB} {σ : S.Sign} (C : SDR.CoalgNumber σ) (P : S.Perturbation)

/-! ### Prop A: `i_δ` is a coalgebra map -/

theorem N_iδ (b : B) : C.N (P.iδ b) = -C.DK (P.δ (P.iδ b)) := by
  conv_lhs => rw [P.iδ_fix]
  rw [map_sub, C.N_i, C.N_K, zero_sub]

theorem DK_iδ (b : B) : C.DK (P.iδ b) = 0 := by
  rw [← C.N_K, P.K_iδ, map_zero]

theorem DK_ε_iδ (b : B) : C.DK (σ.εA (P.iδ b)) = 0 := by
  have := C.εA_DK (P.iδ b)
  rw [C.DK_iδ, map_zero, zero_eq_neg] at this
  exact this

/-- `(N ⊗ 1 + 1 ⊗ N)(i_δ ⊗ i_δ) = −(D_K)₂(δ)₂(i_δ ⊗ i_δ)`. -/
theorem evenExt_map_iδ (z : B ⊗[R] B) :
    evenExt C.N (TensorProduct.map P.iδ P.iδ z) =
      -oddExt σ.εA C.DK (oddExt σ.εA P.δ (TensorProduct.map P.iδ P.iδ z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp only [TensorProduct.map_tmul, evenExt_tmul, oddExt_tmul, map_add, C.N_iδ, C.DK_iδ,
      C.DK_ε_iδ, σ.εA_sq, neg_tmul, tmul_neg, tmul_zero, zero_tmul, add_zero, zero_add,
      neg_add_rev]
    abel
  | add z w hz hw => simp only [map_add, hz, hw, neg_add_rev]; abel

/-- **Prop A**: `Δ_A i_δ = (i_δ ⊗ i_δ) Δ_B`, given that `H₂ (D_K)₂ (δ)₂` is locally nilpotent and
`δ` is an odd coderivation. -/
theorem iδ_coalg (δ_coder : ∀ x, C.ΔA (P.δ x) = oddExt σ.εA P.δ (C.ΔA x))
    (nil : ∀ y, ∃ n, ((C.H₂ ∘ₗ oddExt σ.εA C.DK ∘ₗ oddExt σ.εA P.δ) ^ n) y = 0) (b : B) :
    C.ΔA (P.iδ b) = TensorProduct.map P.iδ P.iδ (C.ΔB b) := by
  set y := C.ΔA (P.iδ b) - TensorProduct.map P.iδ P.iδ (C.ΔB b) with hy
  have hNy : evenExt C.N y = -oddExt σ.εA C.DK (oddExt σ.εA P.δ y) := by
    rw [hy, map_sub, ← C.N_coder, C.N_iδ, map_neg, C.DK_coder, δ_coder, C.evenExt_map_iδ P,
      map_sub, map_sub]
    abel
  have hPi : TensorProduct.map (S.i ∘ₗ S.p) (S.i ∘ₗ S.p) y = 0 := by
    have h1 : ∀ z : B ⊗[R] B, TensorProduct.map (S.i ∘ₗ S.p) (S.i ∘ₗ S.p)
        (TensorProduct.map P.iδ P.iδ z) = TensorProduct.map S.i S.i z := by
      intro z
      rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
      congr 2 <;> exact LinearMap.ext fun c => by simp only [LinearMap.comp_apply, P.p_iδ]
    have h2 : TensorProduct.map (S.i ∘ₗ S.p) (S.i ∘ₗ S.p) (C.ΔA (P.iδ b)) =
        C.ΔA (S.i b) := by
      rw [TensorProduct.map_comp, LinearMap.comp_apply, ← C.p_coalg, ← C.i_coalg, P.p_iδ]
    rw [hy, map_sub, h1, h2, C.i_coalg, sub_self]
  have hfix : (C.H₂ ∘ₗ oddExt σ.εA C.DK ∘ₗ oddExt σ.εA P.δ) y = -y := by
    have := C.H₂_N y
    rw [hPi, sub_zero, hNy, map_neg] at this
    simp only [LinearMap.comp_apply]
    exact neg_eq_iff_eq_neg.mp this
  have := eq_zero_of_neg_fixed _ hfix (nil y)
  rw [hy, sub_eq_zero] at this
  exact this

/-! ### Prop B: `p_δ` is a coalgebra map -/

theorem pδ_N (x : A) : P.pδ (C.N x) = -P.pδ (P.δ (C.DK x)) := by
  rw [P.pδ_fix, C.p_N, ← C.K_N, zero_sub]

theorem pδ_DK (x : A) : P.pδ (C.DK x) = 0 := by
  rw [← C.K_N, P.pδ_K]

/-- `(p_δ ⊗ p_δ)(N ⊗ 1 + 1 ⊗ N) = −(p_δ ⊗ p_δ)(δ)₂(D_K)₂`. -/
theorem map_pδ_evenExt (z : A ⊗[R] A) :
    TensorProduct.map P.pδ P.pδ (evenExt C.N z) =
      -TensorProduct.map P.pδ P.pδ (oddExt σ.εA P.δ (oddExt σ.εA C.DK z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp only [TensorProduct.map_tmul, evenExt_tmul, oddExt_tmul, map_add, C.pδ_N, C.pδ_DK,
      C.εA_DK, map_neg, σ.εA_sq, neg_tmul, tmul_neg, tmul_zero, zero_tmul, neg_zero, add_zero,
      zero_add, neg_add_rev]
    abel
  | add z w hz hw => simp only [map_add, hz, hw, neg_add_rev]; abel

/-- **Prop B**: `Δ_B p_δ = (p_δ ⊗ p_δ) Δ_A`, given that `δ D_K H` is locally nilpotent and `δ`
is an odd coderivation. -/
theorem pδ_coalg (δ_coder : ∀ x, C.ΔA (P.δ x) = oddExt σ.εA P.δ (C.ΔA x))
    (nil : ∀ x, ∃ n, ((P.δ ∘ₗ C.DK ∘ₗ C.H) ^ n) x = 0) (x : A) :
    C.ΔB (P.pδ x) = TensorProduct.map P.pδ P.pδ (C.ΔA x) := by
  set Y : A →ₗ[R] B ⊗[R] B := C.ΔB ∘ₗ P.pδ - TensorProduct.map P.pδ P.pδ ∘ₗ C.ΔA with hY
  have hYN : ∀ x, Y (C.N x) = -Y (P.δ (C.DK x)) := by
    intro x
    simp only [hY, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [C.pδ_N, map_neg, C.N_coder, C.map_pδ_evenExt P, δ_coder, C.DK_coder]
    abel
  have hYPi : ∀ x, Y (S.i (S.p x)) = 0 := by
    intro x
    simp only [hY, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [P.pδ_i, C.i_coalg, ← LinearMap.comp_apply (TensorProduct.map P.pδ P.pδ),
      ← TensorProduct.map_comp]
    have : P.pδ ∘ₗ S.i = LinearMap.id := LinearMap.ext fun b => by simp [P.pδ_i b]
    rw [this, TensorProduct.map_id, LinearMap.id_apply, sub_self]
  have hYT : ∀ x, Y x = -Y ((P.δ ∘ₗ C.DK ∘ₗ C.H) x) := by
    intro x
    have hx : x = S.i (S.p x) + C.N (C.H x) := by rw [C.N_H]; abel
    conv_lhs => rw [hx]
    rw [map_add, hYPi, zero_add, hYN]
    rfl
  have h0 := eq_zero_of_comp_neg Y _ hYT nil
  have := LinearMap.congr_fun h0 x
  simp only [hY, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    sub_eq_zero] at this
  exact this

/-! ### Prop C: `∂_B^δ` is a coderivation -/

/-- **Prop C**: `Δ_B ∂_B^δ = (∂_B^δ ⊗ 1 + ε ⊗ ∂_B^δ) Δ_B`, given Prop A's hypotheses. -/
theorem dBδ_coder (δ_coder : ∀ x, C.ΔA (P.δ x) = oddExt σ.εA P.δ (C.ΔA x))
    (nil : ∀ y, ∃ n, ((C.H₂ ∘ₗ oddExt σ.εA C.DK ∘ₗ oddExt σ.εA P.δ) ^ n) y = 0) (b : B) :
    C.ΔB (P.dBδ b) = oddExt σ.εB P.dBδ (C.ΔB b) := by
  have hpε : ∀ a, S.p (σ.εA (P.iδ a)) = σ.εB a := fun a => by rw [← σ.εB_p, P.p_iδ]
  have key : ∀ z : B ⊗[R] B,
      TensorProduct.map S.p S.p (oddExt σ.εA dA (TensorProduct.map P.iδ P.iδ z) +
        oddExt σ.εA P.δ (TensorProduct.map P.iδ P.iδ z)) = oddExt σ.εB P.dBδ z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [TensorProduct.map_tmul, oddExt_tmul, map_add, P.p_iδ, hpε, P.dBδ_eq_p,
        add_tmul, tmul_add]
      abel
    | add z w hz hw => simp only [map_add] at hz hw ⊢; rw [← hz, ← hw]; abel
  rw [P.dBδ_eq_p, ← map_add, C.p_coalg, map_add, C.d_coder, δ_coder, C.iδ_coalg P δ_coder nil, key]

end SDR.CoalgNumber

/-! ### The hypotheses, componentwise, for P2's `Sym`

For P2's data each field of `SDR.CoalgNumber` holds on the `(p, q)`-components of the tensor
coalgebra (deconcatenation), with `N = numOp`, `D_K = DK`, `H = hOp` (`HPL/NumberOp.lean`) and
`H₂ = H2op`; Lemma 1 (`khat_numOp`, `numOp_khat`) holds on symmetric tensors. -/

namespace SDR

open TensorPow

variable {R : Type u} [Field R] [CharZero R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign)

set_option linter.unusedSectionVars false

variable (S) in
theorem selA_selA (m : ℕ) (s t : Finset (Fin m)) (x : T R A m) :
    selA S m s (selA S m t x) = if s = t then selA S m s x else 0 := by
  have := LinearMap.congr_fun (selA_comp S m s t) x
  rw [LinearMap.comp_apply] at this
  rw [this]; split_ifs <;> rfl

variable (S) in
theorem selSum_selA (m : ℕ) (c : ℕ → R) (t : Finset (Fin m)) (x : T R A m) :
    selSum S m c (selA S m t x) = c t.card • selA S m t x := by
  have := LinearMap.congr_fun (selSum_comp_selA S m c t) x
  rwa [LinearMap.comp_apply] at this

variable (S) in
theorem selA_empty_pw_i (m : ℕ) : selA S m ∅ ∘ₗ pw m S.i = pw m S.i := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [sel_tprod, S.p_i_apply]

variable (S) in
theorem pw_p_selA_empty (m : ℕ) : pw m S.p ∘ₗ selA S m ∅ = pw m S.p := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [sel_tprod, S.p_i_apply]

variable (S) in
/-- `N î = 0`. -/
theorem numOp_pw_i (m : ℕ) : numOp S m ∘ₗ pw m S.i = 0 := by
  rw [← selA_empty_pw_i S m, ← LinearMap.comp_assoc, selSum_comp_selA]; simp

variable (S) in
/-- `p̂ N = 0`. -/
theorem pw_p_numOp (m : ℕ) : pw m S.p ∘ₗ numOp S m = 0 := by
  rw [← pw_p_selA_empty S m, LinearMap.comp_assoc, selA_comp_selSum]; simp

/-- `f^{⊗(p+q)}` is a coalgebra map of the deconcatenation coproduct (`î`, `p̂`). -/
theorem pw_deconcat {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p q : ℕ) (f : M →ₗ[R] N) :
    deconcat p q ∘ₗ pw (p + q) f = TensorProduct.map (pw p f) (pw q f) ∘ₗ deconcat p q := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp [deconcat_tprod]

variable (S) in
/-- `N` is an even coderivation. -/
theorem numOp_deconcat (p q : ℕ) :
    deconcat p q ∘ₗ numOp S (p + q) =
      (TensorProduct.map (numOp S p) LinearMap.id + TensorProduct.map LinearMap.id (numOp S q)) ∘ₗ
        deconcat p q := by
  rw [← kSum_id_u S (p + q), ← kSum_id_u S p, ← kSum_id_u S q, kSum_deconcat]
  have : pw p (LinearMap.id : A →ₗ[R] A) = LinearMap.id := by
    unfold pw; exact PiTensorProduct.map_id
  rw [this]

/-- `D_K` is an odd coderivation. -/
theorem DK_deconcat (p q : ℕ) :
    deconcat p q ∘ₗ DK σ (p + q) =
      (TensorProduct.map (DK σ p) LinearMap.id + TensorProduct.map (pw p σ.εA) (DK σ q)) ∘ₗ
        deconcat p q :=
  kSum_deconcat p q _ _

/-- `D_K` is odd: `ε^{⊗m} D_K = −D_K ε^{⊗m}`. -/
theorem pw_ε_DK (m : ℕ) : pw m σ.εA ∘ₗ DK σ m = -(DK σ m ∘ₗ pw m σ.εA) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.neg_apply, DK,
    kSum_tprod, map_sum, pw_tprod, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply tprod_neg_of k
  · simp [slot_self, σ.εA_K]
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [slot_lt _ _ _ h]
    · simp [slot_gt _ _ _ h]

variable (S) in
/-- `H₂ = Σ_{s,t} (|s| + |t|)⁻¹ sel s ⊗ sel t` on `A^{⊗p} ⊗ A^{⊗q}`. -/
noncomputable def H2op (p q : ℕ) : T R A p ⊗[R] T R A q →ₗ[R] T R A p ⊗[R] T R A q :=
  ∑ s : Finset (Fin p), ∑ t : Finset (Fin q),
    (((s.card + t.card : ℕ) : R)⁻¹) • TensorProduct.map (selA S p s) (selA S q t)

variable (S) in
theorem H2op_sel (p q : ℕ) (s : Finset (Fin p)) (t : Finset (Fin q)) (x : T R A p)
    (y : T R A q) :
    H2op S p q (selA S p s x ⊗ₜ selA S q t y) =
      (((s.card + t.card : ℕ) : R)⁻¹) • (selA S p s x ⊗ₜ selA S q t y) := by
  classical
  simp only [H2op, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul, selA_selA]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'; simp [ht']
  · simp
  · intro s' _ hs'; simp [hs']
  · simp

variable (S) in
theorem sum_map_selA (p q : ℕ) :
    ∑ s : Finset (Fin p), ∑ t : Finset (Fin q), TensorProduct.map (selA S p s) (selA S q t) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  have hx : ∑ s : Finset (Fin p), selA S p s x = x := by
    rw [← LinearMap.sum_apply, sum_selA]; rfl
  have hy : ∑ t : Finset (Fin q), selA S q t y = y := by
    rw [← LinearMap.sum_apply, sum_selA]; rfl
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  conv_rhs => rw [← hx, ← hy]
  rw [TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum]

variable (S) in
/-- **`H₂ (N ⊗ 1 + 1 ⊗ N) = 1 − îp̂ ⊗ îp̂`** on `A^{⊗p} ⊗ A^{⊗q}`. -/
theorem H2op_evenExt (p q : ℕ) :
    H2op S p q ∘ₗ
        (TensorProduct.map (numOp S p) LinearMap.id + TensorProduct.map LinearMap.id (numOp S q)) =
      LinearMap.id - TensorProduct.map (pw p (S.i ∘ₗ S.p)) (pw q (S.i ∘ₗ S.p)) := by
  classical
  set E := TensorProduct.map (numOp S p) LinearMap.id + TensorProduct.map LinearMap.id (numOp S q)
  have hM : ∀ s t, (H2op S p q ∘ₗ E) ∘ₗ TensorProduct.map (selA S p s) (selA S q t) =
      (LinearMap.id - TensorProduct.map (pw p (S.i ∘ₗ S.p)) (pw q (S.i ∘ₗ S.p))) ∘ₗ
        TensorProduct.map (selA S p s) (selA S q t) := by
    intro s t
    apply TensorProduct.ext'
    intro x y
    simp only [E, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, selSum_selA, ← selA_empty, selA_selA,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, map_smul, H2op_sel,
      smul_smul]
    by_cases h : s = ∅ ∧ t = ∅
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have hn : ((s.card + t.card : ℕ) : R) ≠ 0 := by
        rw [Nat.cast_ne_zero]; intro h0
        exact h ⟨Finset.card_eq_zero.1 (by omega), Finset.card_eq_zero.1 (by omega)⟩
      have hst : ¬ (∅ = s ∧ ∅ = t) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      rw [← Nat.cast_add, mul_inv_cancel₀ hn, one_smul]
      by_cases hs : ∅ = s
      · have ht : ¬ ∅ = t := fun ht => hst ⟨hs, ht⟩
        simp [ht]
      · simp [hs]
  calc H2op S p q ∘ₗ E
      = (H2op S p q ∘ₗ E) ∘ₗ ∑ s : Finset (Fin p), ∑ t : Finset (Fin q),
          TensorProduct.map (selA S p s) (selA S q t) := by rw [sum_map_selA, LinearMap.comp_id]
    _ = ∑ s : Finset (Fin p), ∑ t : Finset (Fin q),
          (H2op S p q ∘ₗ E) ∘ₗ TensorProduct.map (selA S p s) (selA S q t) := by
        simp only [comp_fsum]
    _ = ∑ s : Finset (Fin p), ∑ t : Finset (Fin q),
          (LinearMap.id - TensorProduct.map (pw p (S.i ∘ₗ S.p)) (pw q (S.i ∘ₗ S.p))) ∘ₗ
            TensorProduct.map (selA S p s) (selA S q t) := by simp only [hM]
    _ = _ := by simp only [← comp_fsum]; rw [sum_map_selA, LinearMap.comp_id]

end SDR

end SRFormal
