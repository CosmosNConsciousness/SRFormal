/-
# Lifting the SDR to tensor powers (P2 §6.6, sec:sdr-lift)

* `SDR.ofNoKK`: if `(i, p, K)` satisfies (SDR1), (SDR2), `Ki = 0` and `pK = 0`, then replacing `K` by
  `K ∂ K` also gives `K² = 0` ("after replacing K̂ by K̂∂K̂ if necessary to secure K̂² = 0").
* `SDR.Sign`: a Koszul sign `ε = (−1)^deg` for an SDR (`ε² = 1`, `ε` anticommutes with `∂` and `K`,
  commutes with `i` and `p`). On tensor products the differential is `∂ ⊗ 1 + ε ⊗ ∂'`.
* `SDR.tensor`: the tensor product of two signed SDRs, by the telescoping identity
  `1 ⊗ 1 − ip ⊗ i'p' = (1 − ip) ⊗ 1 + ip ⊗ (1 − i'p')`:
  `i⊗ = i ⊗ i'`, `p⊗ = p ⊗ p'`, `K⊗ = K ⊗ 1 + ipε ⊗ K'`. It is again signed (`SDR.tensorSign`).
* `SignedSDR.pow`: iterating gives the SDR on `A^{⊗m}` onto `B^{⊗m}`, with
  `K̂ = Σ_{r+1+s=m} (ipε)^{⊗r} ⊗ K ⊗ 1^{⊗s}` (the paper's formula, with the Koszul signs written out).

The symmetrization to `Sym^m` over a field of characteristic `0`, and the cofree coalgebra and
coderivations, are not formalized (see `docs/Roadmap.md`).
-/
import SRFormal.HPL.Lemma

universe u

namespace SRFormal

open LinearMap TensorProduct

variable {R : Type u} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-! ### The replacement `K ↦ K∂K` -/

/-- **`K ↦ K∂K` secures `K² = 0`.** Data satisfying everything but `K² = 0` give an SDR with the
homotopy `K∂K`. -/
def SDR.ofNoKK (i : B →ₗ[R] A) (p : A →ₗ[R] B) (K : A →ₗ[R] A)
    (dA_sq : dA ∘ₗ dA = 0) (dB_sq : dB ∘ₗ dB = 0) (i_chain : dA ∘ₗ i = i ∘ₗ dB)
    (p_chain : dB ∘ₗ p = p ∘ₗ dA) (p_i : p ∘ₗ i = LinearMap.id)
    (homotopy : LinearMap.id - i ∘ₗ p = dA ∘ₗ K + K ∘ₗ dA) (K_i : K ∘ₗ i = 0)
    (p_K : p ∘ₗ K = 0) : SDR dA dB where
  i := i
  p := p
  K := K ∘ₗ dA ∘ₗ K
  dA_sq := dA_sq
  dB_sq := dB_sq
  i_chain := i_chain
  p_chain := p_chain
  p_i := p_i
  homotopy := LinearMap.ext fun x => by
    have h := fun y => LinearMap.congr_fun homotopy y
    have hd : ∀ y, dA (dA y) = 0 := fun y => by simpa using LinearMap.congr_fun dA_sq y
    have hi : ∀ b, K (i b) = 0 := fun b => by simpa using LinearMap.congr_fun K_i b
    have hp : ∀ y, p (K y) = 0 := fun y => by simpa using LinearMap.congr_fun p_K y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.add_apply] at h ⊢
    have e2 := h x
    have e3 := congrArg K (h (dA x))
    have e4 := congrArg dA (h (K x))
    simp only [map_sub, map_add, hd, map_zero, add_zero, zero_add, hp, hi] at e3 e4
    linear_combination (norm := module) e2 + e3 + e4
  K_i := LinearMap.ext fun b => by
    simpa using congrArg (K ∘ₗ dA) (LinearMap.congr_fun K_i b)
  p_K := LinearMap.ext fun x => by
    simpa using LinearMap.congr_fun p_K (dA (K x))
  K_K := LinearMap.ext fun x => by
    have h := fun y => LinearMap.congr_fun homotopy y
    have hd : ∀ y, dA (dA y) = 0 := fun y => by simpa using LinearMap.congr_fun dA_sq y
    have hi : ∀ b, K (i b) = 0 := fun b => by simpa using LinearMap.congr_fun K_i b
    have hp : ∀ y, p (K y) = 0 := fun y => by simpa using LinearMap.congr_fun p_K y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.zero_apply] at h ⊢
    -- `K∂K = K − KK∂` and `K∂K = K − ∂KK`
    have l1 : ∀ y, K (dA (K y)) = K y - K (K (dA y)) := fun y => by
      have := congrArg K (h y); simp only [map_sub, map_add, hi] at this
      linear_combination (norm := module) -this
    have l2 : ∀ y, K (dA (K y)) = K y - dA (K (K y)) := fun y => by
      have := h (K y); simp only [hp, map_zero, sub_zero] at this
      linear_combination (norm := module) -this
    rw [l1 (K (dA (K x)))]
    have hy : dA (K (dA (K x))) = dA (K x) := by rw [l2 x, map_sub, hd, sub_zero]
    rw [hy, sub_self]

/-! ### Signs and tensor products -/

/-- A Koszul sign for an SDR: `ε = (−1)^deg` on `A` and on `B`. -/
structure SDR.Sign (S : SDR dA dB) where
  εA : A →ₗ[R] A
  εB : B →ₗ[R] B
  εA_sq : ∀ x, εA (εA x) = x
  εB_sq : ∀ b, εB (εB b) = b
  εA_d : ∀ x, εA (dA x) = -dA (εA x)
  εB_d : ∀ b, εB (dB b) = -dB (εB b)
  εA_K : ∀ x, εA (S.K x) = -S.K (εA x)
  εA_i : ∀ b, εA (S.i b) = S.i (εB b)
  εB_p : ∀ x, εB (S.p x) = S.p (εA x)

variable {A' B' : Type*} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
variable {dA' : A' →ₗ[R] A'} {dB' : B' →ₗ[R] B'}

namespace SDR

variable {S : SDR dA dB} {S' : SDR dA' dB'} (σ : S.Sign) (σ' : S'.Sign)

/-- The differential `∂ ⊗ 1 + ε ⊗ ∂'` on `A ⊗ A'`. -/
def tensorD : A ⊗[R] A' →ₗ[R] A ⊗[R] A' :=
  TensorProduct.map dA LinearMap.id + TensorProduct.map σ.εA dA'
/-- The differential `∂ ⊗ 1 + ε ⊗ ∂'` on `B ⊗ B'`. -/
def tensorDB : B ⊗[R] B' →ₗ[R] B ⊗[R] B' :=
  TensorProduct.map dB LinearMap.id + TensorProduct.map σ.εB dB'
/-- `K⊗ = K ⊗ 1 + ipε ⊗ K'`. -/
def tensorK (S' : SDR dA' dB') : A ⊗[R] A' →ₗ[R] A ⊗[R] A' :=
  TensorProduct.map S.K LinearMap.id + TensorProduct.map (S.i ∘ₗ S.p ∘ₗ σ.εA) S'.K

omit [AddCommGroup B'] [Module R B'] in
@[simp] theorem tensorD_tmul (x : A) (y : A') :
    tensorD σ (dA' := dA') (x ⊗ₜ y) = dA x ⊗ₜ y + σ.εA x ⊗ₜ dA' y := rfl
omit [AddCommGroup A'] [Module R A'] in
@[simp] theorem tensorDB_tmul (x : B) (y : B') :
    tensorDB σ (dB' := dB') (x ⊗ₜ y) = dB x ⊗ₜ y + σ.εB x ⊗ₜ dB' y := rfl
@[simp] theorem tensorK_tmul (x : A) (y : A') :
    tensorK σ S' (x ⊗ₜ y) = S.K x ⊗ₜ y + S.i (S.p (σ.εA x)) ⊗ₜ S'.K y := rfl

/-- **The tensor product of two signed SDRs.** -/
def tensor : SDR (tensorD σ (dA' := dA')) (tensorDB σ (dB' := dB')) where
  i := TensorProduct.map S.i S'.i
  p := TensorProduct.map S.p S'.p
  K := tensorK σ S'
  dA_sq := TensorProduct.ext' fun x y => by
    simp [σ.εA_d, σ.εA_sq, S.dA_sq_apply, S'.dA_sq_apply, neg_tmul]
  dB_sq := TensorProduct.ext' fun x y => by
    simp [σ.εB_d, σ.εB_sq, S.dB_sq_apply, S'.dB_sq_apply, neg_tmul]
  i_chain := TensorProduct.ext' fun x y => by
    simp [σ.εA_i, S.i_chain_apply, S'.i_chain_apply]
  p_chain := TensorProduct.ext' fun x y => by
    simp [σ.εB_p, S.p_chain_apply, S'.p_chain_apply]
  p_i := TensorProduct.ext' fun x y => by simp [S.p_i_apply, S'.p_i_apply]
  homotopy := TensorProduct.ext' fun x y => by
    have h1 := congrArg (· ⊗ₜ[R] y) (S.homotopy_apply x)
    have h2 := congrArg (S.i (S.p x) ⊗ₜ[R] ·) (S'.homotopy_apply y)
    simp only [sub_tmul, add_tmul, tmul_sub, tmul_add] at h1 h2
    simp [σ.εA_K, σ.εA_d, σ.εA_i, σ.εB_p, σ.εA_sq, S.i_chain_apply,
      S.p_chain_apply, map_neg, neg_tmul]
    linear_combination (norm := module) h1 + h2
  K_i := TensorProduct.ext' fun x y => by
    simp [σ.εA_i, S.K_i_apply, S'.K_i_apply]
  p_K := TensorProduct.ext' fun x y => by
    simp [S.p_K_apply, S'.p_K_apply, S.p_i_apply]
  K_K := TensorProduct.ext' fun x y => by
    simp [σ.εA_K, S.K_K_apply, S'.K_K_apply, S.K_i_apply, S.p_K_apply]

/-- The tensor product is again signed, by `ε ⊗ ε'`. -/
def tensorSign : (tensor σ (S' := S')).Sign where
  εA := TensorProduct.map σ.εA σ'.εA
  εB := TensorProduct.map σ.εB σ'.εB
  εA_sq z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [σ.εA_sq, σ'.εA_sq]
    | add u v hu hv => simp only [map_add, hu, hv]
  εB_sq z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [σ.εB_sq, σ'.εB_sq]
    | add u v hu hv => simp only [map_add, hu, hv]
  εA_d z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [σ.εA_d, σ'.εA_d, σ.εA_sq, tmul_neg, neg_tmul]; abel
    | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  εB_d z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [σ.εB_d, σ'.εB_d, σ.εB_sq, tmul_neg, neg_tmul]; abel
    | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  εA_K z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp [tensor, σ.εA_K, σ'.εA_K, σ.εA_i, σ.εB_p, σ.εA_sq, tmul_neg, neg_tmul]; abel
    | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  εA_i z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [tensor, σ.εA_i, σ'.εA_i]
    | add u v hu hv => simp only [map_add, hu, hv]
  εB_p z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [tensor, σ.εB_p, σ'.εB_p]
    | add u v hu hv => simp only [map_add, hu, hv]

end SDR

/-! ### Tensor powers -/

/-- A signed SDR, bundled with its modules (so that tensor powers can be iterated). -/
structure SignedSDR (R : Type u) [CommRing R] where
  A : ModuleCat.{u} R
  B : ModuleCat.{u} R
  dA : A →ₗ[R] A
  dB : B →ₗ[R] B
  S : SDR dA dB
  σ : S.Sign

namespace SignedSDR

/-- The tensor product of two signed SDRs. -/
def tensor (X Y : SignedSDR R) : SignedSDR R where
  A := ModuleCat.of R (X.A ⊗[R] Y.A)
  B := ModuleCat.of R (X.B ⊗[R] Y.B)
  dA := SDR.tensorD X.σ (dA' := Y.dA)
  dB := SDR.tensorDB X.σ (dB' := Y.dB)
  S := SDR.tensor X.σ (S' := Y.S)
  σ := SDR.tensorSign X.σ Y.σ

/-- The unit: `R` with zero differential and the identity retract. -/
def unit (R : Type u) [CommRing R] : SignedSDR R where
  A := ModuleCat.of R R
  B := ModuleCat.of R R
  dA := 0
  dB := 0
  S := { i := LinearMap.id, p := LinearMap.id, K := 0, dA_sq := by simp, dB_sq := by simp,
         i_chain := by simp, p_chain := by simp, p_i := by simp, homotopy := by simp,
         K_i := by simp, p_K := by simp, K_K := by simp }
  σ := { εA := LinearMap.id, εB := LinearMap.id, εA_sq := fun _ => rfl, εB_sq := fun _ => rfl,
         εA_d := fun _ => by simp, εB_d := fun _ => by simp, εA_K := fun _ => by simp,
         εA_i := fun _ => rfl, εB_p := fun _ => rfl }

/-- **The tensor-power SDR**: `A^{⊗m}` retracts onto `B^{⊗m}`, with
`A^{⊗(m+1)} = A ⊗ A^{⊗m}`. -/
def pow (X : SignedSDR R) : ℕ → SignedSDR R
  | 0 => unit R
  | m + 1 => tensor X (pow X m)

/-- The homotopy on `A^{⊗(m+1)}` is `K ⊗ 1 + ipε ⊗ K_m`; unfolded, it is
`Σ_{r+1+s=m+1} (ipε)^{⊗r} ⊗ K ⊗ 1^{⊗s}`. -/
theorem pow_succ_K_tmul (X : SignedSDR R) (m : ℕ) (x : X.A) (y : (pow X m).A) :
    (pow X (m + 1)).S.K (x ⊗ₜ y) =
      X.S.K x ⊗ₜ y + X.S.i (X.S.p (X.σ.εA x)) ⊗ₜ (pow X m).S.K y := rfl

end SignedSDR

end SRFormal
