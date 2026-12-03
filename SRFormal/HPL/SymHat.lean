/-
# The lifted retract on `Ŝ(A[1]) = Π_m Sym^m(A[1])`, and the HPL on it (P2 §6.6, sec:sdr-lift)

P2: "Let $(A,B,i,p,K)$ be a strong deformation retract … over a field of characteristic zero, and
write $\hat S(A[1]) := \prod_{m\geq0}\mathrm{Sym}^{m}(A[1])$ … Then $\hat S(i)$, $\hat S(p)$,
$\hat K$ … form a strong deformation retract of $\hat S(A[1])$ onto $\hat S(B[1])$, after
replacing $\hat K$ by $\hat K\,\partial\,\hat K$ if necessary to secure $\hat K^{2}=0$."

Here, for a signed SDR (the involutions `ε = (−1)^deg` on `A[1]` and `B[1]`) over a field of
characteristic `0`:

* `powEquivariant`: the Koszul-signed `S_m` action (`HPL/Koszul.lean`) commutes with `∂_m`,
  `i^{⊗m}` and `p^{⊗m}` of the tensor-power SDR (`HPL/TensorPow.lean`);
* `symSDR m`: the SDR on `Sym^m(A[1])` (the invariants, the range of the symmetrizer
  `π_m = (1/m!) Σ_σ σ`), with `K̂ = π_m K_m ι_m` after `K̂ ↦ K̂∂K̂` (`SDR.avgSDR`, card 53's
  `SDR.ofNoKK`);
* `SDR.pi`: products of SDRs; `hatSDR`: the SDR on `Π_m Sym^m(A[1])` onto `Π_m Sym^m(B[1])`;
* `hatPerturbed`: the HPL on `Ŝ(A[1])^κ = ℕ → Ŝ(A[1])`, for any linear `δ` with `(∂̂ + δ)² = 0`
  raising the `κ`-filtration by one (the coderivation of `Σ_{k≥2} κ^{k−1} ℓ_k` is such a `δ`).
-/
import SRFormal.HPL.Koszul
import SRFormal.HPL.Filtration

namespace SRFormal

open LinearMap TensorPow Koszul

universe u

/-! ### Products of SDRs -/

namespace SDR

variable {R : Type u} [CommRing R] {ι : Type*}
variable {A B : ι → Type*} [∀ m, AddCommGroup (A m)] [∀ m, Module R (A m)]
  [∀ m, AddCommGroup (B m)] [∀ m, Module R (B m)]
variable {dA : ∀ m, A m →ₗ[R] A m} {dB : ∀ m, B m →ₗ[R] B m}

/-- **The product of a family of SDRs**, componentwise. -/
def pi (S : ∀ m, SDR (dA m) (dB m)) :
    SDR (LinearMap.piMap dA) (LinearMap.piMap dB) where
  i := LinearMap.piMap fun m => (S m).i
  p := LinearMap.piMap fun m => (S m).p
  K := LinearMap.piMap fun m => (S m).K
  dA_sq := LinearMap.ext fun x => funext fun m => by simp [(S m).dA_sq_apply]
  dB_sq := LinearMap.ext fun x => funext fun m => by simp [(S m).dB_sq_apply]
  i_chain := LinearMap.ext fun x => funext fun m => by simp [(S m).i_chain_apply]
  p_chain := LinearMap.ext fun x => funext fun m => by simp [(S m).p_chain_apply]
  p_i := LinearMap.ext fun x => funext fun m => by simp [(S m).p_i_apply]
  homotopy := LinearMap.ext fun x => funext fun m => by simp [(S m).homotopy_apply]
  K_i := LinearMap.ext fun x => funext fun m => by simp [(S m).K_i_apply]
  p_K := LinearMap.ext fun x => funext fun m => by simp [(S m).p_K_apply]
  K_K := LinearMap.ext fun x => funext fun m => by simp [(S m).K_K_apply]

end SDR

/-! ### `Sym^m` and `Ŝ` -/

section Sym

variable {R : Type u} [Field R] [CharZero R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB} (σ : S.Sign)

/-- `2` is invertible in characteristic `0`. -/
noncomputable instance invertibleTwoOfCharZero : Invertible (2 : R) :=
  invertibleOfNonzero two_ne_zero

namespace SDR

/-- The Koszul-signed action on `A^{⊗m}` and `B^{⊗m}`. -/
noncomputable abbrev rhoA (m : ℕ) := rho (m := m) σ.εA σ.εA_sq
noncomputable abbrev rhoB (m : ℕ) := rho (m := m) σ.εB σ.εB_sq

/-- **The symmetric group action commutes with `∂_m`, `i^{⊗m}` and `p^{⊗m}`.** -/
theorem powEquivariant (m : ℕ) : (powSDR σ m).Equivariant (rhoA σ m) (rhoB σ m) where
  dA_ρ g x := LinearMap.congr_fun (kSum_rho σ.εA_sq σ.εA_d g) x
  dB_ρ g y := LinearMap.congr_fun (kSum_rho σ.εB_sq σ.εB_d g) y
  i_ρ g y := LinearMap.congr_fun
    (pw_rho σ.εB_sq σ.εA_sq S.i (fun b => (σ.εA_i b).symm) g) y
  p_ρ g x := LinearMap.congr_fun
    (pw_rho σ.εA_sq σ.εB_sq S.p (fun a => (σ.εB_p a).symm) g) x

/-- `m!` as a unit. -/
noncomputable def factUnit (m : ℕ) : Rˣ :=
  Units.mk0 (Fintype.card (Equiv.Perm (Fin m)) : R) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The symmetrizer `(1/m!) Σ_σ σ` on `A^{⊗m}`; its range is `Sym^m`. -/
noncomputable abbrev symA (m : ℕ) := avg (factUnit (R := R) m) (rhoA σ m)
noncomputable abbrev symB (m : ℕ) := avg (factUnit (R := R) m) (rhoB σ m)

/-- **The SDR on `Sym^m(A[1])` onto `Sym^m(B[1])`**: `Ŝ(i)`, `Ŝ(p)` and `K̂ = π_m K_m ι_m` on the
`m`-th component, with `K̂ ↦ K̂∂K̂`. -/
noncomputable def symSDR (m : ℕ) :=
  avgSDR (powEquivariant σ m) (u := factUnit (R := R) m) rfl

/-- The homotopy on `Sym^m`, unfolded: `K̂∂̂K̂` with `K̂ = π_m K_m ι_m` (as tensors). -/
theorem symSDR_K_coe (m : ℕ) (x : LinearMap.range (symA σ m)) :
    ((symSDR σ m).K x : T R A m) = symA σ m (powK σ m (symA σ m (powDA σ m
      (symA σ m (powK σ m (x : T R A m)))))) := rfl

/-- The differential of `Ŝ(A[1])`, componentwise. -/
noncomputable abbrev hatDA :=
  LinearMap.piMap fun m => conjD (LinearMap.rangeRestrict (symA σ m))
    (LinearMap.range (symA σ m)).subtype (powDA σ m)
noncomputable abbrev hatDB :=
  LinearMap.piMap fun m => conjD (LinearMap.rangeRestrict (symB σ m))
    (LinearMap.range (symB σ m)).subtype (powDB σ m)

/-- **The lifted SDR on `Ŝ(A[1]) = Π_m Sym^m(A[1])` onto `Ŝ(B[1])`** (P2 §6.6), with `K̂² = 0`. -/
noncomputable def hatSDR : SDR (hatDA σ) (hatDB σ) :=
  SDR.pi fun m => symSDR σ m

/-- `K̂² = 0` on `Ŝ(A[1])`. -/
theorem hat_KK : (hatSDR σ).K ∘ₗ (hatSDR σ).K = 0 := (hatSDR σ).K_K

/-- **The HPL on `Ŝ(A[1])`** (coefficientwise in `κ`): for a linear `δ` on `ℕ → Ŝ(A[1])` raising
the `κ`-filtration by one with `(∂̂ + δ)² = 0`, the perturbed data form an SDR. P2's `δ`, the
coderivation of `Σ_{k≥2} κ^{k−1} ℓ_k`, is such a map when the `L_∞` relations hold. -/
noncomputable def hatPerturbed (δ : (ℕ → ∀ m, LinearMap.range (symA σ m)) →ₗ[R]
      (ℕ → ∀ m, LinearMap.range (symA σ m)))
    (hδ : RaisesBy δ 1) (sq : (SRFormal.ext (hatDA σ) + δ) ∘ₗ (SRFormal.ext (hatDA σ) + δ) = 0) :=
  (filteredPerturbation (hatSDR σ).ext (ext_raises _) δ hδ sq).perturbed

end SDR

end Sym

end SRFormal
