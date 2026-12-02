/-
# The symmetrization step of the lift to Ŝ(A[1]) (P2 §6.6, sec:sdr-lift)

P2 §sec:sdr-lift: "Since ∂, id and (ip)^{⊗m} commute with the symmetric group action, conjugating
by π_m and ι_m preserves this identity, together with the side conditions K̂Ŝ(i) = 0 and
Ŝ(p)K̂ = 0, which hold summand by summand from Ki = 0 and pK = 0. The replacement K̂ ↦ K̂∂K̂
preserves these identities and yields K̂² = 0."

Card 53 lifted an SDR to tensor powers (unsymmetrized, with Koszul signs). Here is the step from
there to the symmetric powers, in general:

* `SDR.conj`: an SDR `(A, B, i, p, K)` and retractions `ι_A, π_A` (of `A` onto `V_A`) and
  `ι_B, π_B` with `π ι = id`, whose idempotents `e = ι π` commute with `∂_A`, `∂_B`, `i` and `p`,
  give an SDR `(V_A, V_B, π_A i ι_B, π_B p ι_A, π_A K ι_A)`, after `K ↦ K∂K` (`SDR.ofNoKK`).
  `K` itself need not commute with `e`.
* `SDR.avg`: for a finite group `G` acting on `A` and `B` by linear maps that commute with
  `∂`, `i`, `p`, with `|G|` invertible in `R`, the averaging idempotents give such retractions onto
  their ranges. With `G = S_m` acting on the tensor-power SDR this is P2's
  `(Ŝ(i), Ŝ(p), K̂)` on `Sym^m`.

The symmetric group action on card 53's signed tensor powers (Koszul signs), and the product over
`m`, are not constructed.
-/
import SRFormal.HPL.Tensor

namespace SRFormal

open LinearMap

universe u

variable {R : Type u} [CommRing R]
variable {A B VA VB : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup VA] [Module R VA] [AddCommGroup VB] [Module R VB]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

namespace SDR

variable (S : SDR dA dB) (ιA : VA →ₗ[R] A) (πA : A →ₗ[R] VA) (ιB : VB →ₗ[R] B) (πB : B →ₗ[R] VB)

/-- The hypotheses of the symmetrization step: two retractions whose idempotents commute with the
differentials, `i` and `p`. -/
structure ConjData : Prop where
  πιA : ∀ v, πA (ιA v) = v
  πιB : ∀ v, πB (ιB v) = v
  dA_e : ∀ x, dA (ιA (πA x)) = ιA (πA (dA x))
  dB_e : ∀ y, dB (ιB (πB y)) = ιB (πB (dB y))
  i_e : ∀ y, S.i (ιB (πB y)) = ιA (πA (S.i y))
  p_e : ∀ x, S.p (ιA (πA x)) = ιB (πB (S.p x))

variable {S ιA πA ιB πB}

/-- The differential on `V_A`: `π_A ∂ ι_A`. -/
def conjD (πA : A →ₗ[R] VA) (ιA : VA →ₗ[R] A) (dA : A →ₗ[R] A) : VA →ₗ[R] VA := πA ∘ₗ dA ∘ₗ ιA

variable (h : ConjData S ιA πA ιB πB)
include h

/-- `π ∂ = ∂_V π`. -/
theorem ConjData.πd (x : A) : πA (dA x) = conjD πA ιA dA (πA x) := by
  simp only [conjD, LinearMap.comp_apply, h.dA_e, h.πιA]

theorem ConjData.dι (v : VA) : dA (ιA v) = ιA (conjD πA ιA dA v) := by
  simp only [conjD, LinearMap.comp_apply]
  conv_lhs => rw [← h.πιA v]
  rw [h.dA_e]

theorem ConjData.πdB (y : B) : πB (dB y) = conjD πB ιB dB (πB y) := by
  simp only [conjD, LinearMap.comp_apply, h.dB_e, h.πιB]

theorem ConjData.dιB (v : VB) : dB (ιB v) = ιB (conjD πB ιB dB v) := by
  simp only [conjD, LinearMap.comp_apply]
  conv_lhs => rw [← h.πιB v]
  rw [h.dB_e]

/-- **The conjugated SDR** `(π_A i ι_B, π_B p ι_A, π_A K ι_A)`, with `K ↦ K∂K`. -/
def conj : SDR (conjD πA ιA dA) (conjD πB ιB dB) :=
  SDR.ofNoKK (πA ∘ₗ S.i ∘ₗ ιB) (πB ∘ₗ S.p ∘ₗ ιA) (πA ∘ₗ S.K ∘ₗ ιA)
    (LinearMap.ext fun v => by
      have := LinearMap.congr_fun S.dA_sq (ιA v)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, conjD, h.dA_e, this,
        map_zero])
    (LinearMap.ext fun v => by
      have := LinearMap.congr_fun S.dB_sq (ιB v)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, conjD, h.dB_e, this,
        map_zero])
    (LinearMap.ext fun v => by
      have hc := fun y => LinearMap.congr_fun S.i_chain y
      simp only [LinearMap.comp_apply] at hc ⊢
      rw [← h.πd, hc, h.dιB])
    (LinearMap.ext fun v => by
      have hc := fun y => LinearMap.congr_fun S.p_chain y
      simp only [LinearMap.comp_apply] at hc ⊢
      rw [← h.πdB, hc, h.dι])
    (LinearMap.ext fun v => by
      have hc := fun y => LinearMap.congr_fun S.p_i y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hc ⊢
      simp only [h.p_e, hc, h.πιB])
    (LinearMap.ext fun v => by
      have hc := fun y => LinearMap.congr_fun S.homotopy y
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply] at hc ⊢
      rw [h.i_e, h.πιA, ← h.πd, ← h.dι, ← map_add, ← hc, map_sub, h.πιA])
    (LinearMap.ext fun v => by
      have hc := fun y => LinearMap.congr_fun S.K_i y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc ⊢
      rw [← h.i_e, h.πιB, hc, map_zero])
    (LinearMap.ext fun v => by
      have hc := fun y => LinearMap.congr_fun S.p_K y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc ⊢
      simp only [h.p_e, hc, map_zero])

end SDR

/-! ### The averaging idempotent of a finite group action -/

section Avg

variable {G : Type*} [Group G] [Fintype G]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `e = |G|⁻¹ Σ_g ρ(g)`, for `|G|` a unit `u` of `R`. -/
def avg (u : Rˣ) (ρ : G →* Module.End R M) : Module.End R M := (↑u⁻¹ : R) • ∑ g, ρ g

theorem sum_mul_sum_rho (ρ : G →* Module.End R M) :
    (∑ g, ρ g) * (∑ h, ρ h) = (Fintype.card G : R) • ∑ k, ρ k := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← map_mul]
  have : ∀ g : G, ∑ h, ρ (g * h) = ∑ k, ρ k := fun g =>
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  simp_rw [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]

theorem avg_idem (u : Rˣ) (hu : (u : R) = Fintype.card G) (ρ : G →* Module.End R M) :
    avg u ρ * avg u ρ = avg u ρ := by
  simp only [avg, smul_mul_smul_comm, sum_mul_sum_rho, ← hu, smul_smul]
  congr 1
  rw [mul_assoc, Units.inv_mul, mul_one]

theorem avg_comm {N : Type*} [AddCommGroup N] [Module R N] (u : Rˣ) (ρ : G →* Module.End R M)
    (σ : G →* Module.End R N) (f : M →ₗ[R] N) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (x : M) :
    f (avg u ρ x) = avg u σ (f x) := by
  simp [avg, LinearMap.sum_apply, map_sum, hf]

end Avg

namespace SDR

variable {G : Type*} [Group G] [Fintype G]
variable (S : SDR dA dB) (u : Rˣ)
  (ρA : G →* Module.End R A) (ρB : G →* Module.End R B)

/-- A finite group acting on an SDR: on `A` and `B`, commuting with `∂`, `i` and `p`. -/
structure Equivariant : Prop where
  dA_ρ : ∀ g x, dA (ρA g x) = ρA g (dA x)
  dB_ρ : ∀ g y, dB (ρB g y) = ρB g (dB y)
  i_ρ : ∀ g y, S.i (ρB g y) = ρA g (S.i y)
  p_ρ : ∀ g x, S.p (ρA g x) = ρB g (S.p x)

theorem idem_retract {M : Type*} [AddCommGroup M] [Module R M] (e : Module.End R M)
    (he : e * e = e) (v : LinearMap.range e) :
    (LinearMap.rangeRestrict e) ((LinearMap.range e).subtype v) = v := by
  obtain ⟨_, x, rfl⟩ := v
  apply Subtype.ext
  simp only [Submodule.subtype_apply, LinearMap.rangeRestrict, LinearMap.codRestrict_apply]
  exact LinearMap.congr_fun he x

variable {S u ρA ρB}

theorem Equivariant.conjData (hE : Equivariant S ρA ρB) (hu : (u : R) = Fintype.card G) :
    ConjData S (LinearMap.range (avg u ρA)).subtype (LinearMap.rangeRestrict (avg u ρA))
      (LinearMap.range (avg u ρB)).subtype (LinearMap.rangeRestrict (avg u ρB)) where
  πιA := idem_retract _ (avg_idem u hu ρA)
  πιB := idem_retract _ (avg_idem u hu ρB)
  dA_e x := avg_comm u ρA ρA dA hE.dA_ρ x
  dB_e y := avg_comm u ρB ρB dB hE.dB_ρ y
  i_e y := avg_comm u ρB ρA S.i hE.i_ρ y
  p_e x := avg_comm u ρA ρB S.p hE.p_ρ x

/-- **The symmetrized SDR**: for a finite group acting on an SDR, with `|G|` invertible, the
averaged data on the invariants (the ranges of the averaging idempotents). At `G = S_m` acting on
the tensor-power SDR this is P2's `(Ŝ(i), Ŝ(p), K̂)` on `Sym^m`, with `K̂ ↦ K̂∂K̂`. -/
def avgSDR (hE : Equivariant S ρA ρB) (hu : (u : R) = Fintype.card G) :
    SDR (conjD (LinearMap.rangeRestrict (avg u ρA)) (LinearMap.range (avg u ρA)).subtype dA)
      (conjD (LinearMap.rangeRestrict (avg u ρB)) (LinearMap.range (avg u ρB)).subtype dB) :=
  conj (hE.conjData hu)

end SDR

end SRFormal
