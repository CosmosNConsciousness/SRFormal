/-
# The limit of the pass chain and the Maurer–Cartan equation (P2 Prop 6.31 (v), last sentence)

P2 Prop "Convergence of the intra-node chain" (v), text of 2 December: "It solves the interacting
Maurer--Cartan equation `Q_free O_∞ + δ(O_∞) = 0` exactly when `a` satisfies the transferred
equation `p δ(O_∞) = 0`, by the correspondence of Maurer--Cartan elements under homotopy transfer."

For a fixed point `x = T_a(x) = i(a) − Kδ(x)` of the pass operator:

* `mc_residual`: `dA x + δ x = i(dB a + p δ x) + K(dA (δ x))`;
* `transferred_of_mc` (⇒): if `dA x + δ x = 0` then `dB a + p δ x = 0` (from `p i = id`,
  `p K = 0` and `p` a chain map; nothing else);
* `mc_of_transferred` (⇐): if `δ` satisfies the curvature identity
  `dA (δ x) = D_x (dA x + δ x)` with `D_x` raising the filtration (the L∞ relations give it, with
  `D_x` the linearization of `δ` at `x`, up to sign), and `K` preserves the filtration, then
  `dB a + p δ x = 0` implies `dA x + δ x = 0`;
* `Olim_mc_iff`: both directions for `O_∞`; with `dB a = 0` (the paper's form) the transferred
  equation is `p δ(O_∞) = 0` (`Olim_mc_iff_of_closed`).

`bianchi_of_linear`: a linear perturbation with `(dA + δ)² = 0` satisfies the curvature identity
with `D_x = −δ`, so the hypothesis is not vacuous.
-/
import SRFormal.HPL.PassChain

namespace SRFormal

namespace PassChain

variable {R : Type*} [CommRing R]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}
variable (S : SDR dA dB) (δ : (ℕ → V) → (ℕ → V)) (a : ℕ → W)

/-- The curvature (Bianchi) identity of the Maurer–Cartan function `x ↦ dA x + δ x`:
`dA (δ x) = D x (dA x + δ x)`. For an L∞ perturbation it follows from the L∞ relations. -/
def Bianchi (dA : (ℕ → V) →ₗ[R] (ℕ → V)) (δ : (ℕ → V) → (ℕ → V))
    (D : (ℕ → V) → (ℕ → V) →ₗ[R] (ℕ → V)) : Prop :=
  ∀ x, dA (δ x) = D x (dA x + δ x)

variable {S δ a}

/-- A fixed point lies over `a`. -/
theorem p_of_fixed {x : ℕ → V} (hx : T S δ a x = x) : S.p x = a := by
  rw [← hx, T, map_sub, S.p_i_apply, S.p_K_apply, sub_zero]

/-- **The Maurer–Cartan residual of a fixed point**:
`dA x + δ x = i(dB a + p δ x) + K(dA (δ x))`. -/
theorem mc_residual {x : ℕ → V} (hx : T S δ a x = x) :
    dA x + δ x = S.i (dB a + S.p (δ x)) + S.K (dA (δ x)) := by
  have hi : dA (S.i a) = S.i (dB a) := LinearMap.congr_fun S.i_chain a
  have hh := S.homotopy_apply (δ x)
  have hdx : dA x = S.i (dB a) - dA (S.K (δ x)) := by
    conv_lhs => rw [← hx]
    rw [T, map_sub, hi]
  rw [hdx, map_add]
  have : dA (S.K (δ x)) = δ x - S.i (S.p (δ x)) - S.K (dA (δ x)) := by rw [hh]; abel
  rw [this]; abel

/-- **(⇒)** A fixed point solving the Maurer–Cartan equation has `a` solving the transferred
equation `dB a + p δ x = 0`. -/
theorem transferred_of_mc {x : ℕ → V} (hx : T S δ a x = x) (hmc : dA x + δ x = 0) :
    dB a + S.p (δ x) = 0 := by
  have hp : S.p (dA x) = dB (S.p x) := (LinearMap.congr_fun S.p_chain x).symm
  have := congrArg S.p hmc
  rwa [map_add, hp, p_of_fixed hx, map_zero] at this

/-- **(⇐)** With the curvature identity, `K` preserving and `D_x` raising the filtration, a fixed
point over a solution of the transferred equation solves the Maurer–Cartan equation. -/
theorem mc_of_transferred (hK : RaisesBy S.K 0) {D : (ℕ → V) → (ℕ → V) →ₗ[R] (ℕ → V)}
    (hB : Bianchi dA δ D) (hD : ∀ x, RaisesBy (D x) 1) {x : ℕ → V} (hx : T S δ a x = x)
    (htr : dB a + S.p (δ x) = 0) : dA x + δ x = 0 := by
  have key := mc_residual hx
  rw [htr, map_zero, zero_add, hB x] at key
  generalize dA x + δ x = r at key ⊢
  apply eq_zero_of_forall_Fil (R := R)
  intro m
  induction m with
  | zero => exact Fil_zero _
  | succ m ih =>
    rw [key]
    exact hK (m + 1) _ (hD x m r ih)

variable (a)

/-- **P2 Prop 6.31 (v), last sentence, both directions**: `O_∞` solves the interacting
Maurer–Cartan equation exactly when `a` solves the transferred equation. -/
theorem Olim_mc_iff (hK : RaisesBy S.K 0) (hδ : Raises1 (R := R) δ)
    {D : (ℕ → V) → (ℕ → V) →ₗ[R] (ℕ → V)} (hB : Bianchi dA δ D) (hD : ∀ x, RaisesBy (D x) 1) :
    dA (Olim S δ a) + δ (Olim S δ a) = 0 ↔ dB a + S.p (δ (Olim S δ a)) = 0 :=
  ⟨transferred_of_mc (Olim_fixed a hK hδ), mc_of_transferred hK hB hD (Olim_fixed a hK hδ)⟩

/-- The paper's form, for `dB a = 0`: `Q_free O_∞ + δ(O_∞) = 0 ↔ p δ(O_∞) = 0`. -/
theorem Olim_mc_iff_of_closed (hK : RaisesBy S.K 0) (hδ : Raises1 (R := R) δ)
    {D : (ℕ → V) → (ℕ → V) →ₗ[R] (ℕ → V)} (hB : Bianchi dA δ D) (hD : ∀ x, RaisesBy (D x) 1)
    (ha : dB a = 0) :
    dA (Olim S δ a) + δ (Olim S δ a) = 0 ↔ S.p (δ (Olim S δ a)) = 0 := by
  rw [Olim_mc_iff a hK hδ hB hD, ha, zero_add]

/-- Non-vacuity: a linear perturbation with `(dA + δ)² = 0` satisfies the curvature identity with
`D_x = −δ`. -/
theorem bianchi_of_linear (hdA : dA ∘ₗ dA = 0) (δ : (ℕ → V) →ₗ[R] (ℕ → V))
    (hsq : (dA + δ) ∘ₗ (dA + δ) = 0) :
    Bianchi dA (fun x => δ x) (fun _ => -δ) := by
  intro x
  have h0 : dA (dA x) = 0 := by simpa using LinearMap.congr_fun hdA x
  have h := LinearMap.congr_fun hsq x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.zero_apply] at h
  rw [h0, zero_add] at h
  simp only [LinearMap.neg_apply, map_add]
  rw [← sub_eq_zero, ← h]; abel

/-- With `δ` raising the filtration by one, `D_x = −δ` raises it by one. -/
theorem raises_neg {δ : (ℕ → V) →ₗ[R] (ℕ → V)} (hδ : RaisesBy δ 1) : RaisesBy (-δ) 1 :=
  fun m x hx => by simpa using (Fil R V (m + 1)).neg_mem (hδ m x hx)

end PassChain

end SRFormal
