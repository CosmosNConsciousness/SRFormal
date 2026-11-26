/-
Stage 25, (8b) (card 147): P1 Thm 5.1 restricted to its proof's computation, the patching condition.

P1 §5.3: "The principal U(1)-bundle underlying 𝒪 is constructed by gluing trivial bundles U_i × U(1) and
U_j × U(1) via the equivalence relation: (x, u_i) ∼ (x, u_j · g_ij(x)), x ∈ U_ij. An infinitesimal
automorphism is a section of 𝒜 that must respect this gluing. Differentiating (bundle-gluing) in the
v-direction and reading off the induced transformation on the vertical gauge parameters, the
consistency requirement yields: f_i(x) = f_j(x) + 𝓛_v ln g_ij(x) … f_i − f_j = i_v d ln g_ij."

**Cited (not formalized):** Atiyah's classical description of the infinitesimal automorphisms of a
principal bundle (M. F. Atiyah, "Complex analytic connections in fibre bundles", Trans. AMS 85 (1957)
181–207): an infinitesimal automorphism of `P` is a `U(1)`-invariant vector field on `P`, and over a
trivializing patch `U_i × U(1)`, in the fibre coordinate `θ` (`u = e^θ`, `θ ∈ 𝔲(1)`), it is `v + f_i ∂_θ`
with `v` a vector field on `U_i` and `f_i` a function on `U_i`. That is the "parameterized by a pair
(v, f_i)" of P1 §5.2. Here it is the *definition* of a local representative (`lift v f`); the
citation is recorded in `agda/SRFormal/Cohesion/Cited.agda` and on card 147. The row is therefore
cited-dependent and not counted (Stage 24 review, decision 3).

The model: functions on a chart over the overlap are polynomials in the base coordinates `x^μ` and
the fibre coordinate `θ`; the gluing is `θ_i = θ_j + λ_ij` with `λ_ij = ln g_ij` a polynomial (a
logarithm of `g_ij` on the overlap). Proved:
* `compatible_iff`: `v + f_j ∂_θ` and `v + f_i ∂_θ` are related by the gluing iff `f_i − f_j = v(λ_ij)`,
  i.e. `f_i − f_j = i_v d ln g_ij` (P1 eq. patching = JWZ eq. (48));
* `thm51_local`: the families `(v, {f_i})` compatible on every overlap are exactly `L_{g_ij}`;
* `Lg_bracket`: `L_{g_ij}` is closed under the Atiyah bracket of each patch (card 144), so it is a Lie
  algebroid of sections; `patching_cocycle`: on triple overlaps the conditions are consistent.
-/
import SRFormal.Atiyah.Local
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation

namespace SRFormal.Atiyah.Patching

open MvPolynomial

variable {n : ℕ}

variable (n) in
/-- functions on the base patch -/
abbrev RB := MvPolynomial (Fin n) ℚ

variable (n) in
/-- functions on a chart `U × 𝔲(1)`: base coordinates and the fibre coordinate `θ` -/
abbrev OC := MvPolynomial (Fin n ⊕ Unit) ℚ

/-- base functions on the chart -/
noncomputable def emb : RB n →ₐ[ℚ] OC n := rename Sum.inl

/-- the fibre coordinate -/
noncomputable def θc : OC n := X (Sum.inr ())

theorem emb_injective : Function.Injective (emb (n := n)) := rename_injective _ Sum.inl_injective

/-- **the local representative `v + f ∂_θ`** of an infinitesimal automorphism (Atiyah 1957, cited) -/
noncomputable def lift (v : Derivation ℚ (RB n) (RB n)) (f : RB n) : Derivation ℚ (OC n) (OC n) :=
  mkDerivation ℚ (Sum.elim (fun μ => emb (v (X μ))) (fun _ => emb f))

theorem lift_X_inl (v : Derivation ℚ (RB n) (RB n)) (f : RB n) (μ : Fin n) :
    lift v f (X (Sum.inl μ)) = emb (v (X μ)) := by simp [lift, mkDerivation_X]

theorem lift_θ (v : Derivation ℚ (RB n) (RB n)) (f : RB n) : lift v f θc = emb f := by
  simp [lift, θc, mkDerivation_X]

/-- on base functions `v + f ∂_θ` is `v` -/
theorem lift_emb (v : Derivation ℚ (RB n) (RB n)) (f : RB n) (p : RB n) :
    lift v f (emb p) = emb (v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [emb]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p μ h =>
    have e1 : emb (p * X μ) = emb p * X (Sum.inl μ) := by simp [emb, rename_X]
    rw [e1, Derivation.leibniz, h, lift_X_inl, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    simp only [emb, rename_X]

/-- the gluing `(x, θ_i) ↦ (x, θ_j + λ)` on functions: `x^μ ↦ x^μ`, `θ ↦ θ + λ` -/
noncomputable def glue (lam : RB n) : OC n →ₐ[ℚ] OC n :=
  aeval (Sum.elim (fun μ => X (Sum.inl μ)) (fun _ => θc + emb lam))

theorem glue_emb (lam p : RB n) : glue lam (emb p) = emb p := by
  have e : (Sum.elim (fun μ => (X (Sum.inl μ) : OC n)) (fun (_ : Unit) => θc + emb lam) ∘ Sum.inl) =
      (X ∘ Sum.inl : Fin n → OC n) := funext fun μ => rfl
  rw [glue, emb, aeval_rename]
  rw [emb] at e
  rw [e, rename_eq_aeval]

theorem glue_X_inl (lam : RB n) (μ : Fin n) : glue lam (X (Sum.inl μ)) = X (Sum.inl μ) := by
  simp [glue]

theorem glue_θ (lam : RB n) : glue lam θc = θc + emb lam := by simp [glue, θc]

/-- the local representatives on `U_i` and `U_j` describe the same infinitesimal automorphism of the
glued bundle: `(v + f_j ∂_θ) ∘ φ* = φ* ∘ (v + f_i ∂_θ)` -/
def Compatible (v : Derivation ℚ (RB n) (RB n)) (fi fj lam : RB n) : Prop :=
  ∀ p, lift v fj (glue lam p) = glue lam (lift v fi p)

/-- **P1 eq. (patching) = JWZ eq. (48)**: compatibility with the gluing is `f_i − f_j = i_v d ln g_ij` -/
theorem compatible_iff (v : Derivation ℚ (RB n) (RB n)) (fi fj lam : RB n) :
    Compatible v fi fj lam ↔ fi - fj = v lam := by
  constructor
  · intro h
    have := h θc
    rw [glue_θ, map_add, lift_θ, lift_emb, lift_θ, glue_emb] at this
    have h' : fj + v lam = fi := emb_injective (by rw [map_add]; exact this)
    rw [← h']; ring
  · intro h p
    have gen : ∀ i, lift v fj (glue lam (X i)) = glue lam (lift v fi (X i)) := by
      rintro (μ | u)
      · rw [glue_X_inl, lift_X_inl, lift_X_inl, glue_emb]
      · have hθ : (X (Sum.inr u) : OC n) = θc := rfl
        rw [hθ, glue_θ, map_add, lift_θ, lift_emb, lift_θ, glue_emb, ← map_add,
          show fj + v lam = fi by rw [← h]; ring]
    induction p using MvPolynomial.induction_on with
    | C a => simp [Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_add, map_mul, map_mul, hp, gen]

/-! ### `L_{g_ij}` -/

variable {ι : Type*}

/-- **JWZ's Čech presentation `L_{g_ij}`**: pairs `(v, {f_i})` with `f_i − f_j = i_v d ln g_ij` -/
def Lg (lam : ι → ι → RB n) : Set (Derivation ℚ (RB n) (RB n) × (ι → RB n)) :=
  {a | ∀ i j, a.2 i - a.2 j = a.1 (lam i j)}

/-- **P1 Thm 5.1, restricted to its proof**: the families of local representatives that respect every
gluing are exactly `L_{g_ij}` -/
theorem thm51_local (lam : ι → ι → RB n) :
    {a : Derivation ℚ (RB n) (RB n) × (ι → RB n) | ∀ i j, Compatible a.1 (a.2 i) (a.2 j) (lam i j)} =
      Lg lam := by
  ext a; simp only [Set.mem_ofPred_eq, Lg, compatible_iff]

/-- the patchwise Atiyah bracket (card 144's `br` on each patch) -/
noncomputable def brL (a b : Derivation ℚ (RB n) (RB n) × (ι → RB n)) : Derivation ℚ (RB n) (RB n) × (ι → RB n) :=
  (⁅a.1, b.1⁆, fun i => (br (a.1, a.2 i) (b.1, b.2 i)).2)

/-- **`L_{g_ij}` is closed under the Atiyah bracket** -/
theorem Lg_bracket (lam : ι → ι → RB n) {a b} (ha : a ∈ Lg lam) (hb : b ∈ Lg lam) :
    brL a b ∈ Lg lam := by
  intro i j
  simp only [brL, br_snd, Derivation.commutator_apply]
  rw [← ha i j, ← hb i j, map_sub, map_sub]; ring

/-- on a triple overlap the conditions are consistent: if `ln g_ij + ln g_jk = ln g_ik + c` with `c`
constant (the cocycle condition `g_ij g_jk g_ki = 1`, up to the branch of the logarithm), then the
conditions on `U_ij` and `U_jk` give the one on `U_ik` -/
theorem patching_cocycle (v : Derivation ℚ (RB n) (RB n)) (fi fj fk lij ljk lik : RB n) (c : ℚ)
    (hc : lij + ljk = lik + C c) (h1 : Compatible v fi fj lij) (h2 : Compatible v fj fk ljk) :
    Compatible v fi fk lik := by
  rw [compatible_iff] at *
  have : v (lij + ljk) = v lik := by rw [hc, map_add, derivation_C, add_zero]
  rw [map_add] at this
  rw [← this, ← h1, ← h2]; ring

/-! ### Non-vacuity -/

/-- on the line, with `ln g = x` and `v = ∂_x`: equal gauge parameters do not glue -/
theorem not_compatible_equal : ¬ Compatible (n := 1) (pderiv 0) 0 0 (X 0) := by
  rw [compatible_iff]; simp

/-- …and `f_i = f_j + 1` does -/
theorem compatible_shift : Compatible (n := 1) (pderiv 0) 1 0 (X 0) := by
  rw [compatible_iff]; simp

/-- vertical automorphisms (`v = 0`) glue exactly when the gauge parameter is global -/
theorem vertical_iff (fi fj lam : RB n) : Compatible 0 fi fj lam ↔ fi = fj := by
  rw [compatible_iff, zero_apply, sub_eq_zero]

end SRFormal.Atiyah.Patching
