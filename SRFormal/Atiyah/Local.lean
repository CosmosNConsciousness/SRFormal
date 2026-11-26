/-
Stage 25, (8a) (cards 144–146): the local Atiyah algebroid of a trivial U(1)-bundle.

P1 §5.2: "Locally over each patch U_i, an infinitesimal automorphism is parameterized by a pair
(v, f_i) consisting of: a smooth vector field v ∈ Γ(TX) …; a smooth function f_i ∈ C^∞(U_i, 𝔲(1))
parametrizing an infinitesimal vertical gauge transformation δb_i = df_i." Over a patch the Atiyah
algebroid of the trivial bundle U × U(1) is `TU ⊕ (U × 𝔲(1))`: a section is a pair `(v, f)`, the
anchor is `v`, and the bracket is `[(v, f), (w, g)] = ([v, w], v g − w f)`.

Here the functions on the patch are any commutative ℚ-algebra `R` (polynomials in the instance), and
vector fields are its derivations. Proved: the Lie algebroid laws (skew-symmetry, Jacobi, Leibniz, the
anchor preserves brackets); the isotropy (kernel of the anchor) is abelian; and the Lie derivative of the
splitting `σ_b(w) = (w, b(w))` of a connection `b` along an isotropy section `(0, f)` is again vertical:
it moves `b` to `b − df`. That is the infinitesimal gauge action on the connection data that P1 §5.2
says the bisections induce ("they act on the connection data {b_i} of 𝒪; the BRST transformations of
§5.4 are the infinitesimal form of that action").
-/
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace SRFormal.Atiyah

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- a section of the local Atiyah algebroid: a vector field and a 𝔲(1)-valued function -/
abbrev Sec := Derivation ℚ R R × R

variable {R}

/-- the anchor `(v, f) ↦ v` -/
def anchor (a : Sec R) : Derivation ℚ R R := a.1

/-- the bracket `[(v, f), (w, g)] = ([v, w], v g − w f)` -/
def br (a b : Sec R) : Sec R := (⁅a.1, b.1⁆, a.1 b.2 - b.1 a.2)

@[simp] theorem br_fst (a b : Sec R) : (br a b).1 = ⁅a.1, b.1⁆ := rfl
@[simp] theorem br_snd (a b : Sec R) : (br a b).2 = a.1 b.2 - b.1 a.2 := rfl

/-! ### The Lie algebroid laws -/

/-- the anchor preserves brackets -/
theorem anchor_br (a b : Sec R) : anchor (br a b) = ⁅anchor a, anchor b⁆ := rfl

theorem br_skew (a b : Sec R) : br a b = -br b a := by
  refine Prod.ext ?_ ?_
  · simp only [br_fst, Prod.fst_neg]; exact (lie_skew _ _).symm
  · simp only [br_snd, Prod.snd_neg]; ring

theorem br_jacobi (a b c : Sec R) : br a (br b c) = br (br a b) c + br b (br a c) := by
  refine Prod.ext ?_ ?_
  · simp only [br_fst, Prod.fst_add]; exact leibniz_lie _ _ _
  · simp only [br_snd, br_fst, Prod.snd_add, Derivation.commutator_apply, map_sub]; ring

/-- the Leibniz rule `[a, r b] = r [a, b] + (ρ(a) r) b` -/
theorem br_leibniz (a b : Sec R) (r : R) : br a (r • b) = r • br a b + (anchor a r) • b := by
  refine Prod.ext ?_ ?_
  · ext x
    simp only [br_fst, Prod.smul_fst, Prod.fst_add, add_apply, smul_apply,
      Derivation.commutator_apply, Derivation.leibniz, smul_eq_mul, anchor]
    ring
  · simp only [br_snd, Prod.smul_snd, Prod.smul_fst, Prod.snd_add, smul_apply,
      Derivation.leibniz, smul_eq_mul, anchor, mul_sub]
    ring

/-! ### The isotropy -/

/-- the isotropy section `(0, f)`: an infinitesimal vertical gauge transformation -/
def iso (f : R) : Sec R := (0, f)

theorem anchor_iso (f : R) : anchor (iso f) = 0 := rfl

/-- the isotropy is abelian: the bracket of two vertical sections vanishes (U(1) is abelian) -/
theorem br_iso (f g : R) : br (iso f) (iso g) = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [iso]

/-! ### Connections and the gauge action -/

/-- a connection on the trivial bundle: a 𝔲(1)-valued 1-form -/
abbrev Conn (R : Type*) [CommRing R] [Algebra ℚ R] := Derivation ℚ R R →ₗ[R] R

/-- its splitting `σ_b(w) = (w, b(w))`, the horizontal lift for `ω̂ = b − ϖ` -/
def split (b : Conn R) (w : Derivation ℚ R R) : Sec R := (w, b w)

/-- the exact 1-form `df : w ↦ w f` -/
def dF (f : R) : Conn R where
  toFun w := w f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- the Lie derivative of a splitting along a section: `(L_a σ)(w) = [a, σ w] − σ [ρ a, w]` -/
def lieDeriv (a : Sec R) (σ : Derivation ℚ R R → Sec R) (w : Derivation ℚ R R) : Sec R :=
  br a (σ w) - σ ⁅anchor a, w⁆

/-- **the isotropy acts on connections by `δ_f b = −df`**: the Lie derivative of `σ_b` along `(0, f)`
is vertical, and it is the difference of the splittings of `b − df` and `b` -/
theorem lieDeriv_iso (f : R) (b : Conn R) (w : Derivation ℚ R R) :
    lieDeriv (iso f) (split b) w = (0, -(w f)) := by
  refine Prod.ext ?_ ?_ <;> simp [lieDeriv, iso, split, anchor]

theorem lieDeriv_iso_gauge (f : R) (b : Conn R) (w : Derivation ℚ R R) :
    lieDeriv (iso f) (split b) w = split (b - dF f) w - split b w := by
  rw [lieDeriv_iso]
  refine Prod.ext ?_ ?_ <;> simp [split, dF]

/-! ### On a coordinate patch with polynomial coefficients -/

open MvPolynomial in
/-- in coordinates: the gauge action along `∂_μ` is `δ_f b_μ = −∂_μ f` -/
theorem lieDeriv_iso_coord {n : ℕ} (f : MvPolynomial (Fin n) ℚ) (b : Conn (MvPolynomial (Fin n) ℚ))
    (μ : Fin n) : (lieDeriv (iso f) (split b) (pderiv μ)).2 = -pderiv μ f := by
  rw [lieDeriv_iso]

end SRFormal.Atiyah
