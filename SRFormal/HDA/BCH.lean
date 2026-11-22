/-
# Plaquette holonomy and the discrete Maurer–Cartan expression (P2 §4.4–4.5)

P2 Prop "Plaquette holonomy" states `log U_x = ℓ₁(A)(x) + ½ ℓ₂(A,A)(x) + ½[A a + A b, ℓ₁(A)(x)]
+ O(A³)`. Mathlib has no Baker–Campbell–Hausdorff series, so the statement is proved in the setting
where the `O(A³)` remainder vanishes identically: the edge values lie in a `K`-submodule `N` of an
associative `K`-algebra `R` (a Lie algebra by the commutator) whose triple products vanish,
`x (y z) = 0` for `x, y, z ∈ N` (e.g. `A = ε A_μ` with `ε³ = 0`, the truncated power series
`R₀[ε]/(ε³)`). There `exp` and `log` are the truncated series `expT x = 1 + x + ½x²`,
`logT u = (u − 1) − ½(u − 1)²`, and the formula holds exactly.
-/
import SRFormal.HDA.Brackets

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SRFormal.HDA

section Trunc

variable (K : Type*) {R : Type*} [Field K] [Ring R] [Algebra K R]

/-- The exponential truncated after second order. -/
def expT (x : R) : R := 1 + x + (2⁻¹ : K) • (x * x)

/-- The logarithm truncated after second order. -/
def logT (u : R) : R := (u - 1) - (2⁻¹ : K) • ((u - 1) * (u - 1))

/-- The quadratic part of `e^{X₁} e^{X₂} e^{X₃} e^{X₄}`. -/
def q4 (X₁ X₂ X₃ X₄ : R) : R :=
  (2⁻¹ : K) • (X₁ * X₁ + X₂ * X₂ + X₃ * X₃ + X₄ * X₄) +
    (X₁ * X₂ + X₁ * X₃ + X₁ * X₄ + X₂ * X₃ + X₂ * X₄ + X₃ * X₄)

variable {K}
variable {N : Submodule K R} (hN : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * (y * z) = 0)
variable {X₁ X₂ X₃ X₄ : R} (h₁ : X₁ ∈ N) (h₂ : X₂ ∈ N) (h₃ : X₃ ∈ N) (h₄ : X₄ ∈ N)

include hN h₁ h₂ h₃ h₄

/-- The product of four truncated exponentials, through second order. -/
theorem expT_four :
    expT K X₁ * expT K X₂ * expT K X₃ * expT K X₄ = 1 + (X₁ + X₂ + X₃ + X₄) + q4 K X₁ X₂ X₃ X₄ := by
  have hc : ∀ {x y z : R}, x ∈ N → y ∈ N → z ∈ N → x * (y * z) = 0 :=
    fun hx hy hz => hN _ hx _ hy _ hz
  simp only [expT, q4, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, one_mul,
    mul_one, smul_add]
  simp (disch := assumption) only [hc, smul_zero, add_zero, mul_zero]
  module

theorem q4_mul (s : R) (hs : s ∈ N) : s * q4 K X₁ X₂ X₃ X₄ = 0 ∧ q4 K X₁ X₂ X₃ X₄ * s = 0 ∧
    q4 K X₁ X₂ X₃ X₄ * q4 K X₁ X₂ X₃ X₄ = 0 := by
  have hc : ∀ {x y z : R}, x ∈ N → y ∈ N → z ∈ N → x * (y * z) = 0 :=
    fun hx hy hz => hN _ hx _ hy _ hz
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [q4, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add]
    simp (disch := assumption) only [hc, smul_zero, add_zero, mul_zero]

omit hN h₁ h₂ h₃ h₄ in
theorem logT_one_add (s q : R) (hsq : s * q = 0) (hqs : q * s = 0) (hqq : q * q = 0) :
    logT K (1 + s + q) = s + q - (2⁻¹ : K) • (s * s) := by
  simp only [logT, add_assoc, add_sub_cancel_left, mul_add, add_mul, hsq, hqs, hqq, add_zero]

/-- **BCH to second order**: `log(e^{X₁}e^{X₂}e^{X₃}e^{X₄}) = Σ Xᵢ + ½ Σ_{i<j} [Xᵢ, Xⱼ]`,
exactly, when triple products vanish. -/
theorem logT_four [NeZero (2 : K)] :
    logT K (expT K X₁ * expT K X₂ * expT K X₃ * expT K X₄) =
      (X₁ + X₂ + X₃ + X₄) + (2⁻¹ : K) •
        (⁅X₁, X₂⁆ + ⁅X₁, X₃⁆ + ⁅X₁, X₄⁆ + ⁅X₂, X₃⁆ + ⁅X₂, X₄⁆ + ⁅X₃, X₄⁆) := by
  have hs : X₁ + X₂ + X₃ + X₄ ∈ N := N.add_mem (N.add_mem (N.add_mem h₁ h₂) h₃) h₄
  obtain ⟨a, b, c⟩ := q4_mul hN h₁ h₂ h₃ h₄ _ hs
  rw [expT_four hN h₁ h₂ h₃ h₄, logT_one_add _ _ a b c]
  simp only [q4, Ring.lie_def, mul_add, add_mul]
  match_scalars <;> field_simp <;> ring

end Trunc

namespace Precubical

variable (P : Precubical)
variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {N : Submodule K R} (hN : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * (y * z) = 0)

/-- The plaquette holonomy `U_x = e^{A a} e^{A b} e^{−A a'} e^{−A b'}` (truncated exponentials). -/
def holonomy (K : Type*) [Field K] [Algebra K R] (A : P.X 1 → R) (x : P.X 2) : R :=
  expT K (A (P.ea x)) * expT K (A (P.eb x)) * expT K (-A (P.ea' x)) * expT K (-A (P.eb' x))

/-- The discrete Maurer–Cartan expression `F(x) = ℓ₁(A)(x) + ½ ℓ₂(A,A)(x)` (P2 eq. discrete-MC). -/
def mc (K : Type*) [Field K] [Algebra K R] (A : P.X 1 → R) : P.X 2 → R :=
  P.d1 A + (2⁻¹ : K) • P.l11 K A A

/-- `½ ℓ₂(A,A)(x) = ½([A a, A b] + [A a', A b'])`, the average of the commutators along the two
causal paths. -/
theorem l11_self [NeZero (2 : K)] (A : P.X 1 → R) (x : P.X 2) :
    P.l11 K A A x = ⁅A (P.ea x), A (P.eb x)⁆ + ⁅A (P.ea' x), A (P.eb' x)⁆ := by
  simp only [l11, cup11, Pi.smul_apply, Pi.add_apply]
  rw [← two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ← lie_skew (A (P.ea' x)),
    sub_eq_add_neg]

include hN

/-- **P2 Prop "Plaquette holonomy and the discrete Maurer–Cartan expression"**: with the edge
values in `N` (triple products zero),
`log U_x = ℓ₁(A)(x) + ½ ℓ₂(A,A)(x) + ½[A a + A b, ℓ₁(A)(x)]` exactly. -/
theorem bch [NeZero (2 : K)] (A : P.X 1 → R) (hA : ∀ e, A e ∈ N) (x : P.X 2) :
    logT K (P.holonomy K A x) =
      P.d1 A x + (2⁻¹ : K) • P.l11 K A A x + (2⁻¹ : K) • ⁅A (P.ea x) + A (P.eb x), P.d1 A x⁆ := by
  rw [holonomy, logT_four hN (hA _) (hA _) (N.neg_mem (hA _)) (N.neg_mem (hA _)), l11_self]
  simp only [d1, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul]
  module

/-- **P2 Prop "Obstruction ⇔ Curvature"**: `log U_x = F(x) + ½[A a + A b, ℓ₁(A)(x)]`, with
`F = ℓ₁(A) + ½ ℓ₂(A,A)` the discrete Maurer–Cartan expression. -/
theorem curvature [NeZero (2 : K)] (A : P.X 1 → R) (hA : ∀ e, A e ∈ N) (x : P.X 2) :
    logT K (P.holonomy K A x) = P.mc K A x + (2⁻¹ : K) • ⁅A (P.ea x) + A (P.eb x), P.d1 A x⁆ := by
  rw [bch P hN A hA x]; rfl

/-- **P2 Prop "Flatness ⇔ Vanishing Bracket"**, first part: if `ℓ₁(A)(x) = 0` then
`log U_x = ½ ℓ₂(A,A)(x)`. -/
theorem flat_log [NeZero (2 : K)] (A : P.X 1 → R) (hA : ∀ e, A e ∈ N) (x : P.X 2) (hd : P.d1 A x = 0) :
    logT K (P.holonomy K A x) = (2⁻¹ : K) • P.l11 K A A x := by
  rw [bch P hN A hA x, hd, lie_zero, smul_zero, zero_add, add_zero]

/-- **P2 Prop "Flatness ⇔ Vanishing Bracket"**: if `ℓ₁(A)(x) = 0` (and `2 ≠ 0` in `K`), the
plaquette commutes, `U_x = 1`, if and only if `ℓ₂(A,A)(x) = 0`. -/
theorem flat_square [NeZero (2 : K)] (A : P.X 1 → R) (hA : ∀ e, A e ∈ N) (x : P.X 2)
    (hd : P.d1 A x = 0) : P.holonomy K A x = 1 ↔ P.l11 K A A x = 0 := by
  have h₃ := N.neg_mem (hA (P.ea' x))
  have h₄ := N.neg_mem (hA (P.eb' x))
  have hU := expT_four hN (hA (P.ea x)) (hA (P.eb x)) h₃ h₄
  have hsum : A (P.ea x) + A (P.eb x) + -A (P.ea' x) + -A (P.eb' x) = 0 := by
    rw [← hd, d1]; abel
  rw [hsum, add_zero] at hU
  obtain ⟨-, -, hqq⟩ := q4_mul hN (hA (P.ea x)) (hA (P.eb x)) h₃ h₄ 0 N.zero_mem
  -- `U − 1 = q` and `log U = q − ½ q² = q`
  have hlog : logT K (P.holonomy K A x) = P.holonomy K A x - 1 := by
    rw [holonomy, hU, logT, add_sub_cancel_left, hqq, smul_zero, sub_zero]
  rw [← sub_eq_zero, ← hlog, flat_log P hN A hA x hd, smul_eq_zero]
  simp [two_ne_zero]

omit hN

/-- **P2 Cor "The interaction vertices"**, in degree `1 → 2`: the Maurer–Cartan expression splits
into its linear part `Q_free = ℓ₁` and the interaction `δ(A) = ½ ℓ₂(A,A)`, which is quadratic. -/
theorem mc_split [NeZero (2 : K)] (A : P.X 1 → R) :
    P.mc K A = P.d1 A + (2⁻¹ : K) • P.l11 K A A ∧
      ∀ c : K, P.l11 K (c • A) (c • A) = (c * c) • P.l11 K A A := by
  refine ⟨rfl, fun c => ?_⟩
  funext x
  rw [Pi.smul_apply, l11_self, l11_self]
  simp only [Pi.smul_apply, Ring.lie_def, smul_mul_smul_comm, smul_sub, smul_add]

/-- **P2 Cor "The abelian sector"**: for a commutative `R` (abelian Lie algebra), `δ = 0`, the
Maurer–Cartan expression is `ℓ₁(A)`, and `log U_x = ℓ₁(A)(x)`. -/
theorem abelian_sector [NeZero (2 : K)] {R : Type*} [CommRing R] [Algebra K R] {N : Submodule K R}
    (hN : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * (y * z) = 0) (A : P.X 1 → R) (hA : ∀ e, A e ∈ N)
    (x : P.X 2) :
    P.l11 K A A = 0 ∧ P.mc K A = P.d1 A ∧ logT K (P.holonomy K A x) = P.d1 A x := by
  have hl : P.l11 K A A = 0 := by
    funext y
    rw [l11_self]
    simp [Ring.lie_def, mul_comm]
  refine ⟨hl, by simp [mc, hl], ?_⟩
  rw [bch P hN A hA x, hl]
  simp [Ring.lie_def, mul_comm]

end Precubical

end SRFormal.HDA
