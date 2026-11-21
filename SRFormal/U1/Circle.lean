/-
# π₁(U(1)) ≅ ℤ by the winding number (P1 §4.1)

P1 §4.1 reads Spectral Realization at the `U(1)` level as the encode–decode identification
`ΩS¹ ≃ ℤ` through the universal cover `ℝ → U(1)`: decoding `n` gives the `n`-fold loop, encoding
reads the winding off the cover, and encode after decode is the identity.

The homotopy-type-theoretic proof is out of reach, but the classical statement is in Mathlib
(`AddCircle.windingNumberIso`). Here `U(1)` is `ℝ/2πℤ` (`AddCircle (2π)`), and:

* `encode` is Mathlib's winding number `π₁(U(1), x) → ℤ`;
* `decode x₀ n` is the class of the loop `t ↦ 2πnt + x₀`;
* encode reads the winding off any lift `f` to the cover: `(f 1 − f 0)/2π`;
* `encode ∘ decode = id` and `decode ∘ encode = id`, and `π₁(U(1), x) ≃* ℤ`.
-/
import Mathlib

namespace SRFormal.U1

open unitInterval

instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `U(1)` as the circle `ℝ/2πℤ`. -/
abbrev U1Circle : Type := AddCircle (2 * Real.pi)

/-- Encode: the winding number of a loop. -/
noncomputable def encode {x : U1Circle} (γ : FundamentalGroup U1Circle x) : ℤ :=
  AddCircle.windingNumber γ

/-- Decode: the `n`-fold loop at `x₀`. -/
noncomputable def decode (x₀ : ℝ) (n : ℤ) : FundamentalGroup U1Circle (x₀ : U1Circle) :=
  .of (.mk (AddCircle.zsmulLoop (2 * Real.pi) x₀ n))

/-- Encode reads the winding off the cover: for any lift `f : I → ℝ` of the loop `γ`,
`encode γ = (f 1 − f 0)/2π`. -/
theorem encode_eq_lift {x : U1Circle} (γ : Path x x) (f : C(I, ℝ)) (hf : (↑) ∘ f = γ) :
    (encode (.of (.mk γ)) : ℝ) = (f 1 - f 0) / (2 * Real.pi) :=
  AddCircle.windingNumber_eq_div γ f hf

/-- Encode after decode is the identity. -/
theorem encode_decode (x₀ : ℝ) (n : ℤ) : encode (decode x₀ n) = n :=
  AddCircle.windingNumber_zsmulLoop x₀ n

theorem encode_injective (x : U1Circle) : Function.Injective (encode (x := x)) := by
  intro γ γ' h
  apply (AddCircle.windingNumberIso x).injective
  exact Multiplicative.toAdd.injective h

/-- Decode after encode is the identity. -/
theorem decode_encode (x₀ : ℝ) (γ : FundamentalGroup U1Circle (x₀ : U1Circle)) :
    decode x₀ (encode γ) = γ :=
  encode_injective _ (encode_decode x₀ _)

/-- `π₁(U(1), x) ≅ ℤ` (Mathlib's `AddCircle.windingNumberIso`). -/
noncomputable def fundamentalGroupEquiv (x : U1Circle) :
    FundamentalGroup U1Circle x ≃* Multiplicative ℤ :=
  AddCircle.windingNumberIso x

end SRFormal.U1
