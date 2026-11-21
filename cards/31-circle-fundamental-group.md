# Card 31 — π₁(U(1)) ≅ ℤ by the winding number (P1 §4.1)

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §4.1 ("Spectral Realization at this level is the encode–decode
identification ΩS¹ ≃ ℤ through the universal cover ℝ → U(1): decoding n to the n-fold loop is
Synthesis of the winding-n state, encoding reads the winding off the cover, and encode after
decode is the identity"). Stage 3 brief, step 0 (check Mathlib).

**Lean file:** `SRFormal/U1/Circle.lean`

## Paper statement (plain language)

π₁(U(1)) ≅ ℤ through the universal cover ℝ → U(1). Decoding n gives the n-fold loop. Encoding
reads the winding off the cover. Encode after decode is the identity.

## Lean statements

```lean
abbrev U1Circle : Type := AddCircle (2 * π)                             -- ℝ/2πℤ
noncomputable def encode {x} (γ : FundamentalGroup U1Circle x) : ℤ := AddCircle.windingNumber γ
noncomputable def decode (x₀ : ℝ) (n : ℤ) : FundamentalGroup U1Circle x₀  -- [t ↦ 2πnt + x₀]

theorem encode_eq_lift (γ : Path x x) (f : C(I, ℝ)) (hf : (↑) ∘ f = γ) :
    (encode ⟦γ⟧ : ℝ) = (f 1 - f 0) / (2 * π)
theorem encode_decode (x₀ n) : encode (decode x₀ n) = n
theorem decode_encode (x₀ γ) : decode x₀ (encode γ) = γ
noncomputable def fundamentalGroupEquiv (x) : FundamentalGroup U1Circle x ≃* Multiplicative ℤ
```

## Differences from the paper

1. **Classical, not homotopy type theory.** The paper cites the HoTT encode–decode proof of
   ΩS¹ ≃ ℤ (HoTT Book §8.1), which needs univalence and higher inductive types. They are out of
   reach. Mathlib proves the classical statement by covering-space theory
   (`AddCircle.windingNumberIso`, `AddCircle.windingNumber_eq_div`), and this card restates it
   in the paper's terms. The proof here is a few lines on top of Mathlib.
2. **U(1) is ℝ/2πℤ.** U(1) is modelled as `AddCircle (2π)`, the quotient of the universal cover
   ℝ by 2πℤ. The other U(1) cards use `Circle`, the unit complex numbers. The two are isomorphic
   by t ↦ e^{it}, but this card does not use that isomorphism.
3. **The space ΩS¹ is replaced by π₁.** The paper's ΩS¹ ≃ ℤ is an equivalence of spaces (ΩS¹
   is homotopy-discrete). The Lean states it on π₁ = π₀(ΩS¹).

**Sign-off:** ☐ approved ☐ changes requested
