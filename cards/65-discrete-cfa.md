# Card 65 — The discrete causal factorization algebra: unit and associativity

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §3.2–3.4, Def "Local Observables", Def "Structure maps for inclusions"
(def:mult-completion), Def "Binary structure maps along the causal order" (def:concatenation);
§3.5, Prop "Unitality and Associativity" (prop:CFA-unit-assoc). Stage 7 brief, item b.

**Lean file:** `SRFormal/CFA/Algebra.lean`

Setting for cards 63–68 (`SRFormal/CFA/`): a linear order α (for the paper, ℝ_{>0}). The
causal domain `CI α` has the empty interval and the open intervals (a, b) with a < b, ordered by
inclusion of the underlying sets. Wherever `CI α` is used, α is also densely ordered, so every
(a, b) is nonempty. The discrete model takes a commutative ring k and a group G in the same universe.

## Paper statement (plain language)

ι_{I,J} : F(I) → F(J) for I ⊆ J is the inverse of the restriction (an equivalence between nonempty
intervals), and for I = ∅ it is the unit k → F(J). For I₁ ≺ I₂ inside J,
ν(s₁ ⊗ s₂) = ι_{I₁,J}(s₁) · ι_{I₂,J}(s₂), the Pontryagin product. The proposition: F(∅) ≃ k is the
unit, with the unit maps given by the constant loop. For I₁ ≺ I₂ ≺ I₃ with I₁ ∪ I₂ ⊆ U,
I₂ ∪ I₃ ⊆ V and U ∪ I₃, I₁ ∪ V ⊆ J, the two bracketings
ν_{U,I₃;J} ∘ (ν_{I₁,I₂;U} ⊗ id) and ν_{I₁,V;J} ∘ (id ⊗ ν_{I₂,I₃;V}) agree. The proof uses
functoriality of ι.

## Lean statements

```lean
abbrev F : CI α → Type u | .empty => k | .ioo _ _ _ => MonoidAlgebra k G   -- k[G]
noncomputable instance instRing (I) : Ring (F k G I);  instAlgebra (I) : Algebra k (F k G I)
noncomputable def ι : (I J : CI α) → I ≤ J → F k G I →ₐ[k] F k G J
  -- id between nonempty intervals; Algebra.ofId (the unit) out of ∅; id on ∅
noncomputable def ν (I₁ I₂ J) (_h : CI.Prec I₁ I₂) (h₁ : I₁ ≤ J) (h₂ : I₂ ≤ J) (s₁) (s₂) :
    F k G J := ι I₁ J h₁ s₁ * ι I₂ J h₂ s₂

theorem F_empty : F k G CI.empty = k
theorem ι_empty (J) (h) (c : k) : ι CI.empty J h c = algebraMap k (F k G J) c
theorem ι_empty_one (J) (h) : ι CI.empty J h 1 = 1
theorem ι_refl (I) (h) (s) : ι I I h s = s
theorem ι_comp (I J K) (h₁ h₂ h₃) (s) : ι J K h₂ (ι I J h₁ s) = ι I K h₃ s
theorem ν_assoc (I₁ I₂ I₃ U V J) (h₁₂ : Prec I₁ I₂) (h₂₃ : Prec I₂ I₃) (hU₃ : Prec U I₃)
    (h₁V : Prec I₁ V) (inclusions …) (s₁ s₂ s₃) :
    ν U I₃ J _ _ _ (ν I₁ I₂ U _ _ _ s₁ s₂) s₃ = ν I₁ V J _ _ _ s₁ (ν I₂ I₃ V _ _ _ s₂ s₃)
```

## Differences from the paper

1. **The discrete model, as the brief specifies.** F(I) = k[G] (Mathlib's `MonoidAlgebra`), which
   is H₀ of C_•(G^δ; k), the k-chains on the discrete group of holonomies. The homotopy-level
   definition F(I) = C_•(ΩΓ(♭Ê|_I); k) is out of reach (`docs/Roadmap.md`). So ι is the identity
   between nonempty intervals by definition, not the inverse of a restriction proved to be an
   equivalence.
2. **Bounding intervals are hypotheses.** The paper takes "the smallest interval containing each
   union". The Lean statement takes any U, V, J with the stated inclusions. It also asks for
   U ≺ I₃ and I₁ ≺ V, which hold for the smallest bounding intervals and are needed for ν to be
   defined.
3. **Prefactorization axioms on the interval poset only.** The extension to finite disjoint unions
   of intervals (P2 §5) and the ∞-categorical coherence are not formalized.

**Sign-off:** ☐ approved ☐ changes requested
