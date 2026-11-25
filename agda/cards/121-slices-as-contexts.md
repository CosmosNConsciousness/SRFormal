# Card 121 — Phase (d), item 2: slices as contexts over A_ω

**Status:** proved. Checked with `--cubical --safe --guardedness`. No postulates and no axioms
beyond univalence.

**Paper reference:** P1 §2.2: "Under it a classifier is a type context and its slice is the
category of types in that context. The product of two classifiers is the extension of one context
by the other, and its slice is the fiber product of the two slices", eq. (slice-product). P1 §2.3:
"Successive levels form a type telescope over 𝓔_dSt: 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′ is the extension of
the context of level ω_n by the type A′". Eq. (laxator): "μ_{ω₁,ω₂} : A_{ω₁} × A_{ω₂} →
A_{ω₁⊗ω₂} … The comparison is an equivalence". The sections functor "Γ_{/A_ω} :=
𝓔_{dSt/A_ω}(id_{A_ω}, −)". CohesivePlan §8, item 2.

**Agda file:** `agda/SRFormal/Cohesion/TowerContexts.agda`

## Agda statements

```agda
slice≃fam : (A : Type) → Slice A ≃ Fam A          -- Σ[ X ∈ Type ] (X → A) ≃ (A → Type)
Γ/ X = (a : A) → X a                              -- Γ_{/A}: the dependent product
q* X = X ∘ q     Σq P d = Σ[ w ∈ fiber q d ] P (fst w)     Πq P d = (w : fiber q d) → P (fst w)
Σ⊣q* : Hom/ (Σq P) Q ≃ Hom/ P (q* Q)              q*⊣Π : Hom/ (q* Q) P ≃ Hom/ Q (Πq P)
res X : Γ/ X → Γ/ (q* X)                          -- restriction of sections (item 3)
slice-product : Slice (A₁ × A₂) ≃ Σ[ X ∈ Type ] (X → A₁) × (X → A₂)
telescope : Fam (Σ A A′) ≃ ((a : A) → Fam (A′ a))
A[ ω ] = product of the word ω ∈ List Type         μ : A[ ω₁ ] × A[ ω₂ ] ≃ A[ ω₁ ++ ω₂ ]
tower-proj : A[ ω₁ ++ ω₂ ] → A[ ω₁ ]               -- the tower map
```

## Differences from the paper

1. **Internal, one universe.** A slice is the type of families over A_ω, not the ∞-topos 𝓔/A_ω.
   That 𝓔/A_ω is an ∞-topos with an étale geometric morphism to the base, and the statements
   about local ∞-connectedness, have no internal counterpart (risk R4). Lean cards 13–15 state
   the categorical form.
2. **Base change** is given by the adjunctions as equivalences of types of fibrewise maps, not as
   adjoint ∞-functors.
3. **Γ of the base** is ♭ on crisp data (risk R2). Here only Γ_{/A} appears, which is Π.

**Sign-off:** ☐ approved ☐ changes requested
