# Card 121 — Phase (d), item 2: slices as contexts over A_ω

**Status:** specified (Stage 16 audit: classes (b) and (c) only; see the audit section). Checked
with `--cubical --safe --guardedness`. No postulates and no axioms beyond univalence.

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

## Fidelity audit (Stage 16 review)

Classes:
- **(a) content:** proves something beyond unfolding definitions.
- **(b) specification:** defines the paper's object faithfully but proves nothing about it.
- **(c) restatement:** true by definition, or by a generic library fact.

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `slice≃fam` | (c): agda/cubical's `fibrationEquiv` | §2.2: "Under it a classifier is a type context and its slice is the category of types in that context." |
| `Γ/` | (b) | §2.3.1: "Γ_{/A_ω} := 𝓔_{dSt/A_ω}(id_{A_ω}, −)" |
| `q*`, `Σq`, `Πq` | (b) | §2.3.1: "η_q : id ⇒ (c_q)_* c_q^*" |
| `Σ⊣q*`, `q*⊣Π` | (c): currying and path induction | no separate sentence (the adjunctions are used in "η_q : id ⇒ (c_q)_* c_q^*") |
| `res` | (b) | §2.3.1: "On sections at a datum X of 𝓔_dSt/D it is the restriction map Γ_{/D}(X) → Γ_{/D′}(q^*X)" |
| `slice-product` | (c): universal property of × | §2.2: "The product of two classifiers is the extension of one context by the other, and its slice is the fiber product of the two slices" |
| `telescope` | (c): currying | §2.3: "Successive levels form a type telescope over 𝓔_dSt: 𝓔_{ω_{n+1}} ≃ 𝓔_{ω_n}/A′ is the extension of the context of level ω_n by the type A′" |
| `A[_]` | (b) | eq. (laxator): "μ_{ω₁,ω₂} : A_{ω₁} × A_{ω₂} → A_{ω₁⊗ω₂}" |
| `μ` | (c): associativity of finite products, by induction on the word | eq. (laxator): "The comparison is an equivalence" |
| `tower-proj` | (b) | not given as a separate sentence |

**Verdict:** no content statement. The card is a **specification** of P1's slices, sections, base
change and telescopes. The Lean rows it accompanies (P1 §2.2, §2.4.3, eq. (laxator)) keep their
own classification (cards 13–15; audited with cards 1–117).

## Differences from the paper

1. **Internal, one universe.** A slice is the type of families over A_ω, not the ∞-topos 𝓔/A_ω.
   That 𝓔/A_ω is an ∞-topos with an étale geometric morphism to the base, and the statements
   about local ∞-connectedness, have no internal counterpart (risk R4). Lean cards 13–15 state
   the categorical form.
2. **Base change** is given by the adjunctions as equivalences of types of fibrewise maps, not as
   adjoint ∞-functors.
3. **Γ of the base** is ♭ on crisp data (risk R2). Here only Γ_{/A} appears, which is Π.

**Sign-off:** ☐ approved ☐ changes requested
(Not ticked: the Stage 16 audit classes this card as a specification; see the audit section.)
