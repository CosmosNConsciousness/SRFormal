# Card 153 — P1 Rem "The scope of the adjunction": no counit 𝕊_h𝔸 ⇒ id when ker 𝔸 ≠ 0

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P1 Rem rem:no-strict-adjunction: "A counit $\mathbb{S}_h\mathbb{A}\Rightarrow
\mathrm{id}$ of maps into the set $\pi_0\Being_\omega(X)$ is an identity, so it would force
$\mathbb{S}_h\mathbb{A}=\mathrm{id}$, which fails whenever $\ker\mathbb{A}\neq0$." Step 0 audit
(pending → Step 1).

**Lean file:** `SRFormal/Classes/Adjunction.lean` (in Stage 6's abstract setting, card 54)

## Lean statements

```lean
abbrev Counit (S) := ∀ O : Be, (Discrete.mk (S.S (A O)) ⟶ Discrete.mk O)   -- into the set Be
theorem counit_is_identity (S) (η : Counit S) : ∀ O, S.S (A O) = O
theorem SA_id_iff (S) : (∀ O, S.S (A O) = O) ↔ A.ker = ⊥
theorem no_counit (S) (hker : A.ker ≠ ⊥) : IsEmpty (Counit S)               -- **the remark**
theorem u1_no_counit (N) (S) : IsEmpty (Counit S)                             -- at U(1), X = C_N
```

## Non-vacuity

- **ker 𝔸 ≠ 0 happens.** At the U(1) level over C_N (card 61), ker 𝔸 is all of π₀Being = U(1),
  which contains exp(π) = −1 ≠ 1. So there is no counit there (`u1_no_counit`).
- **The iff is sharp** (`SA_id_iff`): where ker 𝔸 = 0 the counit exists, namely the identity.

## Differences from the paper

1. **Stage 6's abstract class groups** (card 54); the U(1) instance is card 61's.
2. **The remark's other half** ("no section h exists as a morphism, so 𝕊_h exists only on classes
   at a fixed test object and is not natural in X") is card 112.

**Sign-off:** ☒ approved — 2026-12-01
