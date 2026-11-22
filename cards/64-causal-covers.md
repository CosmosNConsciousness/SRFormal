# Card 64 — Causal covers; the local-to-global axiom for finite covers

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §3.1, Def "Directed Causal Domain" (causal covers and the example
{(0,2), (1,3)}); §3.5, Prop "Local-to-Global Axiom" (prop:CFA-ltg). Stage 7 brief, item b.

**Lean file:** `SRFormal/CFA/Domain.lean`

Setting for cards 63–68 (`SRFormal/CFA/`): a linear order α (for the paper, ℝ_{>0}). The
causal domain `CI α` has the empty interval and the open intervals (a, b) with a < b, ordered by
inclusion of the underlying sets. Wherever `CI α` is used, α is also densely ordered, so every
(a, b) is nonempty. The discrete model takes a commutative ring k and a group G in the same universe.

## Paper statement (plain language)

A family {I_α} is a causal cover of J if every finite subset of J lies in a single member (the
Weiss condition). For J = (0,3), the family {(0,2), (1,3)} covers J but is not a causal cover,
since no member contains {1/2, 5/2}. Prop CFA-ltg: for every causal cover, the canonical map from
the Čech complex to F(J) is a quasi-isomorphism.

## Lean statements

```lean
def IsCausalCover (U : ι → Set α) (J : Set α) : Prop :=
  (∀ i, U i ⊆ J) ∧ ∀ s : Finset α, ↑s ⊆ J → ∃ i, ↑s ⊆ U i
theorem example_not_causal_cover :
    (Ioo (0:ℝ) 2 ∪ Ioo 1 3 = Ioo 0 3) ∧
      ¬ IsCausalCover (fun b : Bool => if b then Ioo (0:ℝ) 2 else Ioo 1 3) (Ioo 0 3)
theorem finite_causal_cover_mem [Finite ι] (h : IsCausalCover U J) : ∃ i, U i = J
```

## Differences from the paper

1. **Prop CFA-ltg is not formalized in general.** The Čech complex of a factorization algebra and
   the nerve theorem are not in Mathlib (`docs/Roadmap.md`).
2. **What is proved instead, for finite covers.** A finite causal cover of J has J itself as a
   member: if no member were J, choose xᵢ ∈ J outside Uᵢ; then the finite set {xᵢ} lies in no
   member. A cover that contains the whole space has a contractible augmented Čech complex. So for
   finite causal covers the local-to-global map is a quasi-isomorphism for a trivial reason, and
   the nerve is not needed. That last step (contractibility of the augmented Čech complex) is
   stated here and not formalized. The content of Prop CFA-ltg is in infinite causal covers.
   (Stage 9, item 6: a combinatorial finite-cover proof in Lean would only restate this, since
   every finite causal cover contains J. So it is folded into this card and adds no row.)
3. **Observation on the paper's proof.** The proof ends "The argument uses only that 𝔘 covers J
   by intervals." The example {(0,2), (1,3)} shows that this condition is strictly weaker than
   the causal-cover condition the proposition assumes. So the proof covers more than the
   proposition states. This is a remark on the proof, not an error in the statement.
4. "Every directed causal path through J meets a member" and the second example
   {(0,1), (1,3)} are not formalized.

**Sign-off:** ☒ approved — 2026-11-21
