# Card 57 — The split idempotent and the gauge-fixed sector

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3.5, Thm "Split idempotent and the gauge-fixed sector"
(thm:coreflection). Stage 6 brief, item d.

**Lean file:** `SRFormal/Classes/Basic.lean`

## Paper statement (plain language)

S_h A is an idempotent with image im S_h. Let GF := {O | ε_O = 0}. (1) GF = im S_h + J, and when h
is additive this is a subgroup and the sum is direct. (2) A maps GF onto Bc with fibres the cosets
of J, so GF/J ≅ Bc. (3) S_h and A are mutually inverse bijections between Bc and GF iff J = 0.

## Lean statements

```lean
theorem SA_idem (S) (O) : S.S (A (S.S (A O))) = S.S (A O)
theorem SA_range (S) : Set.range (fun O => S.S (A O)) = Set.range S.S
def GF (σ) : Set Be := {O | residual σ O = 0}
theorem GF_eq (S) (O) : O ∈ GF σ ↔ ∃ p, ∃ j ∈ H.J, O = S.S p + j                       -- (1)
theorem J_subset_GF : (H.J : Set Be) ⊆ GF σ
def residualHom (σ) (hadd) : Be →+ F                    -- (1) GF = ker ε is a subgroup
theorem GF_direct (S) : (∀ p, S.S p ∈ H.J → p = 0) ∧                                     -- (1)
    ∀ O ∈ GF σ, ∃! pj : Bc × H.J, O = S.S pj.1 + pj.2
theorem GF_fibres (S) : (∀ p, ∃ O ∈ GF σ, A O = p) ∧                                      -- (2)
    ∀ O ∈ GF σ, ∀ O' ∈ GF σ, (A O = A O' ↔ O - O' ∈ H.J)
noncomputable def gfQuotientEquiv (σ) (hadd) :                                           -- (2)
    (residualHom σ hadd).ker ⧸ (H.J.addSubgroupOf _) ≃+ Bc
theorem mutually_inverse_iff (S) : (∀ O ∈ GF σ, S.S (A O) = O) ↔ H.J = ⊥                 -- (3)
-- Step 1 of 3 December: (2) for any h, as a bijection of sets
def gfSetoid (σ) : Setoid (GF σ)                       -- O ~ O' iff O − O' ∈ J
noncomputable def gfQuotientEquivSet (σ) : Quotient (gfSetoid σ) ≃ Bc                    -- (2)
theorem gfQuotientEquivSet_mk (O) : gfQuotientEquivSet σ (Quotient.mk _ O) = A O
```

P1 Thm 3.5(2), text of 2 December: "$\mathbb{A}$ maps $\Being^{\mathrm{gf}}_\omega(X)$ onto
$\pi_0\Becoming_\omega(X)$, its fibers are the cosets of $J(X)$, and $\mathbb{S}_h$ is a section:
Synthesis and Analysis are mutually inverse on gauge-fixed classes modulo the flat holonomy,
$\Being^{\mathrm{gf}}_\omega(X)/J(X)\cong\pi_0\Becoming_\omega(X)$, an isomorphism of groups
when $h$ is additive and a bijection of sets otherwise". The group form
is `gfQuotientEquiv`; the set form, for any h, is `gfQuotientEquivSet`.

## Differences from the paper

1. **Directness holds without additivity (stronger).** Every gauge-fixed class is uniquely
   S_h(p) + j (`GF_direct`), for any section h and any Synthesis map. Additivity of h is needed
   only for GF to be a subgroup (the kernel of the homomorphism ε, `residualHom`).
2. **(2) in two forms.** For any h the statement is set-level: A is onto, and its fibres on GF are
   the cosets of J. When h is additive, GF is a group and A induces a group isomorphism
   GF/J ≅ Bc (`gfQuotientEquiv`). For any h, A induces a bijection of sets from GF modulo J
   onto Bc (`gfQuotientEquivSet`), as the text of 2 December says.
3. **(3) is stated as S_h A = id on GF.** This is equivalent to "mutually inverse bijections",
   given A S_h = id (card 55) and im S_h ⊆ GF.

**Sign-off:** ☒ approved — 2026-11-21
