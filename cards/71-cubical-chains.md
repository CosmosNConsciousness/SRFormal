# Card 71 — The cubical chain complex and ∂_□² = 0

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.2, eq. (abelianization), Def "Cubical Chain Complex"
(def:cubical-chains), Lem "∂_□² = 0" (lem:d-squared). Stage 7 brief, item d.

**Lean file:** `SRFormal/HDA/Precubical.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

C_n = ℤ[X_n], and ∂_□ x = Σ_{i=1}^n (−1)^{i−1}(∂¹_i x − ∂⁰_i x). Lemma: ∂_□² = 0. The proof pairs the
term (inner i, outer j) having j < i with the term (j, i−1), using the precubical identity, and
paired terms cancel.

## Lean statements

```lean
abbrev C (n : ℕ) := P.X n →₀ ℤ
noncomputable def bdGen (n) (x : P.X (n + 1)) : P.C n :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (single (P.face n i true x) 1 - single (P.face n i false x) 1)
noncomputable def bd (n) : P.C (n + 1) →ₗ[ℤ] P.C n := Finsupp.linearCombination ℤ (P.bdGen n)
theorem bdGen_eq : P.bdGen n x = ∑ i, ∑ α, ((-1) ^ (i : ℕ) * eps α) • single (P.face n i α x) 1
theorem bd_bdGen : P.bd n (P.bdGen (n + 1) x) = ∑ (i, k), ∑ (α, β), ((-1)^(i+k) * (eps α * eps β)) • …
theorem bd_bd (n : ℕ) : P.bd n ∘ₗ P.bd (n + 1) = 0
```

## Differences from the paper

1. **0-indexed signs.** (−1)^i with i from 0 is the paper's (−1)^{i−1} with i from 1.
2. **The proof is the paper's.** It is a sign-reversing involution on pairs (inner, outer)
   (`Finset.sum_involution`), with the precubical identity matching the operators.
3. **Thm "Cubical Dold–Kan" (Brown–Higgins) is out of reach.** Mathlib has no cubical abelian
   groups with connections (`docs/Roadmap.md`). The claim that (C_•, ∂_□) is the normalized complex
   of the free completion is also not formalized.

**Sign-off:** ☐ approved ☐ changes requested
