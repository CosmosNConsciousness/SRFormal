# Card 119 — J(X) is divisible (Stage 6's `DivisibleBy H.J ℤ`, at U(1))

**Status:** proved, for G = BU(1)_conn and every test type X. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. It uses one new ring axiom, "R is a
ℚ-algebra" (`ℚAlgebra`, card 104), taken as a crisp module parameter.

**Paper reference:** P1 §3.3.3, Thm "Analysis retracts Synthesis" (i), additive case, through the
splitting of 0 → J → G → Bc → 0: "J is a quotient of a real vector space, hence divisible, hence
injective" (as quoted on Lean card 55). Lean card 55 takes `[DivisibleBy H.J ℤ]` as a hypothesis.
Stage 16 brief, item 2.

**Agda files:** `agda/SRFormal/Cohesion/CoeffChange.agda` (generic, no `--cohesion`); `FlatHolonomyJ.agda`, module `Divisibility (@♭ qa : ℚAlgebra Rring)`

## Do our axioms make R a ℚ-algebra?

No derivation was found:
- characteristic 0 (`char0`) makes ℤ → R injective, not invertible on positive integers;
- Kock–Lawvere constrains maps out of 𝔻;
- R♭ concerns discreteness.

So, as the brief allows, "R is a ℚ-algebra" is added as a ring axiom: every n + 1 has an inverse
in R. **Model:** the line of the Cahiers topos is represented by C^∞(ℝ), which contains ℚ ⊆ ℝ.

## Agda statements

```agda
ℚAlgebra = (n : ℕ) → Σ[ r ∈ R ] fromℤ (pos (suc n)) · r ≡ 1r        -- Axioms.agda (card 104)

-- generic, for abelian groups A, B and any X
_⊕_, zeroHom, timesHom                       -- sums and multiples of homomorphisms
K-⊕ : K(ϕ ⊕ ψ, 1) z ≡ K(ϕ, 1) z +ₖ K(ψ, 1) z  -- library cong₂+₁
CM-times : CM X (timesHom k ϕ) x ≡ k · CM X ϕ x   -- k-fold sum of classes
CM≡, CM-id
-- on ♭ℝ
inv♭ : ℕ → ♭ R                     inv♭-inv : (n+1) · inv♭ n ≡ con 1r   -- crisp n via ♭ℕ
mul : ♭ R → AbGroupHom ♭ℝ ♭ℝ       mul-inv : (n+1)·(a·inv♭ n) ≡ a
-- **divisibility**
H¹-div : (n+1) · CM X (mul (inv♭ n)) x ≡ x          -- H¹(X; ♭ℝ) is uniquely divisible
J-div : isInIm fHom c → ∥ Σ c' , isInIm fHom c' × ((n+1) · c' ≡ c) ∥   -- J(X) is divisible
```

## Fidelity audit (Stage 16 review)

Classes: **(a) content** (proves something beyond unfolding definitions); **(b) specification**
(defines the paper's object faithfully, proves nothing about it); **(c) restatement** (true by
definition or by a generic library fact).

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `ℚAlgebra` | (b): an axiom (card 104) | — |
| `_⊕_`, `zeroHom`, `timesHom`, `mul` | (b) | — |
| `K-⊕` | (c): agda/cubical's `cong₂+₁` | — |
| `CM-times`, `CM≡`, `CM-id` | (a) | (supporting) |
| `inv♭`, `inv♭-inv`, `mul-inv` | (a): crisp induction on ℕ through ♭ℕ | (supporting) |
| `H¹-div` | (a) | §3.3.3, Thm unit (i), proof: "J is a quotient of a real vector space, hence divisible, hence injective" (as quoted on Lean card 55) |
| `J-div` | (a) | the same sentence ("hence divisible") |

**Verdict:** **content,** from the added axiom "R is a ℚ-algebra". It is a cross-system
correspondence with Lean card 55's hypothesis, not a discharge.

## Differences from the paper

1. **Where J lives.** J(X) is divisible as a subgroup of H¹(X; ♭U(1)), the image of the change of
   coefficients from H¹(X; ♭ℝ) (card 118, `J≃im`). Lean's `DivisibleBy H.J ℤ` is about J as a
   subgroup of Be in an abstract `Hexagon`. The correspondence with card 116's Agda instance of
   `Hexagon` goes through two links. The first, J in card 116's hexagon (at Ω²Y₄) against J here,
   is formalized since the Stage 16 review (card 118, `J-link`): J(X) is the image of card 116's
   homomorphism j_* in Be(X). The second, card 116's group structure on Being(X) against the one
   used here, is formalized since Stage 17 (card 130): J(X) is the image of a homomorphism
   Φ'' : H¹(X;♭ℝ) → Be(X). Divisibility in Be(X) is then the image of `H¹-div` under Φ''; that
   step is not stated. So this is still a cross-system correspondence for card 55's hypothesis,
   not a discharge.
2. **Positive n only.** Mathlib's `DivisibleBy A ℤ` asks for every n ≠ 0. Negative n follows by
   negation; only n + 1 is stated here.
3. **Uniquely divisible.** H¹(X; ♭ℝ) is a ℚ-vector space (division is a homomorphism). Only
   divisibility is stated.
4. **The group in which J-div is stated** is `coHomGr 1 ♭U' X` with ♭U' := ♭Ab U1ab, the same group
   as card 118's `H¹♭U X`. The two are definitionally equal, but Agda 2.8 compares the two
   group records field by field, proofs included, and does not finish in 5 minutes. So `J-div`
   passes elements between them (cheap) and states the group law through ♭U'. The image condition
   is card 118's own `isInIm (fHom X)`.
5. **Axioms used:** those of card 118, plus `ℚAlgebra`.

**Sign-off:** ☒ approved — 2026-11-26
