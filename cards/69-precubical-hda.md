# Card 69 — Precubical sets, HDAs, pass graphs and C_N

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.1, Def "Higher-Dimensional Automaton" (def:HDA), eq. (precubical-id).
Stage 7 brief, item c.

**Lean file:** `SRFormal/HDA/Precubical.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

A precubical set has sets X_n of n-cubes and face maps ∂^α_i : X_n → X_{n−1} (α ∈ {0,1},
1 ≤ i ≤ n) with ∂^α_i ∂^β_j = ∂^β_{j−1} ∂^α_i for i < j. An HDA is a precubical set: states,
transitions, squares, …. A pass graph is a precubical set of dimension one. A single worldline C_N
has no cubes above dimension one.

## Lean statements

```lean
structure Precubical where
  X : ℕ → Type
  face : ∀ n, Fin (n + 1) → Bool → X (n + 1) → X n
  face_face : ∀ n (i j : Fin (n + 1)), i ≤ j → ∀ α β (x : X (n + 2)),
    face n i α (face (n + 1) j.succ β x) = face n j β (face (n + 1) i.castSucc α x)
def oneDim (V E : Type) (s t : E → V) : Precubical      -- X 0 = V, X 1 = E, X (n+2) = Empty
theorem oneDim_no_higher (V E s t n) : IsEmpty ((oneDim V E s t).X (n + 2))
def cycle (N : ℕ) [NeZero N] : Precubical := oneDim (Fin N) (Fin N) id (· + 1)   -- C_N
theorem cycle_no_higher (N n) : IsEmpty ((cycle N).X (n + 2))
def point : Precubical
```

## Differences from the paper

1. **Index shift.** In Lean, `face n i α` is ∂^α_{i+1}, and the identity for paper indices i < j
   becomes the 0-indexed form with i ≤ j and `j.succ`. This is the same identity.
2. **Only the combinatorial structure.** The physical reading of the cubes (vacuum states,
   passes, concurrency) is not formalized.
3. **The cubical completion.** X^Γ (degeneracies and connections adjoined freely) is not
   constructed. Mathlib has no cubical sets with connections (`docs/Roadmap.md`). All results in
   cards 69–79 are about the precubical set itself, which is what P2 computes with. (Since Step 7
   the completion is stated as a left adjoint, card 171.)
4. **Checked against a printed source (Step 7 of 3 December, card 192).** The identity is
   Grandis–Mauri (TAC 11 (2003)) relation (5), first line, dualized (`precubical_identity`), and
   every presheaf on the precubical site gives a `Precubical` (`PrecubicalSet.toPrecubical`).

**Sign-off:** ☒ approved — 2026-11-21
