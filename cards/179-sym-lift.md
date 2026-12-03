# Card 179 — The symmetrization step of the lift to Ŝ(A[1])

**Status:** proved, in general. Built with Lean 4 and Mathlib. No `sorry`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Step 10a (b). It extends card 53. The S_m action on signed tensor
powers is constructed on top of it in card 190 (Step 6 of 3 December).

**Paper reference:** P2 §6.6 (sec:sdr-lift): "Since $\partial$, $\id$ and $(ip)^{\otimes m}$
commute with the symmetric group action, conjugating by $\pi_m$ and $\iota_m$ preserves this
identity, together with the side conditions $\hat K\hat S(i)=0$ and $\hat S(p)\hat K=0$, which
hold summand by summand from $Ki=0$ and $pK=0$. The replacement $\hat K\mapsto\hat K\partial\hat K$
preserves these identities and yields $\hat K^{2}=0$. The symmetrization maps exist because the
ground field $\mathbb R$ has characteristic zero."

**Lean file:** `SRFormal/HPL/SymLift.lean`

## Lean statements

```lean
structure SDR.ConjData S ιA πA ιB πB : Prop   -- π ι = id; e = ι π commutes with ∂_A, ∂_B, i, p
def SDR.conj (h : ConjData S ιA πA ιB πB) :
  SDR (conjD πA ιA dA) (conjD πB ιB dB)       -- (π_A i ι_B, π_B p ι_A, π_A K ι_A), K ↦ K∂K
def avg (u : Rˣ) (ρ : G →* Module.End R M) := u⁻¹ • Σ_g ρ g        -- u = |G|
theorem avg_idem : (u : R) = card G → avg u ρ * avg u ρ = avg u ρ
structure SDR.Equivariant S ρA ρB : Prop      -- G acts, commuting with ∂, i, p
def SDR.avgSDR (hE : Equivariant S ρA ρB) (hu : (u : R) = card G) : SDR … on the invariants
```

## Proof

Write e = ιπ. From e∂ = ∂e, π∂ = ∂_V π and ∂ι = ι∂_V. With ie = ei and pe = ep, conjugating
(SDR1), (SDR2) and the side conditions gives them on V. K itself need not commute with e, as in
the paper: K̂ is "the conjugate", not a restriction. `SDR.ofNoKK` (card 53) supplies K̂ ↦ K̂∂K̂. The
averaging idempotent of a finite group with |G| invertible satisfies the hypotheses.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `SDR.conj` | (a) | "conjugating by π_m and ι_m preserves this identity, together with the side conditions … The replacement K̂ ↦ K̂∂K̂ … yields K̂² = 0" |
| `avg`, `avg_idem`, `SDR.avgSDR` | (a) | "The symmetrization maps exist because the ground field has characteristic zero" (|G| = m! invertible) |

**Non-vacuity.** Any SDR with the trivial group action is an instance. The statement allows K not
to commute with the action, as at P2's (ip)^{⊗r} ⊗ K ⊗ id^{⊗s}.

## Differences from the paper

1. **General group, not S_m on Sym^m(A[1]).** This card is the general step. Since Step 6 of
   3 December the S_m action with Koszul signs, Sym^m and the product Ŝ = Π_m are constructed on
   top of it (card 190).
2. **Coderivations and the HPL on Ŝ(A[1])**: the HPL on Ŝ(A[1]) is card 190; coderivations on the
   tensor coalgebra and the K̂ ↦ K̂∂K̂ question are card 191.

**Sign-off:** ☒ approved — 2026-12-02
