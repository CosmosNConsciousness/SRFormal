# Card 139 — P2 Prop "Q_BV is Hamiltonian" with odd ghosts: {S,S} = 0 ⇔ Q_BV² = 0

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.
Replaces card 42's `master_equation` (class (c)).

**Paper reference:** P2 Prop prop:hamiltonian: "Let $S_{BV}:=\langle A^\ddagger,dc\rangle$ (the
classical BV master action). The Hamiltonian vector field of $S_{BV}$ under $\langle\!\langle -, -
\rangle\!\rangle$, $sX:=\{S_{BV},X\}$, satisfies $sc=0$, $sA=dc$, $sA^\ddagger=0$,
$sc^\ddagger=d^*A^\ddagger$, which is $Q_{BV}$ of \eqref{eq:Qbv}. Consequently
$\{S_{BV},S_{BV}\}=0$ (the classical master equation), equivalent to
Proposition~\ref{prop:nilpotent}." Eq. (Qbv): "$Q_{BV}(c,A,A^\ddagger,c^\ddagger) := \big(0,\ dc,\ 0,\
d^*A^\ddagger\big)$". Stage 20 survey, M3.

**Lean file:** `SRFormal/BV/AbelianMaster.lean`

## Lean statements

```lean
-- coordinates: A e, c‡ g even; A‡ e, c g odd; D : Matrix E G ℚ (the coboundary d : C⁰ → C¹),
-- M : Matrix E E ℚ symmetric (a Koszul–Tate term; M = 0 on a graph, P2 Prop curvature-vanishes)
Squad D M := Σ_{e,g} D e g • (A‡ e · c g) + ½ Σ_{e,e'} M e e' • (A e · A e')
theorem hamiltonian_odd : s(c g) = 0 ∧ s(A e) = Σ_g D e g • c g ∧ s(A‡ e) = 0 ∧ s(c‡ g) = Σ_e D e g • A‡ e
                                                     -- P2's four formulas, S = S_BV (M = 0)
theorem selfBr (hM) : (S, S) = 2 • Σ_{e',g} (M * D) e' g • (A e' · c g)
Qlin D M (c, A, A‡, c‡) := (0, D c, M A, Dᵀ A‡)      -- P2's Q_BV at M = 0
theorem master_iff_Qsq (hM) : (S, S) = 0 ↔ ∀ v, Qlin D M (Qlin D M v) = 0
theorem master_equation_odd : (S_BV, S_BV) = 0
theorem sBV_sq : sBV D 0 ∘ₗ sBV D 0 = 0               -- Q_S² = 0 on all functions
theorem master_fails : (Squad 1 1, Squad 1 1) ≠ 0      -- E = G = Unit
theorem wrong_ghost_sign : with ε = +1 on (c, c‡), s(c‡ g) = -Σ_e D e g • A‡ e
```

**Ghost number (Step 1, `SRFormal/BV/GhostNumber.lean`).** The ghost-number derivation N (A ↦ 0,
c ↦ +1, A‡ ↦ −1, c‡ ↦ −2) is an even superderivation, and the BV differential has ghost number
one, for every symmetric M:

```lean
noncomputable def Ngh : OB E G →ₗ[ℚ] OB E G      -- −2 c‡∂/∂c‡ − A‡∂/∂A‡ + c∂/∂c
theorem Ngh_even : IsEvenDer Ngh
theorem Ngh_sBV (hM : M.IsSymm) : Ngh ∘ₗ sBV D M - sBV D M ∘ₗ Ngh = sBV D M
theorem Ngh_sBV_P2 : Ngh ∘ₗ sBV D 0 - sBV D 0 ∘ₗ Ngh = sBV D 0
```

This removes the restriction "parity only, no ghost-number grading".

## Non-vacuity

- **Without odd ghosts the statement is empty; with them it can fail.** Card 42's antibracket
  vanishes for every S, so "{S,S} = 0" carried no information. Here `(S, S) = 2⟨MA, Dc⟩`, and
  `master_fails` exhibits an action with `(S, S) ≠ 0`. The equivalence is then a real statement,
  over the whole family of quadratic actions generating a linear Q.
- **P2's ghost-pair sign is necessary.** With the sign reversed the vector field gives
  `s c‡ = −d*A‡` (`wrong_ghost_sign`), not P2's `Q_BV`.
- **`Qlin` is P2's eq. (Qbv)** at `M = 0`, and `Qlin² = 0 ↔ M D = 0` uses the symmetry of M.

## Differences from the paper

1. **A general finite complex `D`,** covering P2's `d` on C_N with reduced or with based ghosts
   (any basis of the ghost space).
2. **The equivalence is stated for every symmetric `M`.** At P2's `M = 0` both sides hold.
   `master_iff_Qsq` is the content of "equivalent to Proposition~\ref{prop:nilpotent}".

**Sign-off:** ☒ approved — 2026-11-26
