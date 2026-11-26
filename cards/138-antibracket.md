# Card 138 — The BV antibracket and Q_S² = ½ Q_{(S,S)}

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.

**Paper reference:** P2 §sec:antibracket: "The construction of \eqref{eq:bv-complex}--\eqref{eq:Qbv}
carries a canonical odd-symplectic pairing $\langle\!\langle -, - \rangle\!\rangle$, inherited from the
shifted-dual construction $A_{\mathcal G}\oplus A_{\mathcal G}^\vee[-1]$: $\langle\!\langle -, -
\rangle\!\rangle(A,A^\ddagger):=\langle A,A^\ddagger\rangle$, $\langle\!\langle -, - \rangle\!\rangle(c,c^\ddagger):=-\langle
c,c^\ddagger\rangle$, all other pairings zero". Proof of Prop prop:hamiltonian: "The equivalence of
$Q_{BV}^2=0$ with the classical master equation for a quadratic $S_{BV}$ generating $Q_{BV}$ is
standard BV formalism (see e.g.\ \cite{Cattaneo2026}, \S 2)." Stage 20 survey, M2.

**Lean file:** `SRFormal/Super/Antibracket.lean`

## Lean statements

```lean
-- coordinates in pairs k: even x k (derivative u k), odd θ k; weights ε k
ham σ F := Σ_k (σ ε_k) ∂_{θ_k}F · ∂_{x_k} + Σ_k ε_k ∂_{x_k}F · ∂_{θ_k}   -- G ↦ (F, G)
theorem ham_odd  (hS : S ∈ Opar 0) : IsOddDer (ham C ε 1 S)       -- Q_S is odd
theorem ham_even (hT : T ∈ Opar 1) : IsEvenDer (ham C ε (-1) T)
theorem br_self (hS) : (S, S) = 2 • Σ_k ε_k • (∂_{x_k}S · ∂_{θ_k}S)
theorem ham_sq (hS) ... : ham 1 S ∘ₗ ham 1 S = (1/2) • ham (-1) (S, S)    -- Q_S² = ½ Q_{(S,S)}
theorem ham_sq_eq_zero (hS) ... (hme : (S, S) = 0) : ham 1 S ∘ₗ ham 1 S = 0
```

With pairs (A, A‡) weighted `ε = +1` and pairs (c‡, c) weighted `ε = −1` (P2's pairing signs), `ham`
is the standard BV bracket `Σ F∂⃖_φ ∂⃗_{φ‡}G − F∂⃖_{φ‡}∂⃗_φ G` in left derivatives (card 139 checks
P2's four formulas with it).

## Non-vacuity

- **`(S, S)` is not identically zero.** `br_self` shows it is `2 Σ ε ∂_xS ∂_θS`. Card 139 exhibits
  an `S` with `(S, S) ≠ 0` (`master_fails`). In card 42's even model the same expression vanishes
  for every `S`.
- **`ham_sq` is the special graded Jacobi identity.** It is proved on generators: on `θ_j` from
  ∂ commutation and the centrality of even elements, on `x_j` from the anticommutation
  `∂_θk ∂_θj = −∂_θj ∂_θk` and of odd elements. Both sides are even superderivations, so `SDer_ext`
  gives equality on all of 𝒪.

## Differences from the paper

1. **Only "master equation ⇒ Q_S² = 0" in this generality.** The converse needs "an odd element
   with all derivatives zero is zero". It is proved where it is used: for quadratic actions by
   coefficient extraction (card 139), and for actions linear in antifields by a closed formula for
   `(S, S)` (card 141).
2. **Constant odd-symplectic structure** (Darboux coordinates), as on P2's finite complex.

**Sign-off:** ☒ approved — 2026-11-26
