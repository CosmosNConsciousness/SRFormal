# Card 184 — The limit of the pass chain solves Maurer–Cartan exactly when a solves the transferred equation

**Status:** proved, both directions. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Prop "Convergence of the intra-node chain" (prop:convergence), item (v),
last sentence. Text of 2 December. Step 1 of 3 December.

**Lean file:** `SRFormal/HPL/MaurerCartan.lean` (on top of card 50's `HPL/PassChain.lean`)

## Paper statement

> "It solves the interacting Maurer--Cartan equation $Q_{\mathrm{free}}\mathcal{O}_\infty+\delta(\mathcal{O}_\infty)=0$
> exactly when $a$ satisfies the transferred equation $p\,\delta(\mathcal{O}_\infty)=0$, by the
> correspondence of Maurer--Cartan elements under homotopy transfer."

In plain language: the limit O_∞ of the pass chain is a fixed point of the pass operator
T_a(x) = i(a) − Kδ(x). The card shows that such a fixed point solves the full equation exactly
when its projection solves the small equation on the harmonic part.

## Lean statements

```lean
def Bianchi (dA) (δ) (D : (ℕ → V) → (ℕ → V) →ₗ[R] (ℕ → V)) : Prop :=
  ∀ x, dA (δ x) = D x (dA x + δ x)                     -- curvature identity of x ↦ dA x + δ x
theorem p_of_fixed (hx : T S δ a x = x) : S.p x = a
theorem mc_residual (hx : T S δ a x = x) :
    dA x + δ x = S.i (dB a + S.p (δ x)) + S.K (dA (δ x))
theorem transferred_of_mc (hx) (hmc : dA x + δ x = 0) : dB a + S.p (δ x) = 0       -- (⇒)
theorem mc_of_transferred (hK : RaisesBy S.K 0) (hB : Bianchi dA δ D)
    (hD : ∀ x, RaisesBy (D x) 1) (hx) (htr : dB a + S.p (δ x) = 0) : dA x + δ x = 0  -- (⇐)
theorem Olim_mc_iff (hK) (hδ : Raises1 δ) (hB) (hD) :
    dA (Olim S δ a) + δ (Olim S δ a) = 0 ↔ dB a + S.p (δ (Olim S δ a)) = 0         -- (v)
theorem Olim_mc_iff_of_closed (…) (ha : dB a = 0) :
    dA (Olim S δ a) + δ (Olim S δ a) = 0 ↔ S.p (δ (Olim S δ a)) = 0                  -- (v), paper's form
theorem bianchi_of_linear (hdA : dA ∘ₗ dA = 0) (δ : linear) (hsq : (dA + δ) ∘ₗ (dA + δ) = 0) :
    Bianchi dA δ (fun _ => -δ)                                                       -- non-vacuity
theorem raises_neg (hδ : RaisesBy δ 1) : RaisesBy (-δ) 1
```

## Proof

**The residual.** Write x = i(a) − Kδx. Apply dA, use that i is a chain map and the homotopy
identity dA K + K dA = 1 − ip on δx. This gives dA x + δ x = i(dB a + pδx) + K(dA(δx))
(`mc_residual`).

**(⇒)** Apply p to dA x + δ x = 0. Since p is a chain map, p i = 1 and p K = 0, and p x = a,
the result is dB a + pδx = 0. Nothing else is used.

**(⇐)** If dB a + pδx = 0, the residual r = dA x + δ x satisfies r = K(dA(δx)) = K(D_x r), by
the curvature identity. If K preserves the ϰ-filtration and D_x raises it by one, then r ∈ F^m
gives r ∈ F^{m+1}. By induction r lies in every F^m. The filtration is separated, so r = 0.

**Where the curvature identity comes from.** For an L∞ perturbation, the L∞ relations give
dA(δx) = D_x(dA x + δ x), with D_x the linearization of Q_free + δ at x, up to sign. This is the
Bianchi identity of the Maurer–Cartan curvature. The card takes it as a hypothesis (`Bianchi`).
`bianchi_of_linear` shows it holds, with D_x = −δ, for every linear perturbation with
(dA + δ)² = 0.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `Olim_mc_iff`, `Olim_mc_iff_of_closed` | (a) | "It solves the interacting Maurer--Cartan equation … exactly when $a$ satisfies the transferred equation $p\,\delta(\mathcal{O}_\infty)=0$" |
| `transferred_of_mc` | (a) | the direction "only when" |
| `mc_of_transferred` | (a) | the direction "when" |
| `mc_residual`, `p_of_fixed` | supporting | — |
| `Bianchi`, `bianchi_of_linear`, `raises_neg` | non-vacuity | "by the correspondence of Maurer--Cartan elements under homotopy transfer" |

**Non-vacuity.** `bianchi_of_linear` gives the hypothesis for every linear perturbation with
(dA + δ)² = 0, and `raises_neg` gives the filtration condition when δ raises the filtration
by one (P2 Thm "pass-filtration").

## Differences from the paper

1. **The transferred equation is dB a + pδ(O_∞) = 0.** The paper writes pδ(O_∞) = 0. The two
   agree when dB a = 0, as for harmonic a with dB = 0 on the moduli (`Olim_mc_iff_of_closed`).
2. **The curvature identity is a hypothesis.** The paper cites the correspondence of
   Maurer–Cartan elements under homotopy transfer. The card uses only the curvature identity,
   which the L∞ relations give. The L∞ relations of all orders on Ŝ(A[1]) are Step 6
   (sign-twisted symmetric coalgebra), not this card.
3. **(⇒) uses only p i = 1, p K = 0 and p a chain map.** It holds for every fixed point, not only
   for the limit.

**Sign-off:** ☒ approved — 2026-12-02
