# Card 52 — The HPL dictionary and Spectral Realization as the geometric HPL

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.7, Cor "Synthesis Lift = HPL Inclusion ι_int" (cor:synthesis-iint), Cor
"Analysis Projection = HPL Projection π_int; the BV Pushforward" (cor:Gamma-pint); P2 §6.8, Thm
"Spectral Realization is the Geometric HPL" (thm:SR-is-HPL). Stage 5 brief, item g.

**Lean file:** `SRFormal/HPL/Dictionary.lean`

## Paper statement (plain language)

The perturbed inclusion i_δ = Σ(−Kδ)^k i is the Synthesis lift with perturbative corrections, the
map of fields ι_int. The perturbed projection p_δ = p Σ(−δK)^k is π_int. The BV pushforward is the
pullback along the perturbed inclusion: (p_int 𝓕)(a) = 𝓕(i_δ(a)). Consequently, iterating
Spectral Realization computes the perturbative expansion order by order. Each pass applies one
iteration of the pass operator, and the n-th pass contributes at filtration degree at least n.

## Lean statements

```lean
def iotaInt := P.iδ;   def piInt := P.pδ;   def Kint := P.Kδ
def pushforward (F : A → Y) : B → Y := fun a => F (P.iotaInt a)        -- (p_int 𝓕)(a) = 𝓕(i_δ a)
def interactingSDR : SDR (dA + P.δ) P.dBδ := P.perturbed
theorem interactingSDR_data : i = iotaInt ∧ p = piInt ∧ K = Kint

theorem SR_is_HPL (S) (hK : RaisesBy S.K 0) (δ) (hδ : RaisesBy δ 1) (sq) :
    let P := filteredPerturbation S hK δ hδ sq
    (∀ n a, iLin S δ n a = O S δ a n) ∧                         -- each pass is one iteration
    (∀ n a, O (n+1) - O n ∈ Fil R V (n+1)) ∧                   -- pass n at degree ≥ n+1
    (∀ a n, P.iotaInt a - O S δ a n ∈ Fil R V n) ∧              -- the passes converge to ι_int(a)
    (∀ a, P.iotaInt a = Olim S δ a) ∧
    (∀ F a, P.pushforward F a = F (Olim S δ a)) ∧               -- p_int 𝓕 = 𝓕 on the limit
    Nonempty (SDR (dA + δ) P.dBδ)                                -- (ι_int, π_int, K_int) is an SDR
```

with the series forms i_δ = Σ(−Kδ)^k i and p_δ = p Σ(−δK)^k from card 45.

## Differences from the paper

1. **The corollaries are definitions.** Identifying i_δ with the Synthesis lift and with ι_int of
   Cattaneo–Mnev, and p_δ with the Analysis projection and π_int, is naming. It is recorded by the
   definitions `iotaInt`, `piInt`, `Kint`. Only the classical-limit pushforward is formalized; the
   quantum one (δ + ħΔ_BV) is not.
2. **The theorem's mathematical content is the iteration statement** in the filtered linear
   setting. The geometric reading (Synthesis and Analysis as the cohesive traversal of the hexagon,
   the regulator, eq. (iterative-SR)) is not formalizable here.
3. **Linear δ.** The theorem is stated for a linear perturbation, as for the lifted data of
   §6.6. The non-linear chain is cards 47–50.

**Sign-off:** ☐ approved ☐ changes requested
