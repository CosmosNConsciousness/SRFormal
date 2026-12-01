# Card 164 — P1 §3.1.2, the closed-manifold clause, conditional on de Rham

**Status:** proved conditional on two cited hypotheses, both stated in `Cited.agda`. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. Cited-dependent: not counted. Step 3
(moved from Step 1).

**Paper reference:** P1 §3.1.2 (The Gauge-Fixing Lift): "The projection $\flat_{dR}\Ebom\to
\Pi\flat_{dR}\Ebom$ … On classes at a test object $X$ it is surjective when $X$ is a closed manifold,
every real class having a closed representative (de~Rham's theorem), and when
$\pi_0\mathcal{E}_\omega(X,\Pi\flat_{dR}\Ebom)=0$, as at the $U(1)$ level over $C_N$". The second
clause is card 143.

**Agda files:** `agda/SRFormal/Cohesion/GaugeFixingLift.agda`; `GaugeFixingLink`, `DeRhamSetting`
in `agda/SRFormal/Cohesion/Cited.agda`

## Agda statements

```agda
record GaugeFixingLink g ʃg σg X E : toΛ, toΛ-surj, toH : ∥ X → ʃg ∥₂ ≃ H♭, comm   -- cited, [My] §3.3
lift-surjective : everyClassClosed E → GaugeFixingLink g ʃg σg X E
  → (y : ∥ (X → ʃg) ∥₂) → ∥ Σ[ c ∈ ∥ (X → g) ∥₂ ] ST.map (σg ∘_) c ≡ y ∥₁
closed-manifold-clause : DeRham 𝒮 → ClosedManifold 𝒮 X → GaugeFixingLink g ʃg σg X (seq 𝒮 X k) → …
U1.u1-closed-manifold-clause                     -- σg of the hexagon of B(BU(1)_conn), k + 1 = 2
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `GaugeFixingLink` | cited | [My] §3.3: the classes into ♭_dR are closed forms, those into Π♭_dR are H^{k+1}(X; ♭ℝ), and the projection is the de Rham map |
| `DeRham` (card 109 era) | cited | "every real class having a closed representative (de Rham's theorem)" |
| `lift-surjective`, `closed-manifold-clause` | (a), conditional | "On classes at a test object X it is surjective when X is a closed manifold" |
| `u1-closed-manifold-clause` | (c): instance | the same at the U(1) level |

## Differences from the paper

1. **Two cited inputs, not one.** De Rham's theorem gives surjectivity of [My]'s de Rham map. That
   P1's projection on classes *is* that map is [My] §3.3's construction in the model. It is
   recorded as a second cited hypothesis, `GaugeFixingLink`. Under card 143,
   Π♭_dR Ê_ω ≃∙ K(♭ℝ,2) at U(1), so the H♭ side is internal there. The closed-forms side is not.

**Sign-off:** ☒ approved — 2026-12-01
