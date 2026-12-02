# Card 168 — Stage 6's class-level theorems in Agda

**Status:** proved over the Agda hexagon record. Checked with `--cubical --safe --guardedness`.
No postulates. Class (a) for the ported theorems (the same content as Lean cards 55–57), (c) for
Rem no-curvature-detection. Step 4 of the build order (moved from Step 1).

**Paper reference:**
- P1 Def "The Realization maps";
- Thm "Analysis retracts Synthesis";
- Thm "The residual";
- Thm "Split idempotent and the gauge-fixed sector";
- Rem rem:no-curvature-detection: "Any functor factoring through either modality is therefore
  unable to register $\theta_{\Ebom}(\mathcal{O})$, and Theorem~\ref{thm:unit} holds for every
  choice of section for that reason."

**Agda file:** `agda/SRFormal/Cohesion/Stage6Port.agda` (over `Stage6Hexagon`, card 116)

## Agda statements

```agda
record Section H : h, qh : q (h x) ≡ x
record SynthesisMap H σ : S, AS : A (S p) ≡ p, θS : θ (S p) ≡ h (ch p)
inJ O = isInIm j O ;  J-ker, ker-J                        -- J = ker θ ∩ ker A
A-S : A (S p) ≡ p
residual O = θ O − h (ch (A O)) ;  residual-ker-q ;  residual-im-d ;  residual-S
SA-idem : S (A (S (A O))) ≡ S (A O)
A-blind : F' (A O) ≡ F' (A (S (A O))) ;  θ-gap : θ O − θ (S (A O)) ≡ residual O
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `Section`, `SynthesisMap`, `inJ` | (b) | Def "The Realization maps" |
| `J-ker`, `ker-J`, `A-S` | (c), (b) | Thm "Analysis retracts Synthesis" |
| `residual-ker-q`, `residual-im-d`, `residual-S` | (a) | Thm "The residual" |
| `SA-idem` | (a) | Thm "Split idempotent" |
| `A-blind`, `θ-gap` | (c) | Rem no-curvature-detection |

## Non-vacuity

`Stage6Hexagon` has card 116's instance `U1-hexagon X` for every test type X. The theorems apply
to it by application, given a section and a Synthesis map at that X.

## Differences from the paper

1. **Synthesis maps are data.** Lean proves they exist by choice. Without choice, the pointwise
   exactness of the hexagon gives each value only merely.
2. **Not ported:** the additive forms (J divisible, gfQuotientEquiv, total split, additivity
   defect) and the section torsor. They stay in Lean (cards 57–60).

**Sign-off:** ☒ approved — 2026-12-02
