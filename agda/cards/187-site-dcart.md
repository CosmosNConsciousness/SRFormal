# Card 187 — P1 Lemma "The site dCart": a cited hypothesis (Layer 2)

**Status:** cited hypothesis (Layer 2, decision 2). Not proved; not counted. Nothing postulated.

**Paper reference:** P1 §2.1 (sec:tower), Lemma "The site $dCart$" (lem:dcart), new in the text of
2 December. Step 1 of 3 December.

**Where it lives:** `agda/SRFormal/Cohesion/Cited.agda` (header note); the cohesion axioms of
`agda/SRFormal/Cohesion/Axioms.agda` are the module parameters it supports.

## Paper statement

> "Every object of $dCart$ has a point and a contractible underlying space, $dCart$ is closed
> under finite products, and a good open cover has a \v{C}ech nerve that is degreewise a
> coproduct of representables and has contractible realization. On the objects
> $\mathbb{R}^{n}\times D$ with $D$ $0$-truncated, these are the conditions of
> \cite[Prop.\ 4.4.8]{Schreiber2013}."

followed by:

> "\textbf{Assumption.} For points $D$ that are not $0$-truncated, the verification of
> \cite[Prop.\ 4.4.8]{Schreiber2013} holds for the $\infty$-site $dCart$."

In plain language: the site of derived Cartesian spaces ℝⁿ × D satisfies the conditions under
which sheaves on it form a cohesive ∞-topos. The paper proves this for the ordinary (0-truncated)
points D and assumes it for the others.

## Decision: stated as a Layer 2 hypothesis, not proved

The lemma is about derived smooth manifolds (Spivak 2010), Čech nerves of good open covers of ℝⁿ
and their geometric realization (a nerve theorem). None of these is available in Mathlib or in
agda/cubical: there are no derived manifolds, and the nerve theorem for good covers is not
formalized. So the lemma is recorded as a cited hypothesis, like card 167's "the shape of a
closed manifold is its homotopy type".

**How it enters.** The synthetic layer does not construct the topos E_dSt. It works inside a
cohesive type theory whose axioms (crisp induction, ♭ and ʃ, the line R with Kock–Lawvere, real
cohesion) are module parameters of `Cohesion/Axioms.agda`. Lemma dcart, with the Assumption, is
what makes Sh_∞(dCart) a model of those axioms (Schreiber Prop 4.4.8, Prop 3.4.18). So it is a
statement about the model, and a development that uses the axioms uses it only through that
model. No Agda or Lean statement depends on it as a term.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| — (cited) | cited hypothesis | Lemma dcart, and the Assumption after it |

**Not counted.** Cited rows are not formalization targets.

## Differences from the paper

1. **The paper proves the 0-truncated case** (by Schreiber §4.5) and assumes the rest. Both are
   cited here; neither is formalized.

**Sign-off:** ☒ approved — 2026-12-02
