# Card 181 — P2 Def "Factorization Algebra" on the causal interval site

**Status:** stated (definition), with one consequence proved. Built with Lean 4 and Mathlib. No
`sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Class (b) specification, like card
173. Step 10a (c), the remainder of Step 9.

**Paper reference:** P2 Def def:FA: "A prefactorization algebra $\calF$ is a \emph{factorization
algebra} if it is multiplicative for disjoint unions and satisfies the \emph{local-to-global axiom}
\cite[{\S}6.1]{CostelloGwilliam1}: for any open cover $\{U_{i}\}$ of $V$ that is a \emph{Weiss
cover} (meaning that for every finite set of points $\{p_{1},\ldots,p_{n}\}\subset V$, there exists
some $U_{i}$ containing all of them), the canonical map from the \v{C}ech complex of $\calF$ to
$\calF(V)$: $\check{C}(\{U_{i}\},\calF) \xrightarrow{\sim} \calF(V)$, is a quasi-isomorphism."

**Lean file:** `SRFormal/CFA/Factorization.lean` (on cards 64 and 173)

## Lean statements

```lean
noncomputable def CI.iInter (V : Fin (n+1) → CI α) : CI α        -- toSet_iInter : = ⋂ j, V j
abbrev cechObj P U n := Π₀ i : Fin (n+1) → ι, P.F (CI.iInter (U ∘ i))
noncomputable def cechMap (f : Fin (m+1) → Fin (n+1)) : cechObj P U n →ₗ[k] cechObj P U m
noncomputable def cechSimplicial P U : SimplicialObject (ModuleCat k)
noncomputable def cech P U J hU : SimplicialObject.Augmented (ModuleCat k)   -- augmented by F(J)
def PreFA.IsFactorization (P) : Prop :=
  ∀ J (ι : Type u) [DecidableEq ι] (U : ι → CI α) (hc : IsCausalCover (fun i => (U i).toSet) J.toSet),
    QuasiIso (AlternatingFaceMapComplex.ε.app (cech P U J _))
noncomputable def cechExtraDegeneracy (hj₀ : J ≤ U j₀) : ExtraDegeneracy (cech P U J hU)
theorem cech_quasiIso_of_mem (hj₀ : J ≤ U j₀) : QuasiIso (ε.app (cech P U J hU))
theorem cech_quasiIso_of_finite [Finite ι] (hc : IsCausalCover …) : QuasiIso (ε.app (cech P U J _))
```

The Čech complex is Mathlib's alternating face map complex of the Čech simplicial module, and the
canonical map is its augmentation `ε` into F(J) in degree 0. `QuasiIso` is Mathlib's.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `cech`, `cechSimplicial` | (b) | "the Čech complex of F", ⊕_{i₀,…,iₙ} F(U_{i₀} ∩ ⋯ ∩ U_{iₙ}) with the alternating sum of the structure maps |
| `PreFA.IsFactorization` | (b) | "for any open cover … that is a Weiss cover …, the canonical map … is a quasi-isomorphism" |
| `cechExtraDegeneracy`, `cech_quasiIso_of_mem`, `cech_quasiIso_of_finite` | (a): the axiom holds for covers containing V, so for every finite causal cover (card 64) | — |

**Non-vacuity.** Card 182 proves `IsFactorization` for every locally constant prefactorization
algebra, in particular for the discrete model. `cech_quasiIso_of_finite` is the step card 64 left
unformalized: the augmented Čech complex of a cover with V as a member is contractible.

## Differences from the paper

1. **Values in k-modules**, not Ch(k), as for card 173. F(U) is a complex concentrated in degree
   0, and the Čech complex is a chain complex of k-modules.
2. **The site is P2's causal intervals** (card 173). Weiss covers are card 64's causal covers by
   intervals. Finite intersections of intervals are intervals (`CI.iInter`), so the Čech complex
   stays on the site.
3. **"Multiplicative for disjoint unions"** is not a separate condition. A disjoint union of
   intervals is not an object of the site, and the binary maps ν of card 173 play its role (P2 Rem
   concat-is-product, card 182).

**Sign-off:** ☒ approved — 2026-12-02
