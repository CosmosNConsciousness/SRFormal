# Card 182 — Locally constant prefactorization algebras are factorization algebras (P2 Rem concat-is-product, Prop CFA-ltg)

**Status:** proved, in degree 0. Built with Lean 4 and Mathlib. No `sorry`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`. Step 10a (c), the remainder of Step 9.

**Note (decision of 3 December).** The PaperMap row for P2 Rem concat-is-product is pending again
until Step 10. This card's Lean is unchanged, and Prop CFA-ltg keeps it.

**Paper reference:**
- P2 Rem rem:concat-is-product: "Lemma~\ref{lem:no-perp} shows that $\mathcal{I}$ admits no
  spacelike configurations: every disjoint pair of nonempty intervals is causally ordered. … On a
  one-dimensional totally ordered base, disjointness and causal ordering coincide
  (Lemma~\ref{lem:no-perp}), so concatenation supplies exactly the structure maps that the
  disjointness indexing requires, and $\calF$ is a factorization algebra in the sense of
  Definition~\ref{def:FA}".
- P2 Prop prop:CFA-ltg: "The Causal Factorization Algebra $\calF$ satisfies the local-to-global
  axiom. For any causal cover $\{I_{\alpha}\}$ of $J$, the canonical map
  $\check{C}(\{I_{\alpha}\}, \calF) \xrightarrow{\sim} \calF(J)$ is a quasi-isomorphism."

**Lean file:** `SRFormal/CFA/LocalToGlobal.lean` (on cards 63–66, 173, 181)

## Lean statements

```lean
theorem quasiIso_ε_of_elementwise (X : SimplicialObject.Augmented (ModuleCat k))
    (h0 : surjective ε₀) (h1 : ker ε₀ ⊆ im d₁) (hn : ∀ n, ker dₙ₊₁ ⊆ im dₙ₊₂) : QuasiIso (ε.app X)
noncomputable def cone (j : ι) (n) : cechObj P U n →ₗ[k] cechObj P U (n+1)   -- t ↦ (j, t)
noncomputable def coneAug J hU j : P.F J →ₗ[k] cechObj P U 0
theorem homotopy_of_good : dd (cone z) + cone (dd z) = z        -- on good chains
theorem homotopy_of_good_zero : dd (cone z) + coneAug (ε z) = z
theorem PreFA.isFactorization_of_isLocallyConstant (hlc : P.IsLocallyConstant) : P.IsFactorization
theorem discrete_isFactorization (G) : (discrete k G).IsFactorization
```

## Proof

Let z be a cycle in the Čech complex of a causal cover U of J. Its support is a finite set of
tuples t. Choose a point in every nonempty intersection ⋂U_t and ⋂U_{t∘δ_m}, and a point of J.
By the Weiss condition one member U_j contains all of them. For each such tuple, U_j ∩ ⋂U_t and
⋂U_t are both empty or both nonempty. So the unary map F(U_j ∩ ⋂U_t) → F(⋂U_t) is bijective: by
local constancy (card 173) in the nonempty case, and as an identity in the empty case. Its inverse
defines the cone t ↦ (j, t). The simplicial identities give d∘cone + cone∘d = id on z, so
z = d(cone z). Degree 0 and surjectivity of ε are the same argument with F(U_j) → F(J). No nerve
theorem is needed: the Weiss condition contracts each finite piece of the complex directly.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `discrete_isFactorization` | (a) | "F is a factorization algebra in the sense of Definition def:FA", for the discrete model F(I) = k[G] (cards 65, 66) |
| `PreFA.isFactorization_of_isLocallyConstant` | (a) | Prop CFA-ltg ("For any causal cover … the canonical map … is a quasi-isomorphism"), for every locally constant prefactorization algebra in degree 0 |
| `CI.no_perp_CI` (card 63) | (a), earlier | "every disjoint pair of nonempty intervals is causally ordered"; "disjointness and causal ordering coincide" |
| `PreFA.ν` (card 173) | (b), earlier | "concatenation supplies exactly the structure maps that the disjointness indexing requires" |
| `quasiIso_ε_of_elementwise`, `cone`, `homotopy_of_good`, `homotopy_of_good_zero` | supporting | — |

**Non-vacuity.** The discrete model is an instance for every group G. The hypothesis, local
constancy, is card 173's condition. It cannot be dropped: in the proof it is what makes the cone
well defined between nonempty intersections.

## Differences from the paper

1. **Degree 0 and the discrete model.** P2's F is F(I) = C_•(ΩΓ(♭Ê|_I); k), chains on a loop space,
   which needs the (∞,1)-layer (Step 10). Here F(I) = k[G] (card 65) and, more generally, any
   locally constant prefactorization algebra with values in k-modules.
2. **The proof differs from P2's.** P2's proof of Prop CFA-ltg uses that the cover is by intervals
   (card 64, observation 3). This proof uses the Weiss condition and local constancy. It needs no
   nerve theorem. The finite case is card 181's `cech_quasiIso_of_finite`.

**Sign-off:** ☒ approved — 2026-12-02
