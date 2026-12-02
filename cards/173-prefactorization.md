# Card 173 — P2 Defs "Prefactorization Algebra" and "Locally Constant Factorization Algebra"

**Status:** stated (definitions), with the discrete model as an instance. Built with Lean 4 and
Mathlib. No `sorry`. Class (b) specification (Stage 26 review, decision 1). Step 9 of the build
order (E₁/lcFA models).

**Paper reference:**
- P2 Def def:preFA: "A prefactorization algebra $\calF$ on $X$ valued in $\mathsf{Ch}(k)$ consists
  of …
  - (i) For each open set $U\subseteq X$, a cochain complex $\calF(U)$.
  - (ii) For each configuration of pairwise disjoint open subsets $U_1,\ldots,U_m\hookrightarrow V$
    …, a structure map $\nu_{U_1,\ldots,U_m;V}$ …

  Unitality: $\calF(\emptyset)\simeq k$, and the map $k\simeq\calF(\emptyset)\to\calF(U)$ acts as
  the unit for each $U$. Associativity: …"
- P2 Def def:lcFA: "A factorization algebra $\calF$ on a manifold $M$ is \emph{locally constant}
  if for any inclusion $U\hookrightarrow V$ of open contractible subsets of $M$, the structure map
  $\calF(U)\to\calF(V)$ is a quasi-isomorphism".

**Lean file:** `SRFormal/CFA/Prefactorization.lean` (on cards 63–68)

## Lean statements

```lean
structure PreFA (k) (α) : F : CI α → Type, ι (inclusions), ν (causally ordered pairs),
  unit : F CI.empty ≃ₗ[k] k, ι_refl, ι_comp, ν_unit_right, ν_assoc
def PreFA.IsLocallyConstant (P) : Prop     -- ι bijective between nonempty intervals
noncomputable def discrete (k G) : PreFA k α          -- F(I) = k[G] (card 65)
theorem discrete_locallyConstant : (discrete k G).IsLocallyConstant
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `PreFA` | (b) | Def preFA, on P2's causal interval site: unary and binary structure maps (the m-ary ones are their composites, by associativity), unitality, associativity |
| `IsLocallyConstant` | (b) | Def lcFA's condition: ι an isomorphism between contractible opens |
| `discrete`, `discrete_locallyConstant` | (a): non-vacuity, from cards 65, 66 | — |

## Differences from the paper

1. **Values in k-modules**, not Ch(k): the degree-0 (1-categorical) form. "Quasi-isomorphism"
   becomes "isomorphism".
2. **The site** is P2's causal intervals (where disjoint means causally ordered, P2 Lem no-perp),
   not all opens of a manifold. So the m-ary maps for m ≥ 3 are not separate data.
3. **Def FA** (local-to-global for Weiss covers, via the Čech complex) is not stated. It needs the
   Čech complex of chain complexes. The pending row stays, with Rem concat-is-product, which
   depends on it.
4. **Lurie's theorem** (cited) is still not stated. Its homotopy-category form needs E₁-algebras
   and lcFAs in Ch(k) up to quasi-isomorphism (Step 10).

**Sign-off:** ☒ approved — 2026-12-02
