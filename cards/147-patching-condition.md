# Card 147 — P1 Thm 5.1, restricted to its proof's computation: f_i − f_j = i_v d ln g_ij

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`. Class (a) content.
**Cited-dependent row, not counted** (Stage 24 review, decision 3). It rests on Atiyah's classical
description of the infinitesimal automorphisms of a principal bundle:
- **Cited:** M. F. Atiyah, "Complex analytic connections in fibre bundles", Trans. Amer. Math. Soc.
  85 (1957) 181–207;
- **recorded in** `agda/SRFormal/Cohesion/Cited.agda`, section "Atiyah 1957".

**Paper reference:** P1 §5, Thm thm:lie-diff-BV: "Then the Lie algebroid obtained by applying the Lie
differentiation functor: $\mathfrak{Lie}\bigl(\mathrm{Aut}(\mathcal{O})\bigr) \;\simeq\; \mathcal{A}$, is
canonically isomorphic to the \v{C}ech presentation $L_{g_{ij}}$ of the Atiyah Lie algebroid associated
to the principal $U(1)$-bundle $P = \{g_{ij}\}$ underlying~$\mathcal{O}$." Its proof, §5.3: "The principal
$U(1)$-bundle underlying $\mathcal{O}$ is constructed by gluing trivial bundles $U_{i}\times U(1)$ and
$U_{j}\times U(1)$ via the equivalence relation: $(x,u_{i}) \;\sim\; (x,\;u_{j}\cdot g_{ij}(x))$ … Differentiating~\eqref{eq:bundle-gluing}
in the $v$-direction and reading off the induced transformation on the vertical gauge parameters, the
consistency requirement yields: … $f_{i} - f_{j} \;=\; i_{v}\,d\ln g_{ij}.$" and §5.4: "The collection
of local pairs $(v,\{f_{i}\})$ subject to constraint~\eqref{eq:patching} therefore forms exactly the
\v{C}ech presentation of the Atiyah Lie algebroid". Stage 24 survey (8b).

**Lean file:** `SRFormal/Atiyah/Patching.lean`

## Statement (plain language)

**The setting.**
- **Cited.** On a chart U × U(1), with fibre coordinate θ (u = e^θ), an infinitesimal automorphism of
  the bundle is the vector field v + f ∂_θ, where v is a vector field on the base and f a function on
  it. Here this is the definition of a local representative, `lift v f`.
- **The gluing.** (x, u_i) ∼ (x, u_j g_ij(x)) reads θ_i = θ_j + λ_ij, with λ_ij = ln g_ij, a logarithm
  on the overlap. On functions it is the algebra map φ*: θ ↦ θ + λ, x ↦ x.

**Proved.**
- **The patching condition.** v + f_j ∂_θ and v + f_i ∂_θ describe the same vector field of the glued
  bundle, (v + f_j ∂_θ) ∘ φ* = φ* ∘ (v + f_i ∂_θ), if and only if f_i − f_j = v(λ_ij) = i_v d ln g_ij.
  This is P1's eq. (patching), JWZ's eq. (48).
- **Restricted Thm 5.1.** The families (v, {f_i}) that respect every gluing are exactly L_{g_ij}.
- **A Lie algebroid.** L_{g_ij} is closed under the patchwise Atiyah bracket of card 144.
- **Triple overlaps.** Under the cocycle condition (ln g_ij + ln g_jk = ln g_ik + constant), the
  conditions on U_ij and U_jk imply the one on U_ik.

## Lean statements

```lean
lift v f : Derivation ℚ (OC n) (OC n)          -- v + f ∂_θ on ℚ[x^μ, θ]   (Atiyah 1957, cited)
glue lam : OC n →ₐ[ℚ] OC n                      -- x ↦ x, θ ↦ θ + λ
theorem lift_emb : lift v f (emb p) = emb (v p)          theorem glue_emb : glue lam (emb p) = emb p
def Compatible v fi fj lam := ∀ p, lift v fj (glue lam p) = glue lam (lift v fi p)
theorem compatible_iff : Compatible v fi fj lam ↔ fi − fj = v lam      -- **P1 eq. (patching)**
def Lg lam := {a | ∀ i j, a.2 i − a.2 j = a.1 (lam i j)}               -- JWZ's L_{g_ij}, eq. (48)
theorem thm51_local : {a | ∀ i j, Compatible a.1 (a.2 i) (a.2 j) (lam i j)} = Lg lam
theorem Lg_bracket : a ∈ Lg lam → b ∈ Lg lam → brL a b ∈ Lg lam     -- brL = card 144's br per patch
theorem patching_cocycle : lij + ljk = lik + C c → Compatible v fi fj lij → Compatible v fj fk ljk
                         → Compatible v fi fk lik
theorem not_compatible_equal : ¬ Compatible (pderiv 0) 0 0 (X 0)        -- n = 1, ln g = x
theorem compatible_shift : Compatible (pderiv 0) 1 0 (X 0)
theorem vertical_iff : Compatible 0 fi fj lam ↔ fi = fj
```

## Non-vacuity

- **The condition constrains.** With ln g = x on the line and v = ∂_x, equal gauge parameters do not
  glue (`not_compatible_equal`); shifted by v(ln g) = 1 they do (`compatible_shift`).
- **It is derived from the gluing, not imposed.** `Compatible` is the intertwining of the two vector
  fields by the transition map on all functions. `compatible_iff` computes it from the generators x^μ
  and θ.
- **Vertical automorphisms** (v = 0) glue exactly when the gauge parameter is a global function
  (`vertical_iff`).

## Differences from the paper

1. **Cited: the Lie functor and Atiyah's description.** 𝔏𝔦𝔢(Aut 𝒪) is not constructed. Its local
   sections are taken to be pairs (v, f_i), by Atiyah 1957, as in P1 §5.2. So Thm 5.1 itself, the
   canonical isomorphism 𝔏𝔦𝔢(Aut 𝒪) ≃ L_{g_ij}, rests on the citation. Only the patching computation
   of its proof, and the resulting description of L_{g_ij}, are proved. Hence the row is
   cited-dependent and not counted.
2. **Polynomial charts.** Functions on a chart are polynomials in x^μ and θ, and the logarithm
   λ_ij = ln g_ij of the transition function is a polynomial on the overlap. All overlaps are modelled
   on one coordinate patch.
3. **Abelian, U(1).** In the fibre coordinate θ ∈ 𝔲(1) the gluing is a translation, θ ↦ θ + ln g_ij.

**Sign-off:** ☒ approved — 2026-11-26
