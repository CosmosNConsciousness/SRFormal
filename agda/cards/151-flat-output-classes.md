# Card 151 — P1 Rem "The flat output and the charge are different data": the flat output's classes

**Status:** proved. Checked with `--cubical --safe --guardedness --cohesion`. No postulates. Class
(a) content. The generic lemma uses no cohesion. The U(1) instance uses the cited form classifiers
through BU(1)_conn, as cards 116–120 and 128 do.

**Paper reference:** P1 Rem rem:flat-vs-charge: "The \emph{flat output} of a pass is the point
$\sigma^{\flat}\in\infty\mathrm{Grpd}(\Pi X,\Gamma\widehat{\mathbb{E}}_\omega)$ just extracted, a map
into the coefficient object $\Gamma(\flat\widehat{\mathbb{E}}_\omega)\simeq\Gamma\widehat{\mathbb{E}}_\omega$;
for $\Pi X\simeq S^{1}$ and $\Omega^\infty\widehat{\mathbb{E}}_\omega\simeq\mathbf{B}U(1)_{\mathrm{conn}}$
its components form $\mathrm{Hom}(\pi_1(X),U(1))\cong U(1)$, the holonomy, a continuum." Step 0
audit (pending → Step 1).

**Agda files:** `agda/SRFormal/EM1Classes.agda` (generic), `agda/SRFormal/Cohesion/FlatOutputU1.agda`
(at U(1))

## Agda statements

```agda
EM₁-HSpace     : HSpace (EM∙ A 1)                    -- K(A,1), A abelian, under +ₖ
S¹-classes-EM₁ : Iso ∥ (S¹ → EM A 1) ∥₂ (fst A)     -- Hom(π₁S¹, A) ≅ A (cards 89, 92)
flat-output-classes : Iso ∥ (S¹ → ♭ BU1conn) ∥₂ ♭U1  -- **the flat output's components ≅ U(1)**
```

Here ΓÊ = ♭BU(1)_conn (Γ is ♭ on crisp data) ≃ K(♭U(1),1) (card 128, `ΓÊ≃B♭U`). ♭U(1) is U(1)
with the discrete topology.

## Non-vacuity

- **The two class sets are different groups.** The flat output's is ♭U(1) (here), the charge's is
  ℤ (cards 24, 82). The remark's "neither is a homotopy group of the other" is card 129 at π₂:
  π₂(ΓÊ) = 0 while π₂(ΠÊ) ≅ ℤ.
- **Not claimed:** that ♭U(1) has more than one element. That needs an element of the line outside
  ℤ, which the ring axioms do not provide.

## Differences from the paper

1. **ΠX ≃ S¹ is taken as X = S¹.** For a crisp X with ʃX ≃ S¹ the classes agree, because ♭BU(1)_conn
   is discrete (card 143's argument).
2. **"a continuum"** is interpretive: in the synthetic setting ♭U(1) is the underlying discrete group.

**Sign-off:** ☒ approved — 2026-12-01
