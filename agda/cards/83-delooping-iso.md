# Card 83 — The iterated-delooping isomorphism E ≅ π_{k+1}(K(E, k+1))

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Lem "The shape corner deloops the obstruction group" (lem:delooping-id).
Stage 8 brief, item 4.

**Agda file:** `agda/SRFormal/Delooping.agda`

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

At level ω_n the truncation of the shape corner is the iterated delooping
τ_{≤k+1} Π Ê_ω ≃ B^{k+1}(π₀ hofib(Γη^cov_X)) of the discrete group E carrying the Beck–Chevalley
obstruction. The canonical iterated-delooping isomorphism E → π_{k+1}(Π Ê_ω) places [η] in
π_{k+1}. The proof iterates πₙ(X) ≅ πₙ(Ω B X) = π_{n+1}(B X).

## Agda statements

```agda
-- generic: a loop spectrum K with pointed equivalences e n : K n ≃∙ Ω (K (n+1))
πDeloop : (k : ℕ) → GroupIso (πGr 0 (K 1)) (πGr k (K (suc k)))
ΩDeloop : (k : ℕ) → typ ((Ω^ (suc k)) (K (suc k))) ≃ typ (K 0)
-- Eilenberg–MacLane spaces, any abelian group E
EM≃∙ΩEM+1 : (n : ℕ) → EM∙ E n ≃∙ Ω (EM∙ E (suc n))
π₁EM : GroupIso (AbGroup→Group E) (πGr 0 (EM∙ E 1))
πEM : (k : ℕ) → GroupIso (AbGroup→Group E) (πGr k (EM∙ E (suc k)))      -- E ≅ π_{k+1}(K(E,k+1))
ΩEM : (k : ℕ) → typ ((Ω^ (suc k)) (EM∙ E (suc k))) ≃ fst E
-- K(ℤ, n) as the library's coHomK n
Kn≃∙ΩKn+1 : (n : ℕ) → coHomK-ptd n ≃∙ Ω (coHomK-ptd (suc n))
π₁K : GroupIso ℤGroup (πGr 0 (coHomK-ptd 1))
πK : (k : ℕ) → GroupIso ℤGroup (πGr k (coHomK-ptd (suc k)))              -- ℤ ≅ π_{k+1}(K(ℤ,k+1))
π₂K₂≅ℤ : GroupIso (πGr 1 (coHomK-ptd 2)) ℤGroup                          -- G = ℤ, k = 1
ΩK : (k : ℕ) → typ ((Ω^ (suc k)) (coHomK-ptd (suc k))) ≃ ℤ
```

## Library results used

- `Cubical.Homotopy.Group.Base`: `GrIso-πΩ-π` (π_k(ΩA) ≅ π_{k+1}(A)) and `πIso` (π_k of a pointed
  equivalence).
- `Cubical.Homotopy.Loopspace`: `flipΩIso` and `Ω^≃∙`.
- `Cubical.Homotopy.EilenbergMacLane.Properties`: `Iso-EM-ΩEM+1`, `EM→ΩEM+1-0ₖ`, `EM→ΩEM+1-hom`.
- `Cubical.ZCohomology.Properties`: `Iso-Kn-ΩKn+1`, `Kn→ΩKn+10ₖ`, `Kn→ΩKn+1-hom`.

## Differences from the paper

1. **Stated for abelian E,** as the brief specifies. The k = 0 case for any group E is card 89. For k ≥ 1, B^{k+1}E exists only for abelian E,
   and every E in the series is abelian. The library's EM spaces `EM E n` take an `AbGroup`.
2. **The halting condition is a condition on the corner, P1 eq. (halting) with the shape as a
   parameter.** The lemma's first claim, τ_{≤k+1} Π Ê_ω ≃ B^{k+1}E, is P1 eq. (halting), a
   statement about Ê_ω in an ∞-topos (P1 §2.4.4). Since Stage 10 it is no longer an assumed
   identification. Card 97 (`halting`) proves it for any pointed X standing in for Π Ê_ω: if X is
   k-connected with π_{k+1} X ≅ E, then τ_{≤k+1} X ≃∙ K(E, k+1). So the hypothesis is now "the
   shape corner is k-connected with π_{k+1} ≅ E". Only the shape modality itself remains out of
   reach. What this card proves is the canonical iterated-delooping isomorphism on K(E, k+1).
3. **The isomorphism is the paper's iteration:** π_{k+1}(K(E,k+1)) ≅ π_k(Ω K(E,k+1)) ≅ π_k(K(E,k)),
   down to π₁(K(E,1)) ≅ E. It is proved once for any loop spectrum and instantiated twice: for
   `EM E` (any abelian E), and for `coHomK` (E = ℤ, the model of K(ℤ,n) used in the cohomology
   cards).
4. **Opaque.** `πK`, `ΩK`, `πEM` and `ΩEM` are `opaque`. No statement needs to compute them, and
   keeping them opaque stops Agda's conversion checker from evaluating them on concrete loops
   (card 85).
5. **[η] is not formalized as the Beck–Chevalley class.** The iso places any element of E. That E
   is π₀ hofib(Γη^cov_X) is out of reach (`docs/Roadmap.md`).

**Sign-off:** ☒ approved — 2026-11-22
