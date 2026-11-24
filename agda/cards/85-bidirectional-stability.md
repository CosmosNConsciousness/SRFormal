# Card 85 — Bidirectional Stability at U(1): the class equation

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm "Bidirectional Stability" (thm:bidirectional), Steps 2, 2′ and 3 of the
proof, eq. (sigma-equals-eta) and eq. (bidirectional-composite). Stage 8 brief, item 6.

**Agda files:** `agda/SRFormal/Bidirectional.agda`; uses cards 81, 82, 84 and
`agda/SRFormal/Witness.agda`

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

At U(1), let g : X → U(1) be a gauge transformation representing the charge n, so n = g*u. Then

[σ] = Σ(g*u) = (Σg)*Σu = (Σg)*ε*ι = [η]_O,

with:
- u ∈ H¹(K(ℤ,1)) and ι ∈ H²(K(ℤ,2)) the fundamental classes;
- ε : ΣK(ℤ,1) → K(ℤ,2) adjoint to K(ℤ,1) ≃ ΩK(ℤ,2), so ε*ι = Σu;
- [η]_O = (ε ∘ Σg)*ι.

The tautological class pulled back along the state is the state's charge. Then [σ⁻¹] = −n, and
η̄ · σ⁻¹ ≃ refl_refl.

## Agda statements

```agda
u : coHom 1 (coHomK 1)          -- ∣ idfun ∣₂
ι : coHom 2 (coHomK 2)          -- ∣ idfun ∣₂
ε : Susp (coHomK 1) → coHomK 2  -- suspΩ idfun, adjoint of K₁ ≃ ΩK₂
ε*ι≡Σu : ε* ι ≡ Σ₁ (coHomK-ptd 1) u
-- for a based gauge transformation g : S₊∙ 1 →∙ coHomK-ptd 1:
g*u : coHom 1 (S₊ 1)            -- the charge
[σ] : coHom 2 (S₊ 2)            -- Σ₁ (S₊∙ 1) g*u
Σg : S₊ 2 → Susp (coHomK 1)     -- suspFun (fst g)
[η]O : coHom 2 (S₊ 2)           -- (ε ∘ Σg)* ι
class-equation : [σ] ≡ [η]O     -- Step 2
class-is-charge : Iso.fun (fst χ₂) [η]O ≡ Iso.fun (fst χ₁) g*u
θ∙ : ℤ → S₊∙ 1 →∙ coHomK-ptd 1  -- the winding-n gauge transformation
class-θ : (n : ℤ) → Iso.fun (fst χ₂) ([η]O (θ∙ n)) ≡ n
-- Steps 2′ and 3, in π₂(K(ℤ,2)) ≅ ℤ (module Steps = Witness ℤGroup K₂ 1 (invGroupIso π₂K₂) …):
η̄ σ : Path (Path (coHomK 2) (0ₖ 2) (0ₖ 2)) refl refl   -- opaque:
                                  -- η̄ = Steps.loopOf (Iso.fun (fst χ₂) ([η]O g))
                                  -- σ = Steps.loopOf (Iso.fun (fst χ₂) ([σ] g))
σ-class : Steps.Ψf ∣ σ ∣₂ ≡ Iso.fun (fst χ₂) ([σ] g)              -- σ has class n
σ⁻¹-class : Steps.Ψf ∣ sym σ ∣₂ ≡ - (Iso.fun (fst χ₂) ([σ] g))    -- Step 2′: σ⁻¹ has class −n
bidirectional : η̄ ∙ sym σ ≡ refl                                  -- Step 3: η̄ · σ⁻¹ = refl_refl
```

All of these types are written out in the file and checked by Agda. Two kinds of definition are
`opaque`:
- the delooping isomorphisms of card 83, and χ₂ (card 81);
- the abbreviations [σ], η̄ and σ.

Comparing a stated type with a proof's type is then syntactic. The abbreviations are unfolded only
in the lemmas that need them (`unfolding [σ]` for the class equation, `unfolding η̄ σ` for
Steps 2′ and 3).

## Library results used

Card 81 (Σ₁, its naturality, Σ-charge, χ₁, χ₂, π₂K₂), card 82 (θ, charge-θ), card 84 (isSetId²),
and the generic lemmas `loopOf-has-class`, `sym-loop-class`, `loop-sym-cancel` of
`SRFormal.Witness`.

## Differences from the paper

1. **X = S¹ and U(1) = S¹ ≃ K(ℤ,1).** The gauge transformation is a based map S¹ → K(ℤ,1).
2. **The chain is proved as written:**
   - Σ(g*u) = (Σg)*Σu is the naturality of Σ;
   - Σu = ε*ι holds by the construction of ε;
   - (Σg)*ε*ι = (ε ∘ Σg)*ι holds definitionally.

   Under H²(S²) ≅ ℤ the class is the charge, and θ⁽ⁿ⁾ gives n.
3. **[η]_O is a definition here.** The paper defines it the same way, as (ε ∘ Σg)*ι. What is out of
   reach is the reading of [η] as the Beck–Chevalley 2-cell of the causal transition, the
   tautological class of the tower (`docs/Roadmap.md`).
4. **Steps 2′ and 3 are the group law in π₂,** as in the paper: the 2-loop of class −n is the
   inverse path, and η̄ ∙ σ⁻¹ ≡ refl because η̄ and σ represent the same class. The 2-loops are
   chosen representatives (π₂ is a set and Ω²K(ℤ,2) ≃ ℤ).
5. **Not formalized:** the general stage (Thm 4.6's Postnikov reading) and P3 Cor "Constructive
   Sufficiency".

**Sign-off:** ☒ approved — 2026-11-22

## Re-based on ʃU(1) (Stage 13)

**Agda file:** `agda/SRFormal/Cohesion/Rebase.agda` (with `--cohesion`)

```agda
module Stepsʃ = Witness ℤGroup ʃBU1∙ 1 ʃclass isSetΩ²ʃBU1
-- for a based gauge transformation g : S₊∙ 1 →∙ ʃU1∙
gK : S₊∙ 1 →∙ coHomK-ptd 1                      -- g through ʃU(1) ≃ S¹ ≃ K(ℤ,1)
charge-gK : Iso.fun (fst χ₁) (g*u gK) ≡ Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂
η̄ʃ σʃ : typ ((Ω^ 2) ʃBU1∙)                     -- 2-loops in ʃBU(1) (opaque)
σʃ-class : Stepsʃ.Ψf ∣ σʃ ∣₂ ≡ Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ fst g ∣₂      -- σ has class n
σʃ⁻¹-class : Stepsʃ.Ψf ∣ sym σʃ ∣₂ ≡ - (Iso.fun (fst χ₂) ([σ] gK))   -- Step 2′
bidirectionalʃ : η̄ʃ ∙ sym σʃ ≡ refl                                     -- Step 3
```

- The gauge transformation lands in ʃU(1), and the 2-loops live in ʃBU(1). Both are proved from
  the axioms to be K(ℤ,1) and K(ℤ,2) (cards 106, 108). The class of σ is the charge of g in
  π₀(S¹ → ʃU(1)) ≅ ℤ.
- **Still restricted:** P3 takes Π Ê_ω ≃ B²ℤ as given. ʃBU(1) is BU(1), not Π Ê_ω (card 108's
  restrictions). X = S¹. The reading of [η] as the Beck–Chevalley cell is out of reach.
- **Axioms used:** crisp Id-, truncation- and S¹-induction; the line R with characteristic 0; real cohesion in both directions (card 104). Kock–Lawvere is not used.

**Sign-off (re-base):** ☐ approved ☐ changes requested
