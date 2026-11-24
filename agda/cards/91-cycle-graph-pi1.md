# Card 91 — The pass graph C_N is the circle: π₁(C_N) ≅ ℤ

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P2 Cor "Discretization by large gauge equivalence" (Cor 6.14): the quotient
is U(1), "matching the moduli of flat U(1)-connections Hom(π₁(C_N), U(1)) of [P1 §4.6]"; P1 §4.6
and Lem "Charge is the large gauge quotient" at the test object X = Disc|C_N|. Stage 9 brief,
item 3. Closes the gap recorded in Lean cards 24 and 28.

**Agda file:** `agda/SRFormal/CycleGraph.agda`

## Paper statement (plain language)

The flat U(1)-connections on C_N form Hom(π₁(C_N), U(1)) ≅ U(1), with π₁(C_N) ≅ ℤ. At
X = Disc|C_N| the charge is [|C_N|, K(ℤ,1)] ≅ ℤ.

## Agda statements

```agda
data Cyc (M : ℕ) : Type where           -- |C_N|, N = M + 1 vertices v₀ … v_M
  v : Fin (suc M) → Cyc M
  e : (j : Fin M) → v (weakenFin j) ≡ v (suc j)        -- e_j : v_j → v_{j+1}, j < M
  close : v (fromℕ M) ≡ v zero                        -- e_M : v_M → v₀
pathTo : (f : Fin (suc M) → A) → (path data) → (j : Fin (suc M)) → f zero ≡ f j
pathTo-suc, pathTo-cong, pathTo-refl
φ : Cyc M → S¹;  ψ : S¹ → Cyc M;  φψ;  ψφ
Cyc≅S¹ : Iso (Cyc M) S¹;  Cyc≃S¹ : Cyc M ≃ S¹                    -- |C_N| ≃ S¹
π₁Cyc≃ΩS¹ : (v zero ≡ v zero) ≃ ΩS¹;  π₁Cyc≃ℤ : (v zero ≡ v zero) ≃ ℤ   -- π₁(C_N) ≅ ℤ
π₁Cyc-hom : equivFun π₁Cyc≃ℤ (p ∙ q) ≡ equivFun π₁Cyc≃ℤ p + equivFun π₁Cyc≃ℤ q
π₁Cyc-generator : equivFun π₁Cyc≃ℤ (P (fromℕ M) ∙ close) ≡ pos 1   -- once round the cycle ↦ 1
π₀Map-Cyc≅ℤ : Iso ∥ (Cyc M → S¹) ∥₂ ℤ                              -- [|C_N|, U(1)] ≅ ℤ
```

## Library results used

`Cubical.HITs.S1` (`ΩS¹Isoℤ`, `winding`, `winding-hom`, `windingℤLoop`), `Cubical.Data.FinData`,
`Cubical.Foundations.Path` (`PathP≡compPath`, `PathP≡doubleCompPathʳ`, `flipSquare`), card 82
(`π₀Map-S¹≅ℤ`).

## Differences from the paper

1. **The realization |C_N| is a higher inductive type.** It has N = M + 1 vertex constructors and
   N edge constructors: e_j for j < M, and the closing edge e_M : v_M → v₀. This is the paper's C_N,
   with edges indexed mod N, j ↦ j + 1. The equivalence holds for every N ≥ 1; the series uses
   N ≥ 2.
2. **π₁(C_N) ≅ ℤ is proved here; Hom(ℤ, U(1)) ≅ U(1) is Lean card 28.** Together they give the
   flat moduli Hom(π₁(C_N), U(1)) ≅ U(1), across the two systems. Neither system states the
   composite in one place.
3. **U(1) is S¹ in π₀Map-Cyc≅ℤ**, as in card 82. That is the homotopy form of P1 Lem
   large-gauge-charge at X = |C_N|, the paper's test object.

**Sign-off:** ☒ approved — 2026-11-22

## Re-based on ʃU(1) (Stage 13)

**Agda file:** `agda/SRFormal/Cohesion/Rebase.agda` (with `--cohesion`)

```agda
π₀Map-Cyc-ʃU1≅ℤ : (M : ℕ) → Iso ∥ (Cyc M → ʃ U) ∥₂ ℤ      -- [|C_N|, ʃU(1)] ≅ ℤ
```

- The U(1) clause now uses ʃU(1), the shape of U(1) = R/ℤ, proved ≃ S¹ from the axioms
  (card 106). π₁(C_N) ≅ ℤ itself uses no axioms.
- **Axioms used** (for the U(1) clause only): crisp Id- and S¹-induction; the line R with
  characteristic 0; real cohesion (discrete ⇒ R-null).

**Sign-off (re-base):** ☐ approved ☐ changes requested
