# Card 103 — The X = S² case: H¹(S²; G) = 0 and J(S²) = 0

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P1 §3.3, the paragraph after Thm "Split idempotent and the gauge-fixed
sector" (thm:coreflection): "J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ). … At X = S², where the charge is a class
of π₀Becoming_ω(S²) = ℤ by Lemma two-Z, J(S²) = 0, and Synthesis and Analysis are mutually
inverse bijections on gauge-fixed classes." Stage 11 brief, item 3.

**Agda file:** `agda/SRFormal/SphereJ.agda`

## Paper statement (plain language)

At X = S² on the U(1) level (n = 1), the flat holonomy J(S²) = H¹(S²; ℝ)/H¹(S²; ℤ) is trivial,
and the charge is a class in H²(S²; ℤ) ≅ ℤ.

## Agda statements

```agda
-- G : AbGroup ℓ
S²→K₁-const : (f : S₊ 2 → EM G 1) (s : S₊ 2) → f s ≡ f north
H¹S²≡0 : (x : coHom 1 G (S₊ 2)) → x ≡ 0ₕ 1               -- H¹(S²; G) = 0, every abelian G
isContr-H¹S² : isContr (coHom 1 G (S₊ 2))
H¹S²≅0 : AbGroupEquiv (coHomGr 1 G (S₊ 2)) trivialAbGroup  -- the library's form
-- A B : AbGroup, ϕ : AbGroupHom B A  (B = ℤ, A = ℝ in the paper)
ι : coHom 1 B (S₊ 2) → coHom 1 A (S₊ 2)                    -- the coefficient map
_∼_ : x ∼ y = ∥ Σ[ b ∈ coHom 1 B (S₊ 2) ] x ≡ y +ₕ ι b ∥₁
J-S² : Type                                                -- H¹(S²; A) / H¹(S²; B)
isContr-J-S² : isContr J-S²                                -- J(S²) = 0
isContr-J-S²-ℤ : isContr (J-S² ℤAbGroup ℤAbGroup idGroupHom)
charge-S² : GroupIso (coHomGr 2 (S₊ 2)) ℤGroup             -- H²(S²; ℤ) ≅ ℤ (card 81)
charge-S²-suspension : Iso.fun (fst charge-S²) (Iso.fun (fst Σ-GroupIso) c) ≡ Iso.fun (fst χ₁) c
```

## Library results used

`Cubical.Cohomology.EilenbergMacLane.Base` (`coHom`, `0ₕ`, `_+ₕ_`),
`Cubical.Homotopy.EilenbergMacLane.Base` (`hLevelEM`), `.Properties` (`isConnectedEM`,
`inducedFun-EM`), `Cubical.HITs.Sn.Properties` (`sphereConnected`),
`Cubical.Cohomology.EilenbergMacLane.Groups.Sn` (`Hⁿ[Sᵐ⁺ⁿ,G]≅0`), `Cubical.HITs.SetQuotients`;
card 81 (`χ₁`, `χ₂`, `Σ-GroupIso`, `Σ-charge`); card 95 (`isConnected→Conn`).

## Differences from the paper

1. **Restricted: the cohomology side.** As for C_N (card 102), J(X) as the image of the left corner
   and π₀Becoming_ω(S²) are ∞-topos objects, which are out of reach. What is proved is that
   H¹(S²; ℝ)/H¹(S²; ℤ) is trivial, and that H²(S²; ℤ) ≅ ℤ carries the suspended charge.
2. **ℝ and ℤ are parameters.** Cubical Agda has no real numbers, so the coefficients are any
   abelian groups A and B with a homomorphism B → A. H¹(S²; G) = 0 holds for every abelian G,
   so J(S²) = 0 whatever A, B and the map are.
3. **The proof is the one in the brief.** S² is simply connected and K(G,1) is a 1-type, so a
   map S² → K(G,1) factors through the contractible τ_{≤1}S², hence is constant. K(G,1) is
   connected, so the constant is the base point up to a path. The library's `Hⁿ[Sᵐ⁺ⁿ,G]≅0` gives
   the same result as a group isomorphism.
4. **"Synthesis and Analysis are mutually inverse bijections on gauge-fixed classes"** follows
   from J(S²) = 0 by Lean card 57 (`mutually_inverse_iff`), stated abstractly there. The link
   between the two is not formalized, because π₀Becoming_ω(S²) is out of reach.

**Sign-off:** ☒ approved — 2026-11-22

## Re-based on ʃU(1) (Stage 13)

**Agda file:** `agda/SRFormal/Cohesion/Rebase.agda` (with `--cohesion`)

```agda
Rab = CommRing→AbGroup Rring        ιAb : AbGroupHom ℤAbGroup Rab      -- n ↦ n·1
isContr-J-S²-line : isContr (J-S² Rab ℤAbGroup ιAb)     -- J(S²) = H¹(S²; R)/H¹(S²; ℤ) = 0
```

- The real coefficients are now the line R of the axioms, with ℤ → R the ring map n ↦ n·1 (no
  longer arbitrary parameters).
- **Still restricted:** the cohomology side only. J(S²) as the image of the left corner and
  π₀Becoming_ω(S²) are out of reach.
- **Axioms used:** the line R (a commutative ring). No cohesive axiom is needed for this
  instance; the module takes them all as parameters.

**Sign-off (re-base):** ☐ approved ☐ changes requested
