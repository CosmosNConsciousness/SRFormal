# Card 80 — ΩS¹ ≃ ℤ by encode–decode

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P1 §4.1, the paragraph "Spectral Realization at this level is the
encode–decode identification ΩS¹ ≃ ℤ through the universal cover ℝ → U(1)". Stage 8 brief, item 1.

**Agda file:** `agda/SRFormal/Circle.agda`

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

Spectral Realization at the U(1) level is the encode–decode identification ΩS¹ ≃ ℤ through the
universal cover:
- decoding n to the n-fold loop is Synthesis of the winding-n state;
- encoding reads the winding off the cover;
- encode after decode is the identity A ∘ S_h = id of Thm unit.

## Agda statements

```agda
cover : S¹ → Type                      -- = helix, the universal cover with fibre ℤ
cover-fibre : cover base ≡ ℤ
cover-loop : (n : ℤ) → transport (cong cover loop) n ≡ sucℤ n
decode-ℤ : ℤ → ΩS¹                     -- = intLoop, n ↦ loopⁿ
decode-zero : decode-ℤ (pos zero) ≡ refl
decode-pos : (n : ℕ) → decode-ℤ (pos (suc n)) ≡ decode-ℤ (pos n) ∙ loop
decode-neg : (n : ℕ) → decode-ℤ (negsuc (suc n)) ≡ decode-ℤ (negsuc n) ∙ sym loop
decode-negsuc-zero : decode-ℤ (negsuc zero) ≡ sym loop
encode-ℤ : ΩS¹ → ℤ                     -- = winding
encode-is-transport : (p : ΩS¹) → encode-ℤ p ≡ transport (cong cover p) (pos zero)
encode-decode : (n : ℤ) → encode-ℤ (decode-ℤ n) ≡ n      -- A ∘ S_h = id at U(1)
decode-encode : (p : ΩS¹) → decode-ℤ (encode-ℤ p) ≡ p
ΩS¹≃ℤ : ΩS¹ ≃ ℤ
decode-hom : (a b : ℤ) → decode-ℤ a ∙ decode-ℤ b ≡ decode-ℤ (a + b)
encode-hom : (p q : ΩS¹) → encode-ℤ (p ∙ q) ≡ encode-ℤ p + encode-ℤ q
-- the total space of the cover is contractible (it stands in for ℝ)
isSetCover : (x : S¹) → isSet (cover x)
encodeDecode : (x : S¹) (y : cover x) → encode x (decode x y) ≡ y      -- over every point
pathsFrom-base≃cover : (x : S¹) → (base ≡ x) ≃ cover x
isContrTotalCover : isContr (Σ S¹ cover)
```

## Library results used

`Cubical.HITs.S1.Base`: `helix`, `winding`, `intLoop`, `windingℤLoop`, `decodeEncode`,
`intLoop-hom`, `winding-hom`. `Cubical.Foundations.Univalence`: `uaβ`.

## Differences from the paper

1. **The cover is the library's ℤ-fibred family, not ℝ → U(1).** The universal cover is the type
   family `helix` over the circle HIT, with fibre ℤ and the loop acting by successor. The real line
   with its covering map onto U(1) is not available in Cubical Agda.
   - **The contractible total space stands in for ℝ.** `isContrTotalCover` proves that the total
     space Σ S¹ helix is contractible. This is the homotopy content of "ℝ → U(1) is the universal
     cover": a cover with contractible total space and fibre ℤ.
   - The proof extends encode–decode from the base point to every point of S¹ (`encodeDecode`).
     That gives a fibrewise equivalence (base ≡ x) ≃ helix x. So the total space is equivalent to
     the singleton Σ S¹ (base ≡ _), which is contractible.
   - The library has no ready-made lemma for this.
2. **U(1) is S¹,** the homotopy type of U(1).
3. **"Synthesis" and "Analysis" are readings.** encode ∘ decode = id is identified with Thm unit's
   A ∘ S_h = id at U(1) as the paper says. The class-level theorem itself is Lean card 55. The
   Agda statement is the loop-space equation.

**Sign-off:** ☒ approved — 2026-11-22

## Re-based on ʃU(1) (Stage 13)

**Agda file:** `agda/SRFormal/Cohesion/ShapeCover.agda` (with `--cohesion`)

```agda
𝒢 : ʃ U → Type                                  -- the cover R → U(1), descended to ʃU(1)
total≃ʃR : Σ (ʃ U) 𝒢 ≃ ʃ R                      isContrTotal : isContr (Σ (ʃ U) 𝒢)
y₀ = ∣ π 0r ∣      g₀ : 𝒢 y₀ = (0 , refl)        liftP p = subst 𝒢 p g₀   -- lift from 0
liftP-is-transport : liftP p ≡ transport (cong 𝒢 p) g₀
encode : y₀ ≡ y₀ → ℤ                            -- the coordinate of the lift: reads the winding off the cover
Ωʃ≃ℤ : (y₀ ≡ y₀) ≃ ℤ        decode = invEq Ωʃ≃ℤ
encode-decode : encode (decode n) ≡ n           decode-encode : decode (encode p) ≡ p
lift-decode : fst (liftP (decode n)) ≡ ι n      -- the lift of decode n from 0 ends at n ∈ R
encode-hom : encode (p ∙ q) ≡ encode p + encode q          decode-hom
gen = decode (pos 1)        lift-gen : fst (liftP gen) ≡ ι (pos 1)
decode-zero, decode-pos : decode (pos (suc n)) ≡ decode (pos n) ∙ gen, decode-neg, decode-negsuc-zero
```

- **The restriction is gone.** The cover is the quotient map π : R → U(1) itself, with R the
  line and U(1) = R/ℤ (card 107). Its fibres are discrete ℤ-torsors, so they descend to a family
  𝒢 over ʃU(1), as in card 108 one level down. The total space is ʃR, which is contractible. So
  (y₀ ≡ y) ≃ 𝒢 y.
- encode p is the end point of the lift of p from 0. It is a group isomorphism, because the
  deck action of ℤ commutes with lifting. decode n is the n-fold loop of the generator, and the
  lift of the generator from 0 ends at 1.
- π₁(U(1)) is read as π₁(ʃU(1)), the fundamental group of the shape.
- **Axioms used:** crisp Id-, truncation- and S¹-induction; the line R with characteristic 0; real cohesion in both directions (card 104). Kock–Lawvere is not used.

**Sign-off (re-base):** ☐ approved ☐ changes requested
