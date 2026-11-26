# Card 130 — J(X) ≅ H¹(X; ℝ)/H¹(X; ℤ) as groups, with Be(X)'s structure (n = 1)

**Status:** proved, for G = BU(1)_conn and every test type X. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. Uses the cited form classifiers with
FormResolution (card 109), as card 118 does. Class (a) content.

**Paper reference:** P1 §3.3.5, Rem "The choice of section, and the flat holonomy": "For
Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the indexing of §…, J(X)=Hⁿ(X;ℝ)/Hⁿ(X;ℤ)." J(X) := im(π₀𝓔_ω(X,
LeftCorner) → π₀Being_ω(X)) (P1 §3.3.1), a subgroup of the group π₀Being_ω(X). Stage 17, item (c),
the open point of card 118.

**Agda files:** `agda/SRFormal/Cohesion/JGroup.agda`; `agda/SRFormal/EMMaps.agda` (`H-map`)

## Agda statements

```agda
-- EMMaps (plain HoTT): every pointed map K(A,1) →∙ ΩW into a 1-type is an H-map
H-map : (ρ : (EM₁ A , embase) →∙ ((w ≡ w) , refl)) (x y : EM₁ A) → fst ρ (x +ₖ y) ≡ fst ρ x ∙ fst ρ y

-- JGroup, for every X; Be X = Cl X 0 Z, card 116's group on Being(X)
Φ'' : GroupHom (H¹(X; ♭ℝ)) (Be X)           -- card 118's Φ, then Being(X) ≃ Be(X)
ker-Φ'' : (Φ'' a ≡ 1) ≃ ∥ Σ[ c ∈ H¹(X; ℤ) ] gℤ c ≡ a ∥₁        -- ker Φ'' = im H¹(X; ℤ)
J-Be : inJ X O ≃ isInIm Φ'' (Being≃Be X O)                   -- J(X) = im Φ'' in Be(X)
J≅quotient : GroupIso (imGroup Φ'') (H¹(X; ♭ℝ) / ker Φ'')     -- first isomorphism theorem
```

Together: J(X), as a subgroup of card 116's Be(X), is im Φ'' ≅ H¹(X;♭ℝ)/ker Φ'', with
ker Φ'' = im H¹(X;ℤ). That is **J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) as groups**, for the structure P1's
π₀Being_ω(X) carries (from the delooping Ω²Y₄ of BU(1)_conn).

## Non-vacuity

- **The homomorphism property is not a definition.** Be(X)'s product is pointwise loop
  composition in ΩZ ≃ Ω³Y₄, from the delooping. H¹(X;♭ℝ)'s sum is pointwise +ₖ in K(♭ℝ,1). The
  map between them is card 118's j ∘ η followed by the link (card 118, `HexagonLink`).
- **`H-map` uses the target being a 1-type.** The proof is EM₁ elimination into a family of sets,
  and the loop case needs rUnit refl = lUnit refl. Without the 1-type hypothesis the loop case
  would need coherences that fail in general (Whitehead products).
- **The kernel uses card 118's content:** Ψ : K(♭U(1),1) → BU(1)_conn is injective on classes,
  and ker(♭ℝ → ♭U(1)) = im H¹(X;ℤ).
- **Without ♭Λ¹ = ∗** (FormResolution's `Infinitesimal`), ♭G∞ is not K(♭ℝ,1). Then neither the
  map nor the kernel statement is available.

## Differences from the paper

1. **n = 1**, unstable; ℝ is ♭ℝ (card 118, difference 1). n ≥ 2 stays deferred (Deligne objects).
2. **The quotient** is by ker Φ'', shown equal to im H¹(X;ℤ) as subsets (`ker-Φ''`). The quotient
   by im gℤ as a normal subgroup is not built separately.
3. **Axioms used:** those of card 118.

**Sign-off:** ☐ approved ☐ changes requested
