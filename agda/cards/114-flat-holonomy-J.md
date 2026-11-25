# Card 114 — J(X), the image of the left corner

**Status:** proved, as statements about pointed sets, for every test type X and crisp higher
group. Checked with `--cubical --safe --guardedness --cohesion`. No postulates. **One claim is
flagged as not given by the synthetic hexagon** (item 3 below).

**Paper reference:** P1 §3.3.1 (The Two Categories):
"J(X) := im(π₀𝓔_ω(X, LeftCorner) → π₀Being_ω(X))", and "It is the image in π₀Being_ω(X) of the
left corner LeftCorner, at which the continuous phase data are measured (§…); equivalently, by
fib(reg^intra) ≃ LeftCorner (fibq), it is the image of the flat classes that the regulator sends
to zero." P1 Thm "Analysis retracts Synthesis" (i): "J(X) = ker θ_* ∩ ker 𝔸". P1 Rem "The choice
of section, and the flat holonomy": "For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the indexing of §…,
J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)." Stage 14 brief, c4.

**Agda file:** `agda/SRFormal/Cohesion/ClassSequences.agda`

## Agda statements

```agda
inJ O = ∥ Σ[ v ∈ [ X , ♭ G∞ ] ] map₂ j v ≡ O ∥₁              -- O ∈ J(X), j = π∞ ∘ (−)♭
J-ker : inJ O → (map₂ θ O ≡ 0g) × (map₂ σG O ≡ 0ʃG)          -- J(X) ⊆ ker θ_* ∩ ker 𝔸
ker-J : map₂ θ O ≡ 0g → map₂ σG O ≡ 0ʃG → inJ O              -- ker θ_* ∩ ker 𝔸 ⊆ J(X)
inFlatKer O = ∥ Σ[ u ∈ [ X , ♭ G ] ] (map₂ σε u ≡ 0ʃG) × (map₂ ε u ≡ O) ∥₁
J→flat : inJ O → inFlatKer O      flat→J : inFlatKer O → inJ O   -- "equivalently, … regulator"
```

## Differences from the paper

1. **The definition and both characterizations are proved,** for [My]'s unstable hexagon, on
   π₀ as pointed sets. 𝔸 is the shape unit G → ʃG, and the regulator is σε : ♭G → ʃG. The left
   corner is ♭G∞.
2. **Restricted: unstable** (crisp higher group G, not Ê_ω), and pointed sets rather than groups
   (card 113, item 1).
3. **Flagged: "J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ)" is not given by the synthetic hexagon.**
   - It needs the hexagon for G with BG = B(BⁿU(1)_conn), a delooping of BⁿU(1)_conn, and the
     identification ♭G∞ ≃ Bⁿ⁻¹♭ℝ-type corners. Neither is formalized.
   - It also needs de Rham's theorem to read the resulting discrete real cohomology as Hⁿ(X; ℝ)
     with smooth representatives. (**Stage 15 correction:** only for the smooth representatives.
     The identification J(X) = H¹(X; ♭ℝ)/H¹(X; ℤ) does not need de Rham; card 117.) That is the cited hypothesis `DeRham` (P1 §3.1.2, §3.2.1;
     [My] Conj 3.3.8).
   - The cohomology side at X = C_N and X = S² is cards 102 and 103.

**Sign-off:** ☒ approved — 2026-11-25

## Stage 15 update

- The hexagon at a delooping of BU(1)_conn now exists (card 116). J(X) is a subgroup of the
  abelian group Being(X).
- Toward "J(X) = H¹(X; ℝ)/H¹(X; ℤ)" at n = 1, card 117 proves ΩBU(1)_conn ≃ ♭U(1). It lists the
  three remaining steps: G∞ ≃ BR_conn, ♭G∞ ≃ B♭R, and ker j = im H¹(X; ℤ). Item 3 stays flagged.

**Sign-off (Stage 15 update):** ☒ approved — 2026-11-25

## Stage 16 update

At n = 1 the flag of item 3 is resolved: card 118 proves J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) for
G = BU(1)_conn and every X, with ♭ℝ the discrete reals and without de Rham. For n ≥ 2 it stays
flagged (Deligne objects, deferred).

**Sign-off (Stage 16 update):** ☐ approved ☐ changes requested
