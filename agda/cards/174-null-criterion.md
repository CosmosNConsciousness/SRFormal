# Card 174 — A null-homotopy criterion for maps out of K(A,1)

**Status:** proved. Generic; no axioms. Checked with `--cubical --safe --guardedness`. No
postulates. A supporting lemma for card 172 (P2 Main Theorem (iii)); it is not a paper row and is
not counted.

**Paper reference:** none directly. It is the step "the composite is null iff the pushed-out
extension splits" behind P2 Thm thm:main (iii): "At the $U(1)$ level the composite of $\regintra$
with the rationalization $K(\mathbb Z,2)\to K(\mathbb Q,2)$ of its target is null-homotopic".

**Agda file:** `agda/SRFormal/NullCriterion.agda`

## Agda statements

```agda
Bhom : AbGroupHom A B → EM₁ (AbGroup→Group A) → EM₁ (AbGroup→Group B)     -- K(p,1)

module Fibre (f : X → Y) (y₀ : Y)       -- T = Σ x (f x ≡ y₀); Fam t = (snd t ≡ snd t)
  ι      : (t : T) → Fam t → t ≡ t                          -- fibre loops
  ι-inj  : isGroupoid X → (t : T) → ι t q ≡ ι t q' → q ≡ q'
  κ≃     : (t : T) → Fam t ≃ Path (y₀ ≡ y₀) refl refl       -- Fam t ≅ Ω²Y, a homomorphism (κ-hom)
  central : ι t q ∙ γ ≡ γ ∙ ι t q                           -- fibre loops are central

module Criterion (E A B : AbGroup) (p : E → A) (i : B → E)
    (psurj : p surjective) (pi0 : p ∘ i = 0) (ker : ker p ⊆ im i)
    (Y2 : isOfHLevel 4 Y) (y₀ : Y) (f : K(A,1) → Y) (N : (y : K(E,1)) → f (K(p,1) y) ≡ y₀)
  F  = Fam t₀ ;  λB : fst B → F ;  λB-hom
  null-criterion : ∥ Σ[ φ ∈ (fst E → F) ] φ a homomorphism × (φ ∘ i = λB) ∥₁
                 → ∥ ((x : K(A,1)) → f x ≡ y₀) ∥₁
```

## Proof

- Let T = Σ (x : K(A,1)) (f x ≡ y₀), a 1-type. A null-homotopy of f is a section of
  fst : T → K(A,1). By EM₁-recursion a section is a homomorphism ψ : A → Ω(T, t₀) lifting the
  loops.
- N gives such a lift ψ' : E → Ω(T, t₀) of p.
- The fibre loops ι : F → Ω(T, t₀) are central. Conjugation by a loop is transport in
  t ↦ (snd t ≡ snd t), which is trivial because that family is uniformly ≃ Ω²Y.
- On the kernel, ψ' = ι ∘ λ.
- With φ : E → F extending λ, ψ'' = ψ' · ι(φ)⁻¹ is a homomorphism that kills the kernel. It
  descends along the surjection p.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `null-criterion` | (a), supporting | the splitting of the pushed-out extension makes the composite null (card 172's proof) |

**Non-vacuity.** It is used in card 172 with Y = K(ℚ,2), B = ♭ℤ, A' any finite direct sum of
cyclic groups with a homomorphism ψ : A' → ♭U(1), and E' the pull-back of ♭ℝ → ♭U(1) along ψ. Its
hypothesis is met by explicit division in ℚ (`fincyc-extends`, `FGExtension.agda`); the torus
case A' = ℤ² is not automatic, since H²(T²; ℚ) = ℚ. (Until 3 December the hypothesis was met on
A = ♭U(1) itself by `QInjective`, Baer's theorem, now removed.)

## Differences from the paper

None. The paper does not state the criterion; it is a step of the proof.

**Sign-off:** ☒ approved — 2026-12-02
