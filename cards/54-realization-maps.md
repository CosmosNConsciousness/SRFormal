# Card 54 — The class-level setting and the Realization maps

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 §3.3.1 Def "Being and Becoming" (on classes at a test object X); §3.3.2,
Def "The Realization maps" (def:SA-functors). Stage 6 brief, the setting and item a.

**Lean file:** `SRFormal/Classes/Basic.lean`

Setting for cards 54–62 (`SRFormal/Classes/Basic.lean`): abelian groups Be (π₀Being(X)),
Bc (π₀Becoming(X)), F (π₀ of ♭_dR Ê), P (π₀ of Π♭_dR Ê), L (π₀ of the left corner), D (π₀ of
Π_dR Ê), with homomorphisms θ : Be → F, A : Be → Bc, q : F → P, ch : Bc → P, j : L → Be,
d : D → F. A `Hexagon` records exactly the hypotheses of the brief:
- exactness of L →j Be →(θ, A) F ⊕ Bc →(q − ch) P, split into `exact_left` (im j = ker(θ, A)),
  `square` (q θ = ch A) and `exact_right` (ker(q − ch) ⊆ im(θ, A));
- `ker_q` (ker q = im d, eq. fibq).

A `Section` is a function h : P → F with q ∘ h = id and h 0 = 0, not necessarily additive.

## Paper statement (plain language)

J(X) := im(π₀(left corner) → π₀Being(X)) is the flat holonomy. A class O is gauge-fixed over p if
A(O) = p and θ(O) = h(ch p). A Synthesis map sends each p to a class gauge-fixed over p, and 0 to 0
(chosen additive when h is additive). Analysis is A, postcomposition with the shape unit.

## Lean statements

```lean
structure Hexagon (Be Bc F P L D) where
  θ : Be →+ F;  A : Be →+ Bc;  q : F →+ P;  ch : Bc →+ P;  j : L →+ Be;  d : D →+ F
  exact_left : ∀ O, (θ O = 0 ∧ A O = 0) ↔ O ∈ j.range
  square : ∀ O, q (θ O) = ch (A O)
  exact_right : ∀ f b, q f = ch b → ∃ O, θ O = f ∧ A O = b
  ker_q : ∀ f, q f = 0 ↔ f ∈ d.range
structure Section where  h : P → F;  qh : ∀ x, q (h x) = x;  h0 : h 0 = 0

def J : AddSubgroup Be := H.j.range                                   -- the flat holonomy
def GaugeFixedOver (σ) (p : Bc) (O : Be) : Prop := A O = p ∧ θ O = σ.h (ch p)
structure SynthesisMap (σ) where  S : Bc → Be;  gf : ∀ p, GaugeFixedOver σ p (S p);  S0 : S 0 = 0
def Analysis : Be →+ Bc := H.A
```

## Differences from the paper

1. **Abstract groups.** The groups are abstract abelian groups, and the maps abstract
   homomorphisms. Their identification with π₀ of the mapping spaces 𝓔_ω(X, −) into the corners
   of the hexagon is not formalized. Exactness is a hypothesis; in the paper it comes from the
   fracture squares.
2. **"Chosen additive when h is additive"** is not part of the definition. A Synthesis map is any
   function with the two properties. Additive Synthesis maps are treated in card 55, and they need a
   further hypothesis.
3. **Only the X-local data.** The non-naturality of Synthesis in X, and the non-existence of a
   section h as a morphism (the Disc ⊣ Γ argument of §3.3.2), are not formalized.

**Sign-off:** ☐ approved ☐ changes requested
