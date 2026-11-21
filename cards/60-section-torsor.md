# Card 60 — The sections of q form a torsor

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 Rem "The choice of section, and the flat holonomy" (rem:contractible-scope),
first paragraph. Stage 6 brief, item g.

**Lean file:** `SRFormal/Classes/Basic.lean`

## Paper statement (plain language)

The sections of q at X form a torsor over the maps P → ker q vanishing at 0, and the additive ones
over Hom(P, ker q).

## Lean statements

```lean
def Section.add (σ) (g : P → q.ker) (hg : g 0 = 0) : H.Section          -- h + g
theorem section_torsor (σ σ') : ∃ g : P → q.ker, g 0 = 0 ∧ ∀ x, σ'.h x = σ.h x + g x
theorem section_torsor_free (σ) (g g') (h : ∀ x, σ.h x + g x = σ.h x + g' x) : g = g'
theorem additive_section_torsor (h h' : P →+ F) (hq hq') : ∃ g : P →+ q.ker, ∀ x, h' x = h x + g x
```

## Differences from the paper

1. **The torsor structure is given by its three properties.** Adding a map into ker q vanishing at
   0 gives a section; any two sections differ by such a map; and the map is unique. No `AddTorsor`
   instance is built.
2. **"The metric selects the harmonic projection"** is not formalized at this level (the harmonic
   projection is Stage 3, card 18).

**Sign-off:** ☐ approved ☐ changes requested
