# Card 142 — P3 Rem 6.3: the causal syntax is complete (1-categorical form)

**Status:** proved. Checked with `--cubical --safe --guardedness`. No postulates. Class (a) content.

**Paper reference:** P3 Rem 6.3 (`rem:relative-rezk-nerve`), "Completeness of the causal syntax":
"The Segal space presented by the endomorphism monoid $\mathrm{End}_{\mathrm{Bord}^{\mathrm{dir}}_1}(x)\cong(\mathbb{N},+,0)$,
as a category with one object, is already complete in the sense of \cite{Rezk2001}: its only
invertible morphism is the identity, so its space of equivalences is its space of objects.
Directedness and completeness therefore coexist at the level of $1$-morphisms, and what Spectral
Realization adds lives one level up, as the computed inverse $2$-cells of
Corollary~\ref{thm:caps-as-types}." Stage 22 survey, §3; Stage 22 review, decision 2.

**Agda file:** `agda/SRFormal/CausalCompleteness.agda` (no `--cohesion`)

## Agda statements

```agda
B : MonoidData ℓ → Category ℓ-zero ℓ                 -- the one-object category of a monoid
OnlyUnit Mo = ∀ f g → g ∙ f ≡ 1 → f ∙ g ≡ 1 → f ≡ 1   -- the unit is the only invertible element
univalent-of-onlyUnit : OnlyUnit Mo → isUnivalent (B Mo)
onlyUnit-of-univalent : isUnivalent (B Mo) → OnlyUnit Mo
univalent≃onlyUnit    : isUnivalent (B Mo) ≃ OnlyUnit Mo
ℕ-only-unit           : OnlyUnit ℕMon                -- (ℕ,+,0); Lean card 2, `isUnit_end_x_iff`
Bℕ-univalent          : isUnivalent (B ℕMon)        -- **Rem 6.3**
Bℤ2-not-univalent     : ¬ isUnivalent (B ℤ2Mon)     -- (Bool, ⊕, false)
```

`isUnivalent` is Cubical.Categories' (`pathToIso` an equivalence for all objects): the HoTT Book's
univalent (Rezk-complete) category. Univalent categories correspond to complete Segal spaces
(Ahrens–Kapulkin–Shulman 2015, cited, not formalized). For a one-object category this is P3's
"its space of equivalences is its space of objects".

## Non-vacuity

- **Completeness is not automatic.** `Bℤ2-not-univalent`: the one-object category of ℤ/2 has the
  isomorphism `true` besides the identity. `pathToIso` from the contractible `tt ≡ tt` cannot hit
  both, so B(ℤ/2) is not univalent.
- **It is equivalent to P3's reason.** `univalent≃onlyUnit` shows B(M) is univalent exactly when the
  unit is the only invertible element. So Rem 6.3 holds because of directedness: in (ℕ,+,0) only
  0 is invertible (`ℕ-only-unit`, from `m+n≡0→m≡0×n≡0`).
- **Link to Lean card 2.** `ℕ-only-unit` is the Agda form of Lean's `isUnit_end_x_iff` (End(x) has
  only the identity as a unit), and Lean card 1 gives End(x) ≅ (ℕ,+,0). This is a cross-system
  correspondence, not a formal discharge.

## Differences from the paper

1. **1-categorical form.** P3 speaks of the Segal space presented by the monoid. The card proves
   univalence of its one-object category. The passage to complete Segal spaces (AKS 2015; Rezk 2001
   for discrete nerves: complete ⇔ the only isomorphisms are identities) is cited.
2. **The monoid (ℕ,+,0) is taken directly.** Its identification with End_{Bord^dir_1}(x) is Lean
   card 1.

**Sign-off:** ☒ approved — 2026-11-26
