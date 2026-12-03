# Card 127 — P3 Cor "The computed return path" at U(1)

**Status:** proved, at U(1), with the shape corner K(ℤ,2). Checked with `--cubical --safe
--guardedness`. No postulates. Class (a) content.

**Paper reference:** P3 Cor "The computed return path" (thm:caps-as-types): "Let n ∈ Spec(Ê_ω) be
the charge extracted at a pass and Φ the semantic function (eq. Phi-explicit). Then the class
Φ(−n) = −Φ(n) ∈ π₂(ΠÊ_ω) is the return 2-cell of Theorem [Bidirectional Stability], computed
rather than posited, and it satisfies Φ(n)+Φ(−n)=0 in π₂." Stage 17, item (a).

**Agda file:** `agda/SRFormal/ReturnPath.agda`; uses cards 85 (`Bidirectional.agda`) and 86
(`ChargeWitness.agda`)

## Agda statements

```agda
-- for a based gauge transformation g : S₊∙ 1 →∙ K(ℤ,1)
charge : ℤ                                          -- the class of [σ] = [η]_O in H²(S²) ≅ ℤ
return-path    : ∣ sym (σ g) ∣₂ ≡ Φf (- charge)       -- the return 2-cell σ⁻¹ has class Φ(−n)
extracted-path : ∣ σ g ∣₂ ≡ Φf charge                 -- σ has class Φ(n)
return-cancels : ·π 1 ∣ η̄ g ∣₂ ∣ sym (σ g) ∣₂ ≡ 1π 2  -- Φ(n) · Φ(−n) = 1, by η̄ · σ⁻¹ = refl
```

Already on card 86: `Φ-neg : Φf (− n) ≡ −Φf n` and `Φ-cancel : Φf n · Φf (− n) ≡ 1`.

## Non-vacuity

- **Two classes meet.** Φ is card 86's πK 1. σ is card 85's extracted 2-loop: the loop of the
  class [σ] = Σ(g*u), computed in H²(S²) from the gauge transformation g. `return-path` says the
  inverse of that computed 2-cell is Φ applied to −n.
- **It uses card 85's Step 2′.** σ⁻¹ has class −n there, and the two isomorphisms are inverse to
  each other.
- **What fails without card 85.** `return-cancels` is the class of card 85's Step 3,
  η̄ · σ⁻¹ = refl. That step uses the class equation [σ] = [η]_O (Step 2), a computation through
  the suspension isomorphism. Without it, Φ(n) is the class of the extracted cell σ, but not of
  the obstruction η̄, and the cancellation of the *obstruction* fails.
- **What is not content.** "Φ(−n) = −Φ(n)" alone is the homomorphism property of a group
  isomorphism (card 86's `Φ-neg`). It is not counted on its own.

## Differences from the paper

1. **At U(1) only**, with the corner K(ℤ,2). Card 85 re-bases the same steps on ʃBU(1) (Stage 13).
2. **n is the charge of a gauge transformation g** on the circle, the U(1) pass of card 85. Spec(Ê_ω) is not
   formalized beyond this.
3. **Axioms used:** none (plain HoTT, agda/cubical).

## Paper finding (Stage 23; resolved in the text of 2 December)

**P3 Rem 6.1 (`prop:distinction`):** "The inverse $2$-cell is not \emph{given for free}, which would
require dHoTT or a change of axioms."

In standard HoTT (and DCCT), path induction gives every identification an inverse, 2-cells included
(HoTT Book Lem 2.1.1). P3's own Rem 6.4 says so: "The inverse of a given path is constructed by path
induction". dHoTT does not supply inverses either; its new feature is the non-invertible hom
types. What this card computes is the inverse's *class*, Φ(−n) = −Φ(n), from the extracted charge.

Candidate rewording, from the Stage 22 review: "Path induction gives every 2-cell an inverse; its
class, the specific term Φ(−n) that cancels the obstruction, is produced by physical computation,
which uses only standard DCCT and the cohesive modalities."

This changes no class: the card's content is the computed class, which the finding does not touch.

**Resolved.** The text of 2 December adopts the rewording: "Path induction gives every $2$-cell an
inverse; the specific term $\Phi(-n)$ that cancels the obstruction is \emph{produced by physical
computation}, which uses only standard DCCT and the cohesive modalities." (P3 Rem 6.1.) Step 1 of
3 December.

**Sign-off:** ☒ approved — 2026-11-26
