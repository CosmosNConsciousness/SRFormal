# Card 86 — Charge-as-Witness at U(1)

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm "Charge-as-Witness" (thm:charge-witness), eqs. (Phi), (Phi-explicit),
(Phi-inhabits), and its proof. Stage 8 brief, item 7.

**Agda files:** `agda/SRFormal/ChargeWitness.agda`; generic lemmas in `agda/SRFormal/Witness.agda`

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

There is an explicit semantic function Φ : ℤ → π₂(K(ℤ,2)), with Φ(n) the class of the degree-n
pointed map S² → K(ℤ,2). Because S² = ΣS¹, each Φ(n) is a proof term of
Id_{Id_{K(ℤ,2)}(*,*)}(refl, refl). Φ is a group isomorphism, so Φ(−n) = −Φ(n) and
Φ(n) + Φ(−n) = 0. The proof starts from Map_c(D, K(ℤ,2)) ≃ Map_*(D^cpt, K(ℤ,2)) and D^cpt ≅ S² for
the open causal diamond D ≅ ℝ².

## Agda statements

```agda
Φ : GroupIso ℤGroup (πGr 1 K₂)                         -- πK 1
Φ-maps : GroupIso ℤGroup (π'Gr 1 K₂)                   -- the same, as classes of pointed maps
Φ-maps-type : π' 2 K₂ ≡ ∥ (S₊∙ 2 →∙ K₂) ∥₂
Φ-hom : (n m : ℤ) → Iso.fun (fst (πK 1)) (n + m)
                   ≡ ·π 1 (Iso.fun (fst (πK 1)) n) (Iso.fun (fst (πK 1)) m)   -- group homomorphism
-- re-exported from SRFormal.Witness with Φ = πK 1:
Φf : ℤ → π 2 K₂
Φ-loop : ℤ → Id²                                       -- a 2-loop, a term of refl ≡ refl
Φ-loop-class : (n : ℤ) → ∣ Φ-loop n ∣₂ ≡ Φf n
Φ-neg : (n : ℤ) → Φf (− n) ≡ −π 1 (Φf n)               -- Φ(−n) = −Φ(n)
Φ-cancel : (n : ℤ) → Φf n · Φf (− n) ≡ 1π 2            -- Φ(n) + Φ(−n) = 0
Φ-loop-neg : (n : ℤ) → Φ-loop (− n) ≡ sym (Φ-loop n)
Φ-loop-composite : (n : ℤ) → Φ-loop n ∙ Φ-loop (− n) ≡ refl
```

## Library results used

Card 83 (`πK`). `Cubical.Homotopy.Group.Base`: `π'Gr≅πGr`, the group isomorphism between
classes of pointed maps from spheres and classes of iterated loops.

## Differences from the paper

1. **Φ is the canonical iso ℤ ≅ π₂(K(ℤ,2)) of card 83.** Φ(n) is identified with a class of
   pointed maps S² → K(ℤ,2) through the library's `π'Gr≅πGr`, and "degree n" means the class
   corresponding to n.
2. **Each Φ(n) is a 2-loop.** A representative is chosen (Ω²K(ℤ,2) is a set), giving a term of
   refl ≡ refl, the second-order identity type.
3. **Out of reach:** Map_c(D, K(ℤ,2)) ≃ Map_*(D^cpt, K(ℤ,2)) and D^cpt ≅ S², for the open causal
   diamond D ≅ ℝ² and compactly supported maps (`docs/Roadmap.md`). These are point-set statements
   about ℝ², which Cubical Agda does not have. The theorem here starts from pointed maps S² → K(ℤ,2).
4. **Not formalized:** the remarks on MU(1) and moduli of submanifolds (Rem "A moduli-of-submanifolds
   reading") and on compactness as searchability.

**Sign-off:** ☒ approved — 2026-11-22

## Re-based on ʃU(1) (Stage 13)

**Agda file:** `agda/SRFormal/Cohesion/Rebase.agda` (with `--cohesion`)

```agda
Φʃ : GroupIso ℤGroup (πGr 1 ʃBU1∙)                   -- ℤ ≅ π₂(ʃBU(1)) (opaque)
isSetΩ²ʃBU1 : isSet (typ ((Ω^ 2) ʃBU1∙))
module ChargeWitnessʃ = Witness ℤGroup ʃBU1∙ 1 Φʃ isSetΩ²ʃBU1
-- loopOf (2-loop representatives), loopOf-class, Φ-inv, Φ-cancel, loopOf-inv, loopOf-cancel
```

- The shape corner is ʃBU(1), proved to be K(ℤ,2) from the axioms (card 108).
- **Still restricted:** D^cpt ≅ S² is out of reach, and ʃBU(1) is BU(1), not Π Ê_ω.
- **Axioms used:** crisp Id-, truncation- and S¹-induction; the line R with characteristic 0; real cohesion in both directions (card 104). Kock–Lawvere is not used.

**Sign-off (re-base):** ☐ approved ☐ changes requested
