# Card 87 — Charge-as-Witness, general stage: the Eilenberg–MacLane part

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Thm "Charge-as-Witness, single-stage general case"
(thm:charge-witness-general), eq. (Phi-general). Stage 8 brief, item 8.

**Agda files:** `agda/SRFormal/ChargeWitnessGeneral.agda`; uses cards 83 and 86's generic lemmas

Models used throughout cards 80–88:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

Let G be a connected Lie group, (k−1)-connected with π_k(G) ≅ E abelian. Suppose Π X ≃ S^k and P is
trivial, so the charge is [X, G] ≅ π_k(G). Then there is an explicit
Φ : π_k(G) ≅ E → π_{k+1}(K(E, k+1)) ≅ E. It is a group isomorphism, Φ(e) is a (k+1)-fold based
loop in Ω^{k+1}K(E,k+1) ≃ E, and the bidirectionality composite is trivial for every e.

## Agda statements

```agda
-- for any abelian group E and k : ℕ, with K = EM∙ E (suc k):
ΩK≃E : typ ((Ω^ (suc k)) K) ≃ fst E                        -- Ω^{k+1} K(E,k+1) ≃ E
isSetΩK : isSet (typ ((Ω^ (suc k)) K))
Φ : GroupIso (AbGroup→Group E) (πGr k K)                  -- E ≅ π_{k+1}(K(E,k+1))
-- re-exported from SRFormal.Witness with Φ = πEM E k:
Φf : fst E → π (suc k) K
Φ-loop : fst E → typ ((Ω^ (suc k)) K)                      -- a (k+1)-loop of class Φ(e)
Φ-loop-class : (e : fst E) → ∣ Φ-loop e ∣₂ ≡ Φf e
Φ-neg : (e : fst E) → Φf (− e) ≡ −π k (Φf e)
Φ-cancel : (e : fst E) → Φf e · Φf (− e) ≡ 1π (suc k)       -- the bidirectionality composite
Φ-loop-neg : (e : fst E) → Φ-loop (− e) ≡ sym (Φ-loop e)
Φ-loop-composite : (e : fst E) → Φ-loop e ∙ Φ-loop (− e) ≡ refl
cancelling-class : (e : fst E) (x : π (suc k) K) → … (Φf e · x ≡ 1 ↔ class-of x ≡ − e)
```

## Library results used

Card 83 (`πEM`, `ΩEM`), on `Cubical.Homotopy.EilenbergMacLane`.

## Differences from the paper

1. **The Eilenberg–MacLane part only,** as the brief specifies. For every abelian E and every
   k, Φ : E ≅ π_{k+1}(K(E,k+1)) is a group isomorphism, Ω^{k+1}K(E,k+1) ≃ E, each Φ(e) is a
   (k+1)-loop, and the composite of the loop of e with the loop of −e is refl.
2. **Out of reach, skipped as the brief says:**
   - G as a connected Lie group, (k−1)-connected with π_k(G) ≅ E;
   - the charge [X, G] ≅ π_k(G) for Π X ≃ S^k, with free and based homotopy agreeing for the
     H-space G;
   - the Postnikov-stage map G → K(E, k);
   - the triviality of P;
   - the open (k+1)-region D_{k+1} compactifying to S^{k+1}.

   The H-space version of G (the charge [S^k, G] ≅ π_k(G) for a connected H-space G) is card 88.
3. **P3 Cor "Structural Verification of the Tower" (Cor 4.8) is out of reach.** It quantifies over
   every level of the tower and uses the halting condition. Its per-level content is this card
   (`docs/Roadmap.md`).

**Sign-off:** ☒ approved — 2026-11-22
