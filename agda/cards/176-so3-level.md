# Card 176 — The SO(3) level: SU(2)/±1, ℝP³, and a classifier that is not silent (cited-dependent)

**Status:** proved; `SO3-not-silent` and `SO3-E` from the cited shape hypothesis, extended with the
instance SO(3) ≅ ℝP³. Step 10a (a). Checked with `--cubical --safe --guardedness` (RP3) and
`--cohesion` (SO3, SO3Level). No postulates. Cited-dependent: not counted.

**Paper reference:**
- P1 §2.3.1: "It is an equivalence precisely when $c_\omega$ is, that is, precisely when $\pi_1(G)=0$."
- P1 Rem classifying-objects-status: "a classifier that is not simply connected cannot enter with
  its intrinsic cell silent."

**Cited instance (added to `ClosedManifoldShape`, Cited.agda):** `so3 : ClosedManifold RPSph3` and
`so3-type : homotopyType RPSph3 so3 ≡ RP 3`, with RPSph3 = Sph 3 / ±1. Sources: Bröcker–tom Dieck,
*Representations of Compact Lie Groups*, I (6.18) (SU(2)/±1 ≅ SO(3) ≅ ℝP³); Buchholtz–Rijke, "The real
projective spaces in homotopy type theory", LICS 2017 (the type `RP 3`). In the model, ʃ of the
manifold SO(3) is the homotopy type of ℝP³.

**Agda files:** `agda/SRFormal/SO3.agda`, `agda/SRFormal/RP3.agda` (no cited hypothesis),
`agda/SRFormal/Cohesion/SO3Level.agda`, the fields `so3`, `so3-type` in
`agda/SRFormal/Cohesion/Cited.agda`

## Agda statements

```agda
-- SO3.agda, for every commutative ring R
qmul-negl : qmul (−p) q ≡ −(qmul p q) ;  qmul-negr ;  qconj-neg
SO3 : Group ℓ-zero ;  SO3-carrier : fst SO3 ≡ RPSph3 R        -- SU(2)/{±1}
q-hom : [ p · q ] ≡ [ p ] · [ q ]                              -- the double cover is a homomorphism
-- RP3.agda (plain HoTT)
RP3-conn : Conn (RP 3)
RP3-π₁-nontrivial : (x : RP 3) → ¬ isContr ∥ x ≡ x ∥₂
-- SO3Level.agda
BSO3 = EM₁ (SO3 Rring) ;  ΩBSO3≃RP : (embase ≡ embase) ≃ RPSph3 Rring
ʃSO3-conn : ClosedManifoldShape … → Conn (ʃ (Path BSO3 embase embase))
SO3-not-silent : ¬ ((Y : Type) → ηInvertible (cω BSO3 …) (π* (cω BSO3 …) Y))
SO3-E : Iso (coHom 2 π₂ΠBSO3 (ʃ BSO3)) (AbGroupHom π₂ΠBSO3 π₂ΠBSO3)   -- card 177 at SO(3)
```

## Proof

1. The sign commutes with the Hamilton product and the conjugate (ring solver), so the group laws
   of SU(2) descend to the quotient by ±1.
2. `RP 3` has a double cover whose total space is S³ (`TotalCov≃Sn`). S³ is connected, so RP 3 is.
   The two points over x are joined in S³; the image of that path is a loop at x whose transport
   swaps them, so it is not merely refl: π₁ ≠ 0.
3. With the cited instance, ʃSO(3) ≃ RP 3 (card 166's `ʃG≃H`), so SO(3) has connected shape with
   π₁ ≠ 0, and card 166's `manifold-cell≃π₁` gives `SO3-not-silent`.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `SO3`, `q-hom` | (b) | SO(3) as a structure group; the double cover SU(2) → SO(3) |
| `RP3-conn`, `RP3-π₁-nontrivial` | (a) | ℝP³ is connected and not simply connected (input, plain HoTT) |
| `SO3-not-silent` | (a) | "a classifier that is not simply connected cannot enter with its intrinsic cell silent", at SO(3) |
| `SO3-E` | (a) | the second isomorphism of §2.4.4 at G = SO(3) |

**Non-vacuity.** SO3 is a group over every commutative ring; RP3's results are unconditional. With
card 175, the double cover SU(2) → SO(3) shows both directions of "precisely when π₁(G)=0" at
explicit groups: SU(2) silent, SO(3) not.

## Differences from the paper

1. **Cited-dependent.** `SO3-not-silent` and `SO3-E` use `ClosedManifoldShape` with the instance
   SO(3) ≅ ℝP³. Not counted.
2. **π₁(SO(3)) ≅ ℤ/2 is computed in card 189** (Step 2 of 3 December): `π₁ʃSO3≅ℤ/2` and
   `SO3-E≅ℤ/2`. This card's `SO3-E` is stated with π₂ΠBSO(3).
3. P1 names SO(1,3), not SO(3); SO(3) is used here as the compact real group with π₁ = ℤ/2.

**Sign-off:** ☒ approved — 2026-12-02
