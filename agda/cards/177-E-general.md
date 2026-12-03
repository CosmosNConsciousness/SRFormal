# Card 177 — E ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G) beyond U(1): the second isomorphism

**Status:** proved, no cited hypothesis. Step 10a (a). `EMMapsGeneral.agda` is plain
`--cubical --safe --guardedness`; `EGeneral.agda` adds `--cohesion`. No postulates. It extends the
counted row P1 §2.3.1 / §2.4.4 (cards 124, 166); the row stays restricted (see Differences).

**Paper reference:** P1 §2.4.4: "E = π₀ hofib(Γη_{X_G}) ≅ H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose
element id_{π₁G} is the universal obstruction to lifting a G-bundle along ρ; for cyclic π₁(G) this
group is π₁(G)".

**Agda files:** `agda/SRFormal/EMMapsGeneral.agda`, `agda/SRFormal/Cohesion/EGeneral.agda`

## Agda statements

```agda
-- EMMapsGeneral.agda: for all abelian groups A, B
K₂→∙K₂≅Hom : Iso (EM∙ A 2 →∙ EM∙ B 2) (AbGroupHom A B)
id↦id : Iso.fun (K₂→∙K₂≅Hom A A) (idfun∙ (EM∙ A 2)) ≡ idGroupHom
-- for every pointed X with isConnected 3 (typ X), and every abelian A
pointed≅ A : Iso (X →∙ EM∙ A 2) (AbGroupHom (πAb X 0) A)
H²≅Hom A : Iso (coHom 2 A (typ X)) (AbGroupHom (πAb X 0) A)        -- H²(X; A) ≅ Hom(π₂X, A)
fundamental : X →∙ EM∙ (πAb X 0) 2                                -- X → τ_{≤2}X ≃ K(π₂X, 2)
fundamental-class↦id : Iso.fun (H²≅Hom (πAb X 0)) fundamental-class ≡ idGroupHom

-- EGeneral.agda: for crisp pointed connected BG (G = ΩBG)
π₂≅π₁ : GroupIso (πGr 1 ʃBG∙) (πGr 0 ʃG∙)                        -- π₂ΠBG ≅ π₁ΠG
-- if moreover ʃG is connected:
ʃBG-1conn : isConnected 3 (ʃ BG)
E-H²≅Hom : Iso (coHom 2 (πAb ʃBG∙ 0) (ʃ BG)) (AbGroupHom (πAb ʃBG∙ 0) (πAb ʃBG∙ 0))
E-obstruction↦id : Iso.fun E-H²≅Hom (fundamental-class ʃBG∙ ʃBG-1conn) ≡ idGroupHom
```

## Proof

1. Card 124's chain for ℤ, generalized: (K(A,2) →∙ K(B,2)) ≅ (ΣK(A,1) →∙ K(B,2)) ≅
   (K(A,1) →∙ ΩK(B,2)) ≅ (K(A,1) →∙ K(B,1)) ≅ Hom(A, ΩK(B,1)) ≅ Hom(A, B). The identity goes to
   the identity.
2. For 1-connected X, unreduced H² is reduced H² (agda/cubical, `coHom≅coHomRed`). Pointed maps
   into the 2-type K(A,2) factor through τ_{≤2}X, which is K(π₂X, 2) by the halting form
   (card 97). Then step 1.
3. The fundamental map X → τ_{≤2}X ≃ K(π₂X,2) goes, under step 2, to the identity map of K(π₂X,2),
   hence to id.
4. For ΠBG: ʃBG is connected, and ΩʃBG ≃ ʃG ([My] Lemma 2.4.1) is connected, so ʃBG is
   1-connected; the same equivalence gives π₂ΠBG ≅ π₁ΠG.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `K₂→∙K₂≅Hom`, `id↦id` | (a) | the classification behind "≅ Hom(π₁G, π₁G)" (generic) |
| `H²≅Hom`, `fundamental-class↦id` | (a) | "H²(ΠBG; π₁G) ≅ Hom(π₁G, π₁G), whose element id_{π₁G} is the universal obstruction" (generic X) |
| `π₂≅π₁`, `ʃBG-1conn`, `E-H²≅Hom`, `E-obstruction↦id` | (a) | the same at X = ΠBG, every crisp G with connected shape |

**Non-vacuity.** At U(1), π₂ΠBU(1) ≅ ℤ (card 108), so the group is Hom(ℤ, ℤ) ≅ ℤ (card 124). At
SO(3) (card 176) π₂ΠBSO(3) ≅ π₁ℝP³ is not trivial, so the identity is not the zero homomorphism
there (the last step is not formalized).

## Differences from the paper

1. **Only the second isomorphism beyond U(1).** The first, E = π₀ hofib(Γη) ≅ H²(ΠBG; π₁G), is
   proved at U(1) only (card 124). For general G it needs the fibre of Γη identified with the
   mapping space into K(π₁G, 2): pullback-stability of ʃ-connected maps (RSS Thm 1.32), or the
   contractibility of ʃBG̃. Step 2 of 3 December (card 188) proves it for ʃBG̃ 2-connected and a
   discrete test object K(A,2), without either route: maps from ʃBG̃ into the 2-type K(A,2) are
   constant.
2. **Coefficients written as π₂ΠBG.** The coefficient group is π₂ΠBG, identified with π₁ΠG as
   groups by `π₂≅π₁`; the coefficients are not transported along that isomorphism.
3. **"For cyclic π₁(G) this group is π₁(G)"** is not formalized beyond U(1) (card 124, ℤ), except that E ≅ ℤ/2 at SO(3) (card 189).
4. G is a crisp ∞-group given by BG; π₁G is read as π₁(ʃG) (card 166).

**Sign-off:** ☒ approved — 2026-12-02
