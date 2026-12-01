# Card 163 — P1 eq. (u1-shape): ΠÊ_ω ≃ Σ²Hℤ, as spectra

**Status:** proved from the stated axioms and the cited form classifiers (card 109). Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. Class (a). Step 3 of the build order
(L-S). This replaces the unstable form ʃBU(1)_conn ≃∙ K(ℤ,2) (cards 106, 108, 111) as the row's
statement.

**Paper reference:** P1 eq. (u1-shape): "$\Pi\widehat{\mathbb{E}}_\omega\;\simeq\;\Sigma^2H\mathbb{Z}$"
for the U(1) level, with $\Omega^\infty\widehat{\mathbb{E}}_\omega\simeq\mathbf{B}U(1)_{\mathrm{conn}}$.
P1 §2.3: "the differential cohomology hexagon … applied to the spectrum object Ê_ω".

**Agda file:** `agda/SRFormal/Cohesion/EhatU1.agda`

## Agda statements

```agda
Ê : ΩSpectrum                    -- levels Y(n+1) (card 116), σ = ΩY re-based to be pointed
Ê-Ω∞ : typ (space Ê 0) ≃ BU1conn
ΠÊ = ʃSp Ê Ê-conn                -- card 161
ΠÊ-conn : (n : ℕ) → Conn (typ (space ΠÊ (suc n)))
ΠÊ≃Σ²Hℤ : SpEquiv Σ²Hℤ ΠÊ         -- K(ℤ, n+2) ≃∙ ʃY(n+1), squares commuting
module LevelHexagon (@♭ n : ℕ) = Hexagon … (Y (n+2)) (y₀ _) (Y-conn n)    -- card 110 at each level
level-G : LevelHexagon.G n ≃ typ (space Ê n)
```

## Proof

- **Level 0** is card 108: K(ℤ,2) ≃∙ ʃBU(1)_conn, carried along Y 1 ≃ BU(1)_conn.
- **Level n+1** is the delooping of level n. Card 96's construction F turns the composite
  K(ℤ, n+2) ≃∙ ʃY(n+1) ≃∙ ΩʃY(n+2) into a map K(ℤ, n+3) → ʃY(n+2). That map is an equivalence
  because ʃY(n+2) is connected (ʃ preserves connectedness) and its loop map is the given
  equivalence (`F-Ω`, `connected-ΩEquiv→Equiv`).
- **The squares** are `cong-F`: Ω of the new level is the old level followed by the structure map.
- **The truncation** of ʃY(n+2), needed by F, follows from its connectedness and its loop space
  ≃ K(ℤ, n+2).

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `Ê`, `Ê-Ω∞` | (b) | "Ω^∞Ê_ω ≃ BU(1)_conn" (the spectrum of deloopings of BU(1)_conn as a sheaf of abelian groups, card 116) |
| `ΠÊ` | (b) | "ΠÊ_ω" |
| `ΠÊ≃Σ²Hℤ` | (a) | "ΠÊ_ω ≃ Σ²Hℤ" |
| `LevelHexagon`, `level-G` | (c): card 110 instantiated at each level | §2.3: the hexagon "applied to the spectrum object Ê_ω" |

## Non-vacuity

Σ²Hℤ is not the zero spectrum: its level 0 is K(ℤ,2), whose π₂ is ℤ (card 124: `K-not-contr`).

## Differences from the paper

1. **Ê_U(1)** is the spectrum of deloopings Y_k = fib(K(U(1),k) → K(Λ¹,k)) of BU(1)_conn := fib(Bd)
   (cards 111, 116), built from the cited form classifiers (card 109). The comparison of
   BU(1)_conn with [My] Def 3.2.1 is not formalized (as before).
2. **The stable hexagon** is levelwise (`LevelHexagon` at crisp levels; card 115 relates
   consecutive levels). "Fiber and cofiber sequences coincide" is not proved (card 160).

**Sign-off:** ☒ approved — 2026-12-01
