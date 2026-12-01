# Card 161 — ♭ and ʃ on spectra, levelwise

**Status:** constructions (each a theorem that the levelwise image is again an Ω-spectrum).
Checked with `--cubical --safe --guardedness --cohesion`, with the layer's axioms as crisp module
parameters. No postulates. Class (b) with (a) lemmas. Step 3 of the build order (L-S).

**Paper reference:** P1 §2.2, Convention: "The modalities $\Pi\dashv\mathrm{Disc}\dashv\Gamma\dashv
\mathrm{coDisc}$, the stable enhancement and the differential cohomology hexagon are those of the
differentially cohesive base $\mathcal{E}_{dSt}$, applied to the spectrum object
$\widehat{\mathbb{E}}_\omega$ that the level $\omega$ carries." Def being-becoming: "the counit
$\flat A\to A$".

**Agda file:** `agda/SRFormal/Cohesion/StableLayer.agda`

## Agda statements

```agda
♭ℕ : ℕ → ♭ ℕ                                   -- ℕ is crisply discrete
♭Sp : (@♭ E : ΩSpectrum) → ΩSpectrum             -- levels ♭Eₙ, by [Sh] Thm 6.1 (con u ≡ con v ≃ ♭(u ≡ v))
εSp : (n : ℕ) → typ (space (♭Sp E) n) → typ (space E n)     -- the counit, levelwise
ʃSp : (@♭ E : ΩSpectrum) (@♭ conn : (@♭ m : ℕ) → Conn (typ (space E (suc m)))) → ΩSpectrum
                                                 -- levels ʃEₙ, by [My] Lemma 2.4.1 (Deloop.Ωʃ)
0Sp : ΩSpectrum ;  0Sp-becoming : isBecoming 0Sp
```

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `♭Sp`, `εSp` | (b); the structure maps are (a): ♭ commutes with Ω on crisp points, with the base point carried | "the modalities … applied to the spectrum object" (♭ = Disc ∘ Γ) |
| `ʃSp` | (b); the structure maps are (a): ʃ commutes with Ω on crisp connected types | the same, for Π = ʃ |
| `0Sp`, `0Sp-becoming` | (a): non-vacuity | — |

## Differences from the paper

1. **ʃ on spectra needs connected levels Eₙ₊₁.** For a general spectrum, ʃ of a level is not a
   loop space of ʃ of the next level unless that level is connected. All of P1's Ê are of this
   kind: Ê_U(1)'s levels Y(n+2) are connected (card 116). P1 does not consider ʃ on spectra without
   it.
2. **Levels are made crisp** through ♭ℕ, since ♭ and ʃ apply to crisp types only. At numerals this
   is definitional.

**Sign-off:** ☒ approved — 2026-12-01
