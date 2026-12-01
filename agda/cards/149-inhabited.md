# Card 149 — P3 Def "Inhabited Identity Type"

**Status:** stated (definition), with two small facts proved. Checked with `--cubical --safe
--guardedness`. No postulates. Class (b) specification: a faithful definition is recorded as
specified (Stage 26 review, decision 1).

**Paper reference:** P3 Def def:inhabited: "An identity type $\mathrm{Id}_A(a,b)$ is \emph{inhabited}
if there exists a proof term $p : \mathrm{Id}_A(a,b)$, equivalently if the path space from $a$ to $b$
in $A$ is non-empty. Every type of the cohesive $\infty$-topos is an $\infty$-groupoid, so
inhabitation is never at issue for a loop type; what is at issue below is which class of an
inhabited type a canonically constructed term carries." Step 1 of the build order.

**Agda file:** `agda/SRFormal/Inhabited.agda`

## Agda statements

```agda
Inhabited : (a b : A) → Type          -- ∥ a ≡ b ∥₁
isPropInhabited : isProp (Inhabited a b)
loop-inhabited  : Inhabited a a                       -- "never at issue for a loop type"
loop²-inhabited : Inhabited {A = a ≡ a} refl refl
class-not-inhabitation : ¬ (loop ≡ refl {x = base})   -- inhabited, but the classes differ
```

## Non-vacuity

`class-not-inhabitation`: two inhabitants of ΩS¹ have different classes. That is the point of the
definition's last sentence; card 84 computes the classes in Ω²K(ℤ,2).

## Differences from the paper

1. "There exists" is the propositional truncation (mere existence), the HoTT reading of P3's
   "inhabited".

**Sign-off:** ☒ approved — 2026-12-01
