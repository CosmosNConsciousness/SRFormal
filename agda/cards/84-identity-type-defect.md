# Card 84 — The pre-spectral identity type defect: its type-theoretic content

**Status:** proved. Checked with `--cubical --safe --guardedness` (Agda 2.8.0, agda/cubical
v0.9): no postulates, no unsafe pragmas, no holes.

**Paper reference:** P3 Prop "Pre-Spectral Identity Type Defect" (prop:defect), with P3 Rem "The
obstruction class" (rem:inhabited-vs-null). Stage 8 brief, item 5.

**Agda files:** `agda/SRFormal/Defect.agda`; generic lemmas in `agda/SRFormal/Witness.agda`

Models used throughout cards 80–87:
- U(1) is replaced by its homotopy type S¹, which is K(ℤ,1) (`coHomK 1 = ∥S¹∥₃ ≃ S¹`).
- The shape corner Π Ê_ω is K(ℤ,2) (`coHomK 2`), or K(E, k+1) (`EM E (k+1)`) in general.
- The second-order identity type Id_{Id_Y(A,A)}(refl, refl) is the type `refl ≡ refl` of 2-loops,
  that is Ω²(Y, A).
- Cohomology is the library's ℤ-cohomology, Hⁿ(X) = ∥X → Kₙ∥₂.

## Paper statement (plain language)

In the second-order identity type Id_{Id_{Π Ê_ω}(A,A)}(refl, refl), a group isomorphic to ℤ at the
U(1) level:
- the class of a state of charge n traversing the forward arrow is [η]_O = n;
- the canonical term refl_refl has class 0;
- the class that cancels [η]_O is −n;
- for n ≠ 0 the tower data alone supply no term of that class.

## Agda statements

```agda
K₂ : Pointed₀                                       -- coHomK-ptd 2, the shape corner at U(1)
Id² : Type                                          -- Path (Path (typ K₂) (pt K₂) (pt K₂)) refl refl
Id²-is-Ω² : Id² ≡ typ ((Ω^ 2) K₂)
Id²≃ℤ : Id² ≃ ℤ
isSetId² : isSet Id²
-- re-exported from SRFormal.Witness with Φ = πK 1 : ℤ ≅ π₂(K(ℤ,2)):
class : GroupIso (πGr 1 K₂) ℤGroup                  -- "the class of", a group isomorphism
class-of : π 2 K₂ → ℤ
refl-has-class-0 : class-of ∣ refl ∣₂ ≡ 0
cancelling-class : (n : ℤ) (x : π 2 K₂)
  → ((ofClass n · x ≡ 1) → class-of x ≡ − n) × ((class-of x ≡ − n) → ofClass n · x ≡ 1)
twoPath : ℤ → Id²                                    -- the 2-path of class n
twoPath-class : (n : ℤ) → class-of ∣ twoPath n ∣₂ ≡ n
twoPath-inv : (n : ℤ) → twoPath (− n) ≡ sym (twoPath n)
```

## Library results used

Card 83 (`πK`, `ΩK`). The group-theory lemmas of `Cubical.Algebra.Group.Properties` (`invUniqueR`)
and the group structure of `πGr` (`Cubical.Homotopy.Group.Base`).

## Differences from the paper

1. **The type-theoretic content only.** The proposition's mathematical part is proved: the group,
   refl ↦ 0, and the cancelling class −n. Every class n is also exhibited as an actual 2-path, with
   the 2-path of −n its inverse.
2. **[η]_O = n is not derived from the tower.** That the causal transition produces the class n is
   a statement about the Beck–Chevalley 2-cell of the tower, out of reach (`docs/Roadmap.md`). In
   card 85 [η]_O is defined as (ε ∘ Σg)*ι and shown to be the charge.
3. **"The tower data alone supply no term of that class" is not stated in Agda.** As P3 Rem "The
   obstruction class" says, the sentence is about construction, not inhabitation: every class −n is
   inhabited in Ω²K(ℤ,2) (`twoPath`). Its formal content is the Lean result that
   End_{Bord^dir_1}(x) ≅ (ℕ, +, 0) has no inverse (Lean card 1, P3 Prop 5.3; the non-invertibility
   of f is Lean card 2).
4. **The shape corner is K(ℤ,2),** and the basepoint A is the basepoint of K(ℤ,2). The paper notes
   that the choice is immaterial because the corner is a simple space.

**Sign-off:** ☐ approved ☐ changes requested
