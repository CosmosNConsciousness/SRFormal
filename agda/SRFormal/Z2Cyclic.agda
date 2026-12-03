{-# OPTIONS --cubical --safe --guardedness #-}
{-
  ℤ/2 is cyclic (generator 1, order 2), in the sense of card 172's `Cyclic` (card 197, used for
  the torsion non-vacuity example of the hexagon Synthesis port).

  The only non-trivial field is `rel`: c·1 = c'·1 in ℤ/2 implies c ≡ 2d + c' for some d. It
  follows from the division with remainder c = 2d + [c·1] (`decomp`), proved by induction on c.
-}
module SRFormal.Z2Cyclic where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Nat.Order using (isProp≤)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; sucℤ ; predℤ) renaming (_+_ to _+ℤ_ ; _·_ to _·ℤ_ ; -_ to -ℤ_)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Tactics.CommRingSolver

open import SRFormal.FGExtension using (_⋆⟨_⟩_ ; Cyclic)

Z2 : AbGroup ℓ-zero
Z2 = ℤAbGroup/ 2

private
  _⊕_ : fst Z2 → fst Z2 → fst Z2
  _⊕_ = AbGroupStr._+_ (snd Z2)

  ⊖_ : fst Z2 → fst Z2
  ⊖_ = AbGroupStr.-_ (snd Z2)

  -- equality in ℤ/2 is equality of the underlying numbers
  fin≡ : {x y : fst Z2} → fst x ≡ fst y → x ≡ y
  fin≡ = Σ≡Prop (λ _ → isProp≤)

  ι₂ : fst Z2 → ℤ
  ι₂ x = pos (fst x)

  g z0 : fst Z2
  g = 1 , 0 , refl
  z0 = 0 , 1 , refl

  -- one step up and one step down
  up : (c : ℤ) (x : fst Z2) (d : ℤ) → c ≡ d ·ℤ pos 2 +ℤ ι₂ x
    → Σ[ d' ∈ ℤ ] sucℤ c ≡ d' ·ℤ pos 2 +ℤ ι₂ (g ⊕ x)
  up c = ℤ/2-elim {A = λ x → (d : ℤ) → c ≡ d ·ℤ pos 2 +ℤ ι₂ x → Σ[ d' ∈ ℤ ] sucℤ c ≡ d' ·ℤ pos 2 +ℤ ι₂ (g ⊕ x)}
    (λ d r → d , cong sucℤ r)
    (λ d r → d +ℤ pos 1 , cong sucℤ r ∙ sym (ℤ.·DistL+ d (pos 1) (pos 2)))

  down : (c : ℤ) (x : fst Z2) (d : ℤ) → c ≡ d ·ℤ pos 2 +ℤ ι₂ x
    → Σ[ d' ∈ ℤ ] predℤ c ≡ d' ·ℤ pos 2 +ℤ ι₂ ((⊖ g) ⊕ x)
  down c = ℤ/2-elim {A = λ x → (d : ℤ) → c ≡ d ·ℤ pos 2 +ℤ ι₂ x → Σ[ d' ∈ ℤ ] predℤ c ≡ d' ·ℤ pos 2 +ℤ ι₂ ((⊖ g) ⊕ x)}
    (λ d r → d +ℤ negsuc 0 , cong predℤ r ∙ lem d)
    (λ d r → d , cong predℤ r ∙ ℤ.predSuc (d ·ℤ pos 2))
    where
    lem : (d : ℤ) → predℤ (d ·ℤ pos 2) ≡ (d +ℤ negsuc 0) ·ℤ pos 2 +ℤ pos 1
    lem d = sym (ℤ.sucPred (predℤ (d ·ℤ pos 2))) ∙ cong (_+ℤ pos 1) (sym (ℤ.·DistL+ d (negsuc 0) (pos 2)))

  ⊖g⊕0 : (⊖ g) ⊕ z0 ≡ ⊖ g
  ⊖g⊕0 = fin≡ refl

-- division with remainder by 2
decomp : (c : ℤ) → Σ[ d ∈ ℤ ] c ≡ d ·ℤ pos 2 +ℤ ι₂ (c ⋆⟨ Z2 ⟩ g)
decomp (pos zero) = pos 0 , refl
decomp (pos (suc n)) = let (d , r) = decomp (pos n) in up (pos n) (pos n ⋆⟨ Z2 ⟩ g) d r
decomp (negsuc zero) = let (d , r) = down (pos 0) z0 (pos 0) refl in d , r ∙ cong (λ x → d ·ℤ pos 2 +ℤ ι₂ x) ⊖g⊕0
decomp (negsuc (suc n)) = let (d , r) = decomp (negsuc n) in down (negsuc n) (negsuc n ⋆⟨ Z2 ⟩ g) d r

Z2-cyclic : Cyclic Z2
Cyclic.gen Z2-cyclic = g
Cyclic.ord Z2-cyclic = 2
Cyclic.span Z2-cyclic = ℤ/2-elim ∣ pos 0 , refl ∣₁ ∣ pos 1 , fin≡ refl ∣₁
Cyclic.ord-gen Z2-cyclic = fin≡ refl
Cyclic.rel Z2-cyclic c c' r = ∣ fst dc +ℤ (-ℤ fst dc') , lem ∣₁
  where
  dc = decomp c
  dc' = decomp c'
  x = ι₂ (c' ⋆⟨ Z2 ⟩ g)
  lem : c ≡ (fst dc +ℤ (-ℤ fst dc')) ·ℤ pos 2 +ℤ c'
  lem = snd dc ∙ cong (λ y → fst dc ·ℤ pos 2 +ℤ ι₂ y) r
      ∙ ring (fst dc) (fst dc') (pos 2) x
      ∙ cong ((fst dc +ℤ (-ℤ fst dc')) ·ℤ pos 2 +ℤ_) (sym (snd dc'))
    where
    ring : (d d' T y : ℤ) → d ·ℤ T +ℤ y ≡ (d +ℤ (-ℤ d')) ·ℤ T +ℤ (d' ·ℤ T +ℤ y)
    ring d d' T y = solve! ℤCommRing
