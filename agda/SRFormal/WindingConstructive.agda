{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The winding is computed without choice (P3 Thm 4.9 at U(1); card 196, the Agda port of card 30).

  P3 Thm 4.9 reads the charge off the lift as the winding w(θ) = (θ_N − θ_0)/2π of the lifted
  gauge transformation; for the winding sector A⁽ⁿ⁾ it is n, "a specific integer, computed from
  the same causal datum". The Lean card 30 extracts the winding of a gauge transformation with
  `Classical.choice` (`.choose` of the existential). Here the same extraction is done without any
  choice principle:

  • a lifted gauge transformation is given in turns, θ_j = 2π τ_j with τ : ℤ → ℚ, and its
    defining property is a *mere* existence: ∥ Σ w , ∀ j , τ (j + N) ≡ τ j + w ∥₁;
  • the winding is the unique w with τ_N ≡ τ_0 + w. Uniqueness holds because ℚ is a group (one
    cancels τ_0) and ℤ → ℚ is injective, so the type of such w is a proposition, and the winding
    is extracted from the mere existence by the elimination rule of the truncation into a
    proposition ("unique choice", a theorem of type theory, not a choice axiom);
  • for θ⁽ⁿ⁾, τ_j = nj/N, the winding is n (`winding-θ⁽ⁿ⁾`), and on concrete data it computes:
    `winding 5 (θ⁽ⁿ⁾ 4 3) ≡ 3` (N = 4 + 1) holds by `refl`.

  No postulates, no module parameters.
-}
module SRFormal.WindingConstructive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc)
open import Cubical.Data.NatPlusOne using (ℕ₊₁ ; 1+_)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; pos0+) renaming (_+_ to _+ℤ_ ; _·_ to _·ℤ_)
open import Cubical.Data.Rationals.Base using (ℚ ; [_/_] ; isSetℚ ; eq/⁻¹)
open import Cubical.Data.Rationals.Properties using (_+_ ; +CancelL)
open import Cubical.HITs.SetQuotients using (eq/)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)

------------------------------------------------------------------------
-- integers inside ℚ

ι : ℤ → ℚ
ι w = [ w / 1+ 0 ]

ι-inj : (w w' : ℤ) → ι w ≡ ι w' → w ≡ w'
ι-inj w w' r = sym (ℤ.·IdR w) ∙ eq/⁻¹ (w , 1+ 0) (w' , 1+ 0) r ∙ ℤ.·IdR w'

------------------------------------------------------------------------
-- lifted gauge transformations of period N, in turns

-- the defining property of a lift with winding w: τ (j + N) = τ j + w for every j
IsLiftOf : (N : ℕ) → (ℤ → ℚ) → ℤ → Type
IsLiftOf N τ w = (j : ℤ) → τ (j +ℤ pos N) ≡ τ j + ι w

-- the gauge group in turns: the winding exists, merely (as in Lean's `gaugeGroup N`)
GaugeTurns : ℕ → Type
GaugeTurns N = Σ[ τ ∈ (ℤ → ℚ) ] ∥ Σ[ w ∈ ℤ ] IsLiftOf N τ w ∥₁

------------------------------------------------------------------------
-- the winding, by unique choice

-- w with τ_N = τ_0 + w, i.e. w = τ_N − τ_0 = (θ_N − θ_0)/2π
WindingOf : (N : ℕ) → (ℤ → ℚ) → Type
WindingOf N τ = Σ[ w ∈ ℤ ] τ (pos N) ≡ τ (pos 0) + ι w

isPropWindingOf : (N : ℕ) (τ : ℤ → ℚ) → isProp (WindingOf N τ)
isPropWindingOf N τ (w , r) (w' , r') =
  Σ≡Prop (λ _ → isSetℚ _ _) (ι-inj w w' (+CancelL (τ (pos 0)) (ι w) (ι w') (sym r ∙ r')))

lift→winding : (N : ℕ) (τ : ℤ → ℚ) (w : ℤ) → IsLiftOf N τ w → WindingOf N τ
lift→winding N τ w h = w , cong τ (pos0+ (pos N)) ∙ h (pos 0)

windingOf : (N : ℕ) (θ : GaugeTurns N) → WindingOf N (fst θ)
windingOf N (τ , h) = PT.rec (isPropWindingOf N τ) (λ (w , l) → lift→winding N τ w l) h

-- **the winding w(θ) = (θ_N − θ_0)/2π, as a function, without choice**
winding : (N : ℕ) → GaugeTurns N → ℤ
winding N θ = fst (windingOf N θ)

winding-spec : (N : ℕ) (θ : GaugeTurns N) → fst θ (pos N) ≡ fst θ (pos 0) + ι (winding N θ)
winding-spec N θ = snd (windingOf N θ)

-- the winding is the w of any witness of the lift property
winding-unique : (N : ℕ) (θ : GaugeTurns N) (w : ℤ) → IsLiftOf N (fst θ) w → winding N θ ≡ w
winding-unique N θ w l = cong fst (isPropWindingOf N (fst θ) (windingOf N θ) (lift→winding N (fst θ) w l))

------------------------------------------------------------------------
-- the winding sector θ⁽ⁿ⁾, τ_j = n j / N  (N = m + 1)

τ⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → ℤ → ℚ
τ⁽ⁿ⁾ m n j = [ n ·ℤ j / 1+ m ]

τ⁽ⁿ⁾-lift : (m : ℕ) (n : ℤ) → IsLiftOf (suc m) (τ⁽ⁿ⁾ m n) n
τ⁽ⁿ⁾-lift m n j = eq/ _ _ lem
  where
  P : ℤ
  P = pos (suc m)
  lem : (n ·ℤ (j +ℤ P)) ·ℤ pos (suc (m ℕ.· 1)) ≡ ((n ·ℤ j) ·ℤ pos 1 +ℤ n ·ℤ P) ·ℤ P
  lem = cong (λ k → (n ·ℤ (j +ℤ P)) ·ℤ pos (suc k)) (ℕ.·-identityʳ m)
      ∙ cong (_·ℤ P) (ℤ.·DistR+ n j P ∙ cong (_+ℤ n ·ℤ P) (sym (ℤ.·IdR (n ·ℤ j))))

θ⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → GaugeTurns (suc m)
θ⁽ⁿ⁾ m n = τ⁽ⁿ⁾ m n , ∣ n , τ⁽ⁿ⁾-lift m n ∣₁

-- **the winding of θ⁽ⁿ⁾ is n**: by computation, for every m and n
winding-θ⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → winding (suc m) (θ⁽ⁿ⁾ m n) ≡ n
winding-θ⁽ⁿ⁾ m n = refl

-- and independently of how the lift property is witnessed
winding-θ⁽ⁿ⁾' : (m : ℕ) (n : ℤ) (h : ∥ Σ[ w ∈ ℤ ] IsLiftOf (suc m) (τ⁽ⁿ⁾ m n) w ∥₁)
  → winding (suc m) (τ⁽ⁿ⁾ m n , h) ≡ n
winding-θ⁽ⁿ⁾' m n h = winding-unique (suc m) (τ⁽ⁿ⁾ m n , h) n (τ⁽ⁿ⁾-lift m n)

------------------------------------------------------------------------
-- concrete values, by refl (the Lean card's #eval examples)

-- N = 5, n = 3
example-5-3 : winding 5 (θ⁽ⁿ⁾ 4 (pos 3)) ≡ pos 3
example-5-3 = refl

-- N = 7, n = −2
example-7-−2 : winding 7 (θ⁽ⁿ⁾ 6 (negsuc 1)) ≡ negsuc 1
example-7-−2 = refl
