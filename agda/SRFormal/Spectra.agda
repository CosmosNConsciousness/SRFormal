{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Spectra (Step 3, L-S; card 160).

  P1 §2.3: "the stable enhancement Stab(𝓔_ω) ↪ T𝓔_ω"; "Fix the stable cohesive homotopy type
  Ê_ω ∈ Stab(𝓔_ω)"; eq. (u1-shape) "ΠÊ_ω ≃ Σ²Hℤ"; Def being-becoming: "Because 𝓔_ω(X,−) … is
  additive on Stab(𝓔_ω), these are abelian groups".

  • `ΩSpectrum`: an Ω-spectrum, given by its levels n ≥ 0 and pointed equivalences Eₙ ≃∙ ΩEₙ₊₁;
    `toSpectrum` makes it a ℤ-indexed spectrum of the cubical library (`Cubical.Homotopy.Spectrum`,
    after van Doorn), the negative levels being iterated loop spaces of E₀.
  • `Σ[_]` (shift), `H A` (the Eilenberg–MacLane spectrum, levels K(A, n)), `Σ²Hℤ`.
  • `SpEquiv`: levelwise pointed equivalences with commuting squares.
  • `classes E X = ∥ X → E₀ ∥₂`, an abelian group (`classesAb`): E₀ ≃ Ω²E₂, and π₀ of maps into a
    double loop space is abelian (Eckmann–Hilton, pointwise).
-}
module SRFormal.Spectra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc ; rUnit ; rCancel)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc)
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Loopspace using (Ω ; Ω^_ ; EH)
open import Cubical.Homotopy.Prespectrum using (GenericPrespectrum)
open import Cubical.Homotopy.Spectrum using (Spectrum)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1 ; EM→ΩEM+1-0ₖ)

------------------------------------------------------------------------
-- Ω-spectra

record ΩSpectrum : Type₁ where
  field
    space : ℕ → Pointed ℓ-zero
    σ : (n : ℕ) → space n ≃∙ Ω (space (suc n))

open ΩSpectrum public

-- **as a ℤ-indexed spectrum**: the negative levels are the iterated loop spaces of E₀
toSpectrum : ΩSpectrum → Spectrum ℓ-zero
GenericPrespectrum.space (Spectrum.prespectrum (toSpectrum E)) (pos n) = space E n
GenericPrespectrum.space (Spectrum.prespectrum (toSpectrum E)) (negsuc n) = (Ω^ (suc n)) (space E 0)
GenericPrespectrum.map (Spectrum.prespectrum (toSpectrum E)) (pos n) = ≃∙map (σ E n)
GenericPrespectrum.map (Spectrum.prespectrum (toSpectrum E)) (negsuc zero) = idfun∙ _
GenericPrespectrum.map (Spectrum.prespectrum (toSpectrum E)) (negsuc (suc n)) = idfun∙ _
Spectrum.equiv (toSpectrum E) (pos n) = snd (fst (σ E n))
Spectrum.equiv (toSpectrum E) (negsuc zero) = idIsEquiv _
Spectrum.equiv (toSpectrum E) (negsuc (suc n)) = idIsEquiv _

-- the shift: (ΣE)ₙ = E_{n+1}, and Σᵏ
Σ¹ : ΩSpectrum → ΩSpectrum
space (Σ¹ E) n = space E (suc n)
σ (Σ¹ E) n = σ E (suc n)

Σ[_] : ℕ → ΩSpectrum → ΩSpectrum
Σ[ zero ] E = E
Σ[ suc k ] E = Σ¹ (Σ[ k ] E)

-- the desuspension Σ⁻¹: (Σ⁻¹E)₀ = ΩE₀, (Σ⁻¹E)ₙ₊₁ = Eₙ
Σ⁻¹ : ΩSpectrum → ΩSpectrum
space (Σ⁻¹ E) zero = Ω (space E 0)
space (Σ⁻¹ E) (suc n) = space E n
σ (Σ⁻¹ E) zero = idEquiv∙ _
σ (Σ⁻¹ E) (suc n) = σ E n

------------------------------------------------------------------------
-- The Eilenberg–MacLane spectrum

H : AbGroup ℓ-zero → ΩSpectrum
space (H A) n = EM∙ A n
σ (H A) n = EM≃ΩEM+1 {G = A} n , EM→ΩEM+1-0ₖ {G = A} n

-- **Σ²Hℤ**: levels K(ℤ, n + 2) (definitionally EM ℤ (suc (suc n)))
Σ²Hℤ : ΩSpectrum
Σ²Hℤ = Σ[ 2 ] (H ℤAbGroup)

------------------------------------------------------------------------
-- Equivalences of spectra: levelwise pointed equivalences whose squares commute

record SpEquiv (E F : ΩSpectrum) : Type where
  field
    e : (n : ℕ) → space E n ≃∙ space F n
    -- Ω(e_{n+1}) ∘ σ^E_n = σ^F_n ∘ e_n, pointwise
    square : (n : ℕ) (x : typ (space E n))
      → sym (snd (e (suc n))) ∙∙ cong (fst (fst (e (suc n)))) (fst (fst (σ E n)) x) ∙∙ snd (e (suc n))
      ≡ fst (fst (σ F n)) (fst (fst (e n)) x)

------------------------------------------------------------------------
-- Classes at a test object: π₀(X → E₀) is an abelian group

classes : ΩSpectrum → Type → Type
classes E X = ∥ (X → typ (space E 0)) ∥₂

-- π₀ of maps into a double loop space, with pointwise composition
module _ (B : Pointed ℓ-zero) (X : Type) where

  private
    L = typ ((Ω^ 2) B)
    G = ∥ (X → L) ∥₂

    _+G_ : G → G → G
    _+G_ = ST.rec2 squash₂ (λ f g → ∣ (λ x → f x ∙ g x) ∣₂)

    -G_ : G → G
    -G_ = ST.map (λ f x → sym (f x))

    0g : G
    0g = ∣ (λ _ → refl) ∣₂

  Ω²classesAb : AbGroup ℓ-zero
  Ω²classesAb = makeAbGroup {G = G} 0g _+G_ -G_ squash₂
    (ST.elim3 (λ _ _ _ → isProp→isSet (squash₂ _ _))
      (λ f g h → cong ∣_∣₂ (funExt λ x → assoc (f x) (g x) (h x))))
    (ST.elim (λ _ → isProp→isSet (squash₂ _ _)) (λ f → cong ∣_∣₂ (funExt λ x → sym (rUnit (f x)))))
    (ST.elim (λ _ → isProp→isSet (squash₂ _ _)) (λ f → cong ∣_∣₂ (funExt λ x → rCancel (f x))))
    (ST.elim2 (λ _ _ → isProp→isSet (squash₂ _ _)) (λ f g → cong ∣_∣₂ (funExt λ x → EH 0 (f x) (g x))))

-- E₀ ≃ Ω²E₂
private
  Ω≃ : {A B : Pointed ℓ-zero} → A ≃∙ B → typ (Ω A) ≃ typ (Ω B)
  Ω≃ {A} {B} ((f , ef) , p) =
    compEquiv (congEquiv (f , ef)) (isoToEquiv (iso (λ q → sym p ∙∙ q ∙∙ p) (λ q → p ∙∙ q ∙∙ sym p)
      (λ q → doubleCompPath-elim' (sym p) (p ∙∙ q ∙∙ sym p) p
           ∙ cong (λ r → sym p ∙ r ∙ p) (doubleCompPath-elim' p q (sym p))
           ∙ cancel q)
      (λ q → doubleCompPath-elim' p (sym p ∙∙ q ∙∙ p) (sym p)
           ∙ cong (λ r → p ∙ r ∙ sym p) (doubleCompPath-elim' (sym p) q p)
           ∙ cancel' q)))
    where
    open import Cubical.Foundations.Equiv.Properties using (congEquiv)
    open import Cubical.Foundations.GroupoidLaws using (doubleCompPath-elim' ; lCancel ; lUnit)
    cancel : (q : pt B ≡ pt B) → sym p ∙ (p ∙ q ∙ sym p) ∙ p ≡ q
    cancel q = cong (sym p ∙_) (sym (assoc p (q ∙ sym p) p) ∙ cong (p ∙_) (sym (assoc q (sym p) p)
      ∙ cong (q ∙_) (lCancel p) ∙ sym (rUnit q)))
      ∙ assoc (sym p) p q ∙ cong (_∙ q) (lCancel p) ∙ sym (lUnit q)
    cancel' : (q : f (pt A) ≡ f (pt A)) → p ∙ (sym p ∙ q ∙ p) ∙ sym p ≡ q
    cancel' q = cong (p ∙_) (sym (assoc (sym p) (q ∙ p) (sym p)) ∙ cong (sym p ∙_) (sym (assoc q p (sym p))
      ∙ cong (q ∙_) (rCancel p) ∙ sym (rUnit q)))
      ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

E₀≃Ω²E₂ : (E : ΩSpectrum) → typ (space E 0) ≃ typ ((Ω^ 2) (space E 2))
E₀≃Ω²E₂ E = compEquiv (fst (σ E 0)) (Ω≃ (σ E 1))

-- **P1 Def being-becoming: the classes at X form an abelian group**
classesAb : (E : ΩSpectrum) (X : Type) → AbGroup ℓ-zero
classesAb E X = Ω²classesAb (space E 2) X

classes≅ : (E : ΩSpectrum) (X : Type) → Iso (classes E X) (fst (classesAb E X))
classes≅ E X = ST.setTruncIso (equivToIso (equivΠCod (λ _ → E₀≃Ω²E₂ E)))
