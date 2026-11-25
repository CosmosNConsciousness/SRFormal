{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The axioms of the synthetic cohesive layer (Stage 13; card 104). docs/CohesivePlan.md §2 names
  a model for each: the ∞-Cahiers topos SynthDiff∞Grpd.

  [Sh] = Shulman, arXiv:1509.07584v3; [My] = Myers, arXiv:2106.15390v2.

  • The crisp induction principles of spatial type theory ([Sh] §5). [Sh] derives them from ♯;
    Agda's --cohesion has no ♯, so each is an axiom here, citing the result it stands for, given
    as an eliminator together with its computation rule.
  • The line: a commutative ring R of characteristic 0 with the Kock–Lawvere axiom for
    𝔻 = {d : R | d² = 0} (P1 eq. (formal-disk)). This is the record `Line`.
  • Real cohesion for R ([Sh] §8 Axiom R♭; [My] Assumption 1 "Axiom ℝ♭" with the smooth reals):
    a crisp type is discrete iff it is R-null.

  How they enter. Agda 2.8 rejects a record field whose type mentions ♭ ("… is not usable at the
  required modality @ω"; agda/cohesion-test). So the axioms mentioning ♭ are not record fields:
  their *types* are defined here, and each synthetic module takes them as crisp module
  parameters. The ring axioms, which do not mention ♭, are the record `Line`. Nothing is
  postulated, and --safe holds. [My] Assumption 1: "All assumptions are crisp".
-}
module SRFormal.Cohesion.Axioms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int using (ℤ ; pos ; negsuc)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.S1 using (S¹ ; base ; loop)
open import Cubical.HITs.Truncation using (hLevelTrunc ; ∣_∣ₕ)
open import Cubical.HITs.Nullification using (isNull)

open import SRFormal.Cohesion.Flat

------------------------------------------------------------------------
-- Spatial type theory: the crisp induction principles ([Sh] §5)

-- [Sh] Lemma 5.1 (crisp ♭-induction)
♭Crisp : Typeω
♭Crisp = {@♭ ℓ ℓ' : Level} {@♭ A : Type ℓ} (@♭ C : (@♭ x : ♭ A) → Type ℓ')
  (@♭ f : (@♭ a : A) → C (con a))
  → Σ[ g ∈ ((@♭ x : ♭ A) → C x) ] ((@♭ a : A) → g (con a) ≡ f a)

-- [Sh] Thm 5.6 (crisp Id-induction)
J♭Crisp : Typeω
J♭Crisp = {@♭ ℓ ℓ' : Level} {@♭ B : Type ℓ} (@♭ C : (@♭ u v : B) (@♭ p : u ≡ v) → Type ℓ')
  (@♭ d : (@♭ u : B) → C u u refl)
  → Σ[ g ∈ ((@♭ u v : B) (@♭ p : u ≡ v) → C u v p) ] ((@♭ u : B) → g u u refl ≡ d u)

-- [Sh] Thm 5.8 (crisp truncation-induction)
∥∥Crisp : Typeω
∥∥Crisp = {@♭ ℓ ℓ' : Level} (@♭ n : HLevel) {@♭ A : Type ℓ}
  (@♭ C : (@♭ z : hLevelTrunc n A) → Type ℓ') (@♭ hC : (@♭ z : hLevelTrunc n A) → isOfHLevel n (C z))
  (@♭ f : (@♭ a : A) → C ∣ a ∣ₕ)
  → Σ[ g ∈ ((@♭ z : hLevelTrunc n A) → C z) ] ((@♭ a : A) → g ∣ a ∣ₕ ≡ f a)

module _ (@♭ J♭crisp : J♭Crisp) where

  -- crisp transport along a crisp identification ([Sh], after Thm 5.6)
  tr♭ : {@♭ ℓ ℓ' : Level} {@♭ B : Type ℓ} (@♭ C : (@♭ z : B) → Type ℓ') {@♭ u v : B}
    (@♭ p : u ≡ v) → C u → C v
  tr♭ C {u} {v} p = fst (J♭crisp (λ u v _ → C u → C v) (λ _ c → c)) u v p

  -- [Sh] Thm 5.7 and the remark after it: "Similarly, we have crisp induction for S¹"
  S¹Crisp : Typeω
  S¹Crisp = {@♭ ℓ : Level} (@♭ C : (@♭ z : S¹) → Type ℓ) (@♭ b : C base)
    (@♭ l : tr♭ C loop b ≡ b) → Σ[ g ∈ ((@♭ z : S¹) → C z) ] (g base ≡ b)

------------------------------------------------------------------------
-- The line

module _ (@♭ Rring : CommRing ℓ-zero) where

  private
    R : Type
    R = fst Rring
  open CommRingStr (snd Rring)

  -- the first-order infinitesimal disk 𝔻 = {d : R | d² = 0} (P1 eq. (formal-disk))
  𝔻 : Type
  𝔻 = Σ[ d ∈ R ] d · d ≡ 0r

  -- the additive group of R, and the ring map ℤ → R (n ↦ n·1)
  Radd : Group ℓ-zero
  Radd = AbGroup→Group (CommRing→AbGroup Rring)

  fromℤ : ℤ → R
  fromℤ n = n ℤ[ Radd ]· 1r

  -- the family at which ʃ nullifies: the line itself
  Line : Unit → Type
  Line _ = R

  -- the ring axioms of the line
  record LineAxioms : Type where
    field
      -- characteristic 0 ([My] Assumption 1; used as in [Sh] Cor 9.4)
      char0 : (n : ℤ) → fromℤ n ≡ 0r → n ≡ pos 0
      -- Kock–Lawvere for 𝔻 (Kock, SDG, Part I §1): (a, b) ↦ (d ↦ a + b·d) is an equivalence
      KL : isEquiv (λ (ab : R × R) (d : 𝔻) → fst ab + snd ab · fst d)

  -- real cohesion for R ([Sh] Axiom R♭; [My] Axiom ℝ♭): a crisp A is discrete iff R-null
  R♭→ : Typeω
  R♭→ = {@♭ ℓ : Level} (@♭ A : Type ℓ) → isEquiv (ε {A = A}) → isNull Line A

  R♭← : Typeω
  R♭← = {@♭ ℓ : Level} (@♭ A : Type ℓ) → isNull Line A → isEquiv (ε {A = A})

  -- **The only crisp infinitesimal is 0: ♭𝔻 ≃ 1** (Stage 16; card 104). P1 §2.2: "The points D
  -- are infinitesimal: a map from an ordinary Cartesian space into D factors uniquely through its
  -- point", and "As a sheaf on C^∞Cart it sends U to {f ∈ C^∞(U) : f² = 0}, and C^∞(U) is
  -- reduced, so that set is {0} and 𝔻 becomes the terminal object." Model: in the ∞-Cahiers topos
  -- the crisp (global) points of 𝔻 are the maps from the point ℝ⁰, i.e. {ε ∈ ℝ | ε² = 0} = {0}.
  -- Taken as a crisp module parameter where used; it does not follow from the other axioms.
  ♭𝔻≃1 : Type
  ♭𝔻≃1 = isContr (♭ 𝔻)

  -- **R is a ℚ-algebra** (Stage 16; card 118): every positive integer is invertible in R. No
  -- derivation from the other axioms was found: characteristic 0 makes n·1 ≠ 0 (ℤ → R injective),
  -- not invertible; Kock–Lawvere constrains maps out of 𝔻; R♭ concerns discreteness. Model: the
  -- line of the Cahiers topos is represented by C^∞(ℝ), which contains ℚ ⊆ ℝ.
  ℚAlgebra : Type
  ℚAlgebra = (n : ℕ) → Σ[ r ∈ R ] fromℤ (pos (suc n)) · r ≡ 1r
