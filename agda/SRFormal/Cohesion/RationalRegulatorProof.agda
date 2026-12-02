{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P2 Main Theorem (iii) at U(1), proved from the injectivity of ℚ (card 172).

  P2 Thm main (iii): "At the U(1) level the composite of reg^intra with the rationalization
  K(ℤ,2) → K(ℚ,2) of its target is null-homotopic".

  Proof (`MainThm-iii-holds`):
  • the composite factors as Γ(♭Ê) = ♭BU(1)_conn → ♭BU(1) → K(ℚ,2), u ↦ ratK(h ∣ε u∣), with
    h : ʃBU(1) ≃ K(ℤ,2) (card 108); precomposed with K(♭U(1),1) ≃ ♭BU(1) (card 118) it is
    f : K(♭U(1),1) → K(ℚ,2);
  • on the cover K(♭ℝ,1) → K(♭U(1),1) the map f is null, because ʃBℝ is contractible (card 108) and
    ♭ is natural (cards 105, 118);
  • the kernel of ♭ℝ → ♭U(1) is ♭ℤ (card 107); the homomorphism ♭ℤ → Ω(fibre) ≅ ℚ that the cover
    null-homotopy determines extends to ♭ℝ by `QInjective` (Cited.agda; Baer's theorem, the only use
    of choice), so `null-criterion` (NullCriterion) makes f null.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.Truncation as T using (∣_∣ₕ ; isOfHLevelTrunc)
open import Cubical.HITs.Nullification using (∣_∣)
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emsquash)
import Cubical.HITs.EilenbergMacLane1 as EM₁
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM≃ΩEM+1 ; EM→ΩEM+1 ; EM→ΩEM+1-0ₖ ; EM→ΩEM+1-hom ; isHomogeneousEM)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.NullCriterion

module SRFormal.Cohesion.RationalRegulatorProof
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  (@♭ res : FormClassifiers.FormResolution Rring char0 D)
  (@♭ qinj : QInjective)
  where

open import SRFormal.Cohesion.RationalRegulator J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res
  using (ratK ; rationalized-reg ; MainThm-iii)
open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp using (♭Ab ; ♭Hom ; ♭EM₁ ; ♭EM₁-map ; ♭EM₁-nat)
open import SRFormal.Cohesion.FlatFib J♭crisp ♭crisp using (♭-discrete)
open import SRFormal.Cohesion.FlatPath J♭crisp using (flat-path ; con≡)
open import SRFormal.Cohesion.U1Group Rring char0 using (ιhom ; ι-inj ; πhom ; ker≅ℤ ; π-surj ; U1)
open import SRFormal.Cohesion.DeloopU1 J♭crisp ♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (U1ab)
open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃBU≃∙K₂ ; ʃBR-isContr)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn ; forget)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ ; ʃ-map)

------------------------------------------------------------------------
-- The groups

Rab : AbGroup ℓ-zero
Rab = CommRing→AbGroup Rring

πab : AbGroupHom Rab U1ab
πab = πhom

ιab : AbGroupHom ℤAbGroup Rab
ιab = ιhom

private
  E A B : AbGroup ℓ-zero
  E = ♭Ab Rab
  A = ♭Ab U1ab
  B = ♭Ab ℤAbGroup

  p : AbGroupHom E A
  p = ♭Hom πab

  i : AbGroupHom B E
  i = ♭Hom ιab

  -- a crisp mere existence gives a mere crisp witness
  ♭∥∥ : {@♭ X : Type} (@♭ t : ∥ X ∥₁) → ∥ ♭ X ∥₁
  ♭∥∥ {X} t = Iso.inv T.propTruncTrunc1Iso
    (fst (∥∥crisp 1 (λ _ → T.hLevelTrunc 1 (♭ X)) (λ _ → isOfHLevelTrunc 1) (λ x → ∣ con x ∣ₕ))
         (Iso.fun T.propTruncTrunc1Iso t))

  psurj : (a : fst A) → ∥ Σ[ e ∈ fst E ] fst p e ≡ a ∥₁
  psurj = ♭-ind _ λ u → PT.map (♭-ind _ λ w → con (fst w) , con≡ (snd w)) (♭∥∥ (π-surj u))

  pi0 : (b : fst B) → fst p (fst i b) ≡ AbGroupStr.0g (snd A)
  pi0 = ♭-ind _ λ n → con≡ (snd (Iso.fun ker≅ℤ n))

  ker : (e : fst E) → fst p e ≡ AbGroupStr.0g (snd A) → ∥ Σ[ b ∈ fst B ] fst i b ≡ e ∥₁
  ker = ♭-ind _ λ x r → ∣ ♭-ind (λ _ → Σ[ b ∈ fst B ] fst i b ≡ con x)
    (λ q → con (Iso.inv ker≅ℤ (x , q)) , con≡ (cong fst (Iso.rightInv ker≅ℤ (x , q))))
    (Iso.fun (flat-path _ _) r) ∣₁

  i-inj : (b b' : fst B) → fst i b ≡ fst i b' → b ≡ b'
  i-inj = ♭-ind _ λ n → ♭-ind _ λ m r →
    ♭-ind (λ _ → con n ≡ con m) (λ q → con≡ (ι-inj n m q)) (Iso.fun (flat-path _ _) r)

------------------------------------------------------------------------
-- The map, and its null-homotopy on the cover

open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp renaming (Bhom to FBhom) using ()

Bπ : EM₁ (AbGroup→Group Rab) → EM₁ (AbGroup→Group U1ab)
Bπ = FBhom {Rab} {U1ab} πab

-- card 108's equivalence, opaque (it is only used through h₀ and h-def)
opaque
  h : ʃ BU → EM ℤAbGroup 2
  h = invEq (fst ʃBU≃∙K₂)

  h₀ : h ∣ embase ∣ ≡ 0ₖ {G = ℤAbGroup} 2
  h₀ = cong (invEq (fst ʃBU≃∙K₂)) (sym (snd ʃBU≃∙K₂)) ∙ retEq (fst ʃBU≃∙K₂) (0ₖ {G = ℤAbGroup} 2)

  h-def : (z : ʃ BU) → invEq (fst ʃBU≃∙K₂) z ≡ h z
  h-def z = refl

private

  invEq-comp : {X Y Z : Type} (e : X ≃ Y) (e' : Y ≃ Z) (z : Z)
    → invEq (compEquiv e e') z ≡ invEq e (invEq e' z)
  invEq-comp e e' z = cong (invEq (compEquiv e e')) (sym (cong (fst e') (secEq e _) ∙ secEq e' z))
    ∙ retEq (compEquiv e e') _

  invEq-inv : {X Y : Type} (e : X ≃ Y) (x : X) → invEq (invEquiv e) x ≡ equivFun e x
  invEq-inv e x = cong (invEq (invEquiv e)) (sym (retEq e x)) ∙ retEq (invEquiv e) (equivFun e x)

-- the ℚ-group structure of Ω²K(ℚ,2): j₂ : ℚ ≃ Ω²K(ℚ,2), a homomorphism (opaque: only used through j₂-hom)
private
  L₁ : EM→ΩEM+1 {G = ℚAb} 1 (0ₖ {G = ℚAb} 1) ≡ refl
  L₁ = EM→ΩEM+1-0ₖ {G = ℚAb} 1

  Ω²ℚ : Type
  Ω²ℚ = Path (0ₖ {G = ℚAb} 2 ≡ 0ₖ {G = ℚAb} 2) refl refl

  _+ℚ_ : fst ℚAb → fst ℚAb → fst ℚAb
  _+ℚ_ = AbGroupStr._+_ (snd ℚAb)

opaque
  j₂≃ : fst ℚAb ≃ Ω²ℚ
  j₂≃ = compEquiv (EM≃ΩEM+1 {G = ℚAb} 0) (compEquiv (congEquiv (EM≃ΩEM+1 {G = ℚAb} 1)) (cj≃ L₁))

  j₂-hom : (x y : fst ℚAb) → equivFun j₂≃ (x +ℚ y) ≡ equivFun j₂≃ x ∙ equivFun j₂≃ y
  j₂-hom x y = cong (λ l → cj L₁ (cong (EM→ΩEM+1 {G = ℚAb} 1) l)) (EM→ΩEM+1-hom {G = ℚAb} 0 x y)
    ∙ cong (cj L₁) (cong-∙ (EM→ΩEM+1 {G = ℚAb} 1) _ _) ∙ cj-hom L₁ _ _

private
  j₂⁻-hom : (c d : Ω²ℚ) → invEq j₂≃ (c ∙ d) ≡ invEq j₂≃ c +ℚ invEq j₂≃ d
  j₂⁻-hom = invEq-hom j₂≃ _+ℚ_ _∙_ j₂-hom

module _ (r : AbGroupHom ℤAbGroup ℚAb) where

  private
    g₀ : ♭ BU → EM ℚAb 2
    g₀ w = fst (ratK ℚAb r) (h ∣ ε w ∣)

    f : EM₁ (AbGroup→Group A) → EM ℚAb 2
    f y = g₀ (♭EM₁-map U1ab y)

  private
    -- the two deloopings of p agree (NullCriterion's and FlatEM's are the same recursion)
    B≡ : (y : EM₁ (AbGroup→Group E)) → Bhom {E} {A} p y ≡ FBhom {E} {A} p y
    B≡ = EM₁.elimSet (AbGroup→Group E) {B = λ y → Bhom {E} {A} p y ≡ FBhom {E} {A} p y}
      (λ _ → emsquash _ _) refl (λ g i → refl)

  opaque
    N : (y : EM₁ (AbGroup→Group E)) → f (Bhom {E} {A} p y) ≡ 0ₖ {G = ℚAb} 2
    N y = cong f (B≡ y) ∙ cong g₀ step1 ∙ cong (λ z → fst (ratK ℚAb r) (h z)) step2
        ∙ cong (fst (ratK ℚAb r)) h₀ ∙ snd (ratK ℚAb r)
      where
      x : EM₁ (AbGroup→Group Rab)
      x = ε (♭EM₁-map Rab y)

      step1 : ♭EM₁-map U1ab (FBhom {E} {A} p y) ≡ ♭-map Bπ (♭EM₁-map Rab y)
      step1 = sym (♭EM₁-nat {Rab} {U1ab} πab y)

      contr : Path (ʃ BU) ∣ Bπ x ∣ ∣ embase ∣
      contr = cong (ʃ-map {X = BR} {Y = BU} Bπ) (isContr→isProp ʃBR-isContr ∣ x ∣ ∣ embase ∣)

      step2 : Path (ʃ BU) ∣ ε (♭-map Bπ (♭EM₁-map Rab y)) ∣ ∣ embase ∣
      step2 = cong ∣_∣ (ε-natural Bπ (♭EM₁-map Rab y)) ∙ contr

  module C = Criterion E A B p i psurj pi0 ker (hLevelEM ℚAb 2) (0ₖ {G = ℚAb} 2) f N

  private
    module Fb = Fibre f (0ₖ {G = ℚAb} 2)
    t₀ : Fb.T
    t₀ = embase , N embase

    κ≃₀ = Fb.κ≃ t₀

    -- Θ : F ≅ ℚ, as groups
    Θ : C.F → fst ℚAb
    Θ q = invEq j₂≃ (Fb.κ t₀ q)

    Θ⁻ : fst ℚAb → C.F
    Θ⁻ x = invEq κ≃₀ (equivFun j₂≃ x)

    κ₀ : C.F → Ω²ℚ
    κ₀ = Fb.κ t₀

    κ₀-hom : (q q' : C.F) → κ₀ (q ∙ q') ≡ κ₀ q ∙ κ₀ q'
    κ₀-hom = Fb.κ-hom t₀

    Θ-hom : (q q' : C.F) → Θ (q ∙ q') ≡ Θ q +ℚ Θ q'
    Θ-hom q q' = cong (invEq j₂≃) (κ₀-hom q q') ∙ j₂⁻-hom (κ₀ q) (κ₀ q')

    Θ⁻-hom : (x y : fst ℚAb) → Θ⁻ (x +ℚ y) ≡ Θ⁻ x ∙ Θ⁻ y
    Θ⁻-hom x y = cong (invEq κ≃₀) (j₂-hom x y) ∙ invEq-hom κ≃₀ _∙_ _∙_ κ₀-hom (equivFun j₂≃ x) (equivFun j₂≃ y)

    Θ⁻Θ : (q : C.F) → Θ⁻ (Θ q) ≡ q
    Θ⁻Θ q = cong (invEq κ≃₀) (secEq j₂≃ (κ₀ q)) ∙ retEq κ≃₀ q

    λℚ : AbGroupHom B ℚAb
    λℚ = (λ b → Θ (C.λB b)) , makeIsGroupHom (λ b b' → cong Θ (C.λB-hom b b') ∙ Θ-hom _ _)

    ext : ∥ Σ[ φ ∈ (fst E → C.F) ] ((e e' : fst E) → φ (AbGroupStr._+_ (snd E) e e') ≡ φ e ∙ φ e')
                                 × ((b : fst B) → φ (fst i b) ≡ C.λB b) ∥₁
    ext = PT.map (λ (g , g-ext) → (λ e → Θ⁻ (fst g e))
                  , (λ e e' → cong Θ⁻ (IsGroupHom.pres· (snd g) e e') ∙ Θ⁻-hom _ _)
                  , (λ b → cong Θ⁻ (g-ext b) ∙ Θ⁻Θ (C.λB b)))
      (qinj (♭Ab ℤAbGroup) (♭Ab Rab) ♭-discrete ♭-discrete (♭Hom ιab) i-inj λℚ)

  -- **P2 Main Theorem (iii) at U(1)**: reg^intra followed by K(ℤ,2) → K(ℚ,2) is null-homotopic
  MainThm-iii-holds : ∥ MainThm-iii ℚAb r ∥₁
  MainThm-iii-holds = PT.map (λ nf → →∙Homogeneous≡ (isHomogeneousEM {G = ℚAb} 2) (funExt λ u → H u nf))
    (C.null-criterion ext)
    where
    H : (u : ♭ BU1conn) → ((x : EM₁ (AbGroup→Group A)) → f x ≡ 0ₖ {G = ℚAb} 2)
      → fst (rationalized-reg ℚAb r) u ≡ 0ₖ {G = ℚAb} 2
    H u nf = cong (fst (ratK ℚAb r))
               (invEq-comp (fst ʃBU≃∙K₂) (invEquiv ʃforget) ∣ ε u ∣
                ∙ h-def _
                ∙ cong h (invEq-inv ʃforget ∣ ε u ∣ ∙ cong ∣_∣ (sym (ε-natural forget u))))
           ∙ cong g₀ (sym (secEq (♭EM₁ U1ab) (♭-map forget u)))
           ∙ nf (invEq (♭EM₁ U1ab) (♭-map forget u))
      where
      open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (ʃforget)
