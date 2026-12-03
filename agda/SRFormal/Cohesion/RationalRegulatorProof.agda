{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  P2 Main Theorem (iii) at U(1), on finitely generated groups, by explicit division (card 172).

  P2 Thm main (iii): "At the U(1) level the composite of reg^intra with the rationalization
  K(ℤ,2) → K(ℚ,2) of its target is null-homotopic".

  • `rationalized-reg-factors`: the composite factors as Γ(♭Ê) = ♭BU(1)_conn → ♭BU(1) ≃ K(♭U(1),1)
    → K(ℚ,2); the last map is `rreg`, u ↦ ratK(h ∣ε u∣) with h : ʃBU(1) ≃ K(ℤ,2) (card 108),
    precomposed with K(♭U(1),1) ≃ ♭BU(1) (card 118);
  • `rreg-cover-null`: on the cover K(♭ℝ,1) → K(♭U(1),1) the map is null, because ʃBℝ is
    contractible (card 108) and ♭ is natural (cards 105, 118); the kernel of ♭ℝ → ♭U(1) is ♭ℤ
    (card 107);
  • **`MainThm-iii-fg`**: for every finitely generated abelian group A', given as a finite direct
    sum of cyclic groups (`FinCyc`, FGExtension.agda), and every homomorphism ψ : A' → ♭U(1), the
    composite K(A',1) → K(♭U(1),1) → K(ℚ,2) is null. Proof: pull the cover back along ψ to
    ♭ℤ ↪ E' ↠ A'; extend the homomorphism ♭ℤ → ℚ that the cover null-homotopy determines along
    ♭ℤ ↪ E' by explicit division in ℚ (`fincyc-extends`); conclude by `null-criterion` (card 174).
    No choice is used.

  The fully general case, ψ the identity of ♭U(1) (not finitely generated), needs a homomorphism
  ♭ℝ → ℚ with 1 ↦ 1. That is Baer's theorem; it is not a target.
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
open import Cubical.HITs.EilenbergMacLane1 using (EM₁ ; embase ; emsquash ; emloop)
import Cubical.HITs.EilenbergMacLane1 as EM₁
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; 0ₖ ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM≃ΩEM+1 ; EM→ΩEM+1 ; EM→ΩEM+1-0ₖ ; EM→ΩEM+1-hom ; isHomogeneousEM)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.NullCriterion
open import SRFormal.FGExtension using (ℚAb ; SES ; FinCyc ; fincyc-extends ; ℚ-div ; ℤ² ; ℤ²-fincyc ; pairHom)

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
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn ; forget ; ʃforget)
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


------------------------------------------------------------------------
-- ℚ ≅ the group of fibre loops, for any map into K(ℚ,2)

module FibreQ {X : Type} (g : X → EM ℚAb 2) (t : Fibre.T g (0ₖ {G = ℚAb} 2)) where
  private
    module Fb = Fibre g (0ₖ {G = ℚAb} 2)

  Θ : Fb.Fam t → fst ℚAb
  Θ q = invEq j₂≃ (Fb.κ t q)

  Θ⁻ : fst ℚAb → Fb.Fam t
  Θ⁻ x = invEq (Fb.κ≃ t) (equivFun j₂≃ x)

  Θ-hom : (q q' : Fb.Fam t) → Θ (q ∙ q') ≡ Θ q +ℚ Θ q'
  Θ-hom q q' = cong (invEq j₂≃) (Fb.κ-hom t q q') ∙ j₂⁻-hom (Fb.κ t q) (Fb.κ t q')

  Θ⁻-hom : (x y : fst ℚAb) → Θ⁻ (x +ℚ y) ≡ Θ⁻ x ∙ Θ⁻ y
  Θ⁻-hom x y = cong (invEq (Fb.κ≃ t)) (j₂-hom x y)
    ∙ invEq-hom (Fb.κ≃ t) _∙_ _∙_ (Fb.κ-hom t) (equivFun j₂≃ x) (equivFun j₂≃ y)

  Θ⁻Θ : (q : Fb.Fam t) → Θ⁻ (Θ q) ≡ q
  Θ⁻Θ q = cong (invEq (Fb.κ≃ t)) (secEq j₂≃ (Fb.κ t q)) ∙ retEq (Fb.κ≃ t) q

------------------------------------------------------------------------

module _ (r : AbGroupHom ℤAbGroup ℚAb) where

  private
    g₀ : ♭ BU → EM ℚAb 2
    g₀ w = fst (ratK ℚAb r) (h ∣ ε w ∣)

  -- the rationalized regulator on K(♭U(1),1) ≃ ♭BU(1)
  rreg : EM₁ (AbGroup→Group (♭Ab U1ab)) → EM ℚAb 2
  rreg y = g₀ (♭EM₁-map U1ab y)

  -- reg^intra followed by K(ℤ,2) → K(ℚ,2) factors through rreg
  rationalized-reg-factors : (u : ♭ BU1conn)
    → fst (rationalized-reg ℚAb r) u ≡ rreg (invEq (♭EM₁ U1ab) (♭-map forget u))
  rationalized-reg-factors u =
      cong (fst (ratK ℚAb r))
        (invEq-comp (fst ʃBU≃∙K₂) (invEquiv ʃforget) ∣ ε u ∣
         ∙ h-def _
         ∙ cong h (invEq-inv ʃforget ∣ ε u ∣ ∙ cong ∣_∣ (sym (ε-natural forget u))))
    ∙ cong g₀ (sym (secEq (♭EM₁ U1ab) (♭-map forget u)))

  private
    -- the two deloopings of p agree (NullCriterion's and FlatEM's are the same recursion)
    B≡ : (y : EM₁ (AbGroup→Group E)) → Bhom {E} {A} p y ≡ FBhom {E} {A} p y
    B≡ = EM₁.elimSet (AbGroup→Group E) {B = λ y → Bhom {E} {A} p y ≡ FBhom {E} {A} p y}
      (λ _ → emsquash _ _) refl (λ g i → refl)

  -- on the cover K(♭ℝ,1) → K(♭U(1),1) the rationalized regulator is null
  opaque
    rreg-cover-null : (y : EM₁ (AbGroup→Group E)) → rreg (Bhom {E} {A} p y) ≡ 0ₖ {G = ℚAb} 2
    rreg-cover-null y = cong rreg (B≡ y) ∙ cong g₀ step1 ∙ cong (λ z → fst (ratK ℚAb r) (h z)) step2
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

  -- the restriction along a homomorphism ψ : A' → ♭U(1)
  module Restrict (A' : AbGroup ℓ-zero) (ψ : AbGroupHom A' A) where
    private
      module A' = AbGroupStr (snd A')
      module Aᵍ = AbGroupStr (snd A)
      module Eᵍ = AbGroupStr (snd E)

      pp : {x : fst A' × fst E} → isProp (fst ψ (fst x) ≡ fst p (snd x))
      pp = Aᵍ.is-set _ _

    -- the pulled-back cover E' = A' ×_{♭U(1)} ♭ℝ
    E' : AbGroup ℓ-zero
    E' = makeAbGroup {G = Σ[ x ∈ fst A' × fst E ] fst ψ (fst x) ≡ fst p (snd x)}
      ((A'.0g , Eᵍ.0g) , IsGroupHom.pres1 (snd ψ) ∙ sym (IsGroupHom.pres1 (snd p)))
      (λ ((a , e) , s) ((a' , e') , s') → ((a A'.+ a') , (e Eᵍ.+ e')) ,
         IsGroupHom.pres· (snd ψ) a a' ∙ cong₂ Aᵍ._+_ s s' ∙ sym (IsGroupHom.pres· (snd p) e e'))
      (λ ((a , e) , s) → ((A'.- a) , (Eᵍ.- e)) ,
         IsGroupHom.presinv (snd ψ) a ∙ cong Aᵍ.-_ s ∙ sym (IsGroupHom.presinv (snd p) e))
      (isSetΣ (isSet× A'.is-set Eᵍ.is-set) (λ _ → isProp→isSet pp))
      (λ x y z → Σ≡Prop (λ _ → pp) (ΣPathP (A'.+Assoc (fst (fst x)) (fst (fst y)) (fst (fst z))
                                          , Eᵍ.+Assoc (snd (fst x)) (snd (fst y)) (snd (fst z)))))
      (λ x → Σ≡Prop (λ _ → pp) (ΣPathP (A'.+IdR (fst (fst x)) , Eᵍ.+IdR (snd (fst x)))))
      (λ x → Σ≡Prop (λ _ → pp) (ΣPathP (A'.+InvR (fst (fst x)) , Eᵍ.+InvR (snd (fst x)))))
      (λ x y → Σ≡Prop (λ _ → pp) (ΣPathP (A'.+Comm (fst (fst x)) (fst (fst y))
                                       , Eᵍ.+Comm (snd (fst x)) (snd (fst y)))))

    p' : AbGroupHom E' A'
    p' = (λ x → fst (fst x)) , makeIsGroupHom (λ _ _ → refl)

    π₂ : AbGroupHom E' E
    π₂ = (λ x → snd (fst x)) , makeIsGroupHom (λ _ _ → refl)

    i' : AbGroupHom B E'
    i' = (λ b → (A'.0g , fst i b) , IsGroupHom.pres1 (snd ψ) ∙ sym (pi0 b)) ,
         makeIsGroupHom (λ b b' → Σ≡Prop (λ _ → pp) (ΣPathP (sym (A'.+IdR _) , IsGroupHom.pres· (snd i) b b')))

    S' : SES B E' A'
    SES.i S' = i'
    SES.p S' = p'
    SES.psurj S' a = PT.map (λ (e , q) → ((a , e) , sym q) , refl) (psurj (fst ψ a))
    SES.pi0 S' b = refl
    SES.ker S' ((a , e) , s) q = PT.map (λ (b , ib) → b , Σ≡Prop (λ _ → pp) (ΣPathP (sym q , ib)))
      (ker e (sym s ∙ cong (fst ψ) q ∙ IsGroupHom.pres1 (snd ψ)))
    SES.iinj S' b b' q = i-inj b b' (cong (λ x → snd (fst x)) q)

    comm : (y : EM₁ (AbGroup→Group E'))
      → Bhom {A'} {A} ψ (Bhom {E'} {A'} p' y) ≡ Bhom {E} {A} p (Bhom {E'} {E} π₂ y)
    comm = EM₁.elimSet (AbGroup→Group E') (λ _ → emsquash _ _) refl (λ g i j → emloop (snd g j) i)

    f' : EM₁ (AbGroup→Group A') → EM ℚAb 2
    f' x = rreg (Bhom {A'} {A} ψ x)

    N' : (y : EM₁ (AbGroup→Group E')) → f' (Bhom {E'} {A'} p' y) ≡ 0ₖ {G = ℚAb} 2
    N' y = cong rreg (comm y) ∙ rreg-cover-null (Bhom {E'} {E} π₂ y)

    module C' = Criterion E' A' B p' i' (SES.psurj S') (SES.pi0 S') (SES.ker S')
      (hLevelEM ℚAb 2) (0ₖ {G = ℚAb} 2) f' N'
    module Q' = FibreQ f' (embase , N' embase)

    λℚ : AbGroupHom B ℚAb
    λℚ = (λ b → Q'.Θ (C'.λB b)) , makeIsGroupHom (λ b b' → cong Q'.Θ (C'.λB-hom b b') ∙ Q'.Θ-hom _ _)

    null : FinCyc A' → ∥ ((x : EM₁ (AbGroup→Group A')) → f' x ≡ 0ₖ {G = ℚAb} 2) ∥₁
    null X = C'.null-criterion (PT.map
      (λ (φ , φ-ext) → (λ e → Q'.Θ⁻ (fst φ e))
                     , (λ e e' → cong Q'.Θ⁻ (IsGroupHom.pres· (snd φ) e e') ∙ Q'.Θ⁻-hom _ _)
                     , (λ b → cong Q'.Θ⁻ (φ-ext b) ∙ Q'.Θ⁻Θ (C'.λB b)))
      (fincyc-extends X ℚAb ℚ-div B E' S' λℚ))

  -- **P2 Main Theorem (iii) at U(1), on finitely generated groups**: for every finite direct sum
  -- of cyclic groups A' and every homomorphism ψ : A' → ♭U(1), the rationalized regulator
  -- restricted along K(ψ,1) : K(A',1) → K(♭U(1),1) is null
  MainThm-iii-fg : (A' : AbGroup ℓ-zero) (ψ : AbGroupHom A' (♭Ab U1ab)) → FinCyc A'
    → ∥ ((x : EM₁ (AbGroup→Group A')) → rreg (Bhom {A'} {♭Ab U1ab} ψ x) ≡ 0ₖ {G = ℚAb} 2) ∥₁
  MainThm-iii-fg A' ψ = Restrict.null A' ψ

  -- non-vacuity, the case with content: any two classes u, v ∈ ♭U(1) span ℤ² → ♭U(1), and the
  -- rationalized regulator on the torus K(ℤ²,1) is null (H²(T²;ℚ) = ℚ, so this is not automatic)
  MainThm-iii-torus : (u v : fst (♭Ab U1ab))
    → ∥ ((x : EM₁ (AbGroup→Group ℤ²)) → rreg (Bhom {ℤ²} {♭Ab U1ab} (pairHom (♭Ab U1ab) u v) x)
                                          ≡ 0ₖ {G = ℚAb} 2) ∥₁
  MainThm-iii-torus u v = MainThm-iii-fg ℤ² (pairHom (♭Ab U1ab) u v) ℤ²-fincyc
