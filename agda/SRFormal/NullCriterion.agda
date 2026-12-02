{-# OPTIONS --cubical --safe --guardedness #-}
{-
  A null-homotopy criterion for maps out of K(A,1) (Step 10a; card 172, the proof of P2 Main
  Theorem (iii)).

  Let p : E → A be a surjective homomorphism of abelian groups whose kernel is the image of
  i : B → E, let Y be a 2-type with a point y₀, and let f : K(A,1) → Y be a map whose composite with
  K(p,1) : K(E,1) → K(A,1) is null: N : (y : K(E,1)) → f (K(p,1) y) ≡ y₀. On the kernel, N determines a
  homomorphism λ : B → F into the group F = Ω(f(base) ≡ y₀, N base) of loops of the fibre (≅ Ω²Y).
  **If λ extends along i to a homomorphism E → F, then f is null**: `null-criterion`.

  Proof. Let T = Σ (x : K(A,1)) (f x ≡ y₀), a 1-type; a null-homotopy of f is a section of
  fst : T → K(A,1), and by EM₁-recursion a section is a homomorphism ψ : A → Ω(T, t₀) lifting the
  loops. N gives such a lift ψ' : E → Ω(T, t₀) of p. The fibre loops ι : F → Ω(T, t₀) are central
  (`central`: conjugation by a loop is transport in t ↦ (snd t ≡ snd t), which is trivial because that
  family is uniformly ≃ Ω²Y), and on the kernel ψ' = ι ∘ λ. With φ : E → F extending λ,
  ψ'' = ψ' · ι(φ)⁻¹ is a homomorphism that kills the kernel; it descends along the surjection p.
-}
module SRFormal.NullCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.PropositionalTruncation.Properties using (module SetElim)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash ; emloop-comp ; emloop-1g)

-- the delooping of a homomorphism
Bhom : {A B : AbGroup ℓ-zero} → AbGroupHom A B → EM₁ (AbGroup→Group A) → EM₁ (AbGroup→Group B)
Bhom {A} {B} f = EM₁.rec' (AbGroup→Group A) emsquash embase (λ a → emloop (fst f a))
  (λ a b → cong emloop (IsGroupHom.pres· (snd f) a b) ∙ emloop-comp _ (fst f a) (fst f b))

------------------------------------------------------------------------
-- Path lemmas

dc-refl : {A : Type} {y z : A} (r : y ≡ z) → refl ∙∙ r ∙∙ refl ≡ r
dc-refl r = doubleCompPath-elim refl r refl ∙ sym (rUnit _) ∙ sym (lUnit r)

dc-inj : {A : Type} {x y z w : A} (a : x ≡ y) (b : z ≡ w) {r r' : y ≡ z}
  → (a ∙∙ r ∙∙ b) ≡ (a ∙∙ r' ∙∙ b) → r ≡ r'
dc-inj {y = y} {z = z} a b {r} {r'} =
  J (λ x s → (sym s ∙∙ r ∙∙ b) ≡ (sym s ∙∙ r' ∙∙ b) → r ≡ r')
    (J (λ w b' → (refl ∙∙ r ∙∙ b') ≡ (refl ∙∙ r' ∙∙ b') → r ≡ r')
       (λ h → sym (dc-refl r) ∙ h ∙ dc-refl r') b)
    (sym a)

-- cjugation by a path
cj : {X : Type} {x y : X} (L : x ≡ y) → x ≡ x → y ≡ y
cj L q = sym L ∙∙ q ∙∙ L

cj-hom : {X : Type} {x y : X} (L : x ≡ y) (q q' : x ≡ x) → cj L (q ∙ q') ≡ cj L q ∙ cj L q'
cj-hom {x = x} L q q' = J (λ y L → cj L (q ∙ q') ≡ cj L q ∙ cj L q')
  (dc-refl _ ∙ cong₂ _∙_ (sym (dc-refl q)) (sym (dc-refl q'))) L

cj≃ : {X : Type} {x y : X} (L : x ≡ y) → (x ≡ x) ≃ (y ≡ y)
cj≃ {x = x} L = isoToEquiv (iso (cj L) (cj (sym L))
  (λ q → J (λ y L → (q : y ≡ y) → cj L (cj (sym L) q) ≡ q)
           (λ q → cong (cj refl) (dc-refl q) ∙ dc-refl q) L q)
  (λ q → J (λ y L → cj (sym L) (cj L q) ≡ q)
           (cong (cj refl) (dc-refl q) ∙ dc-refl q) L))

-- the inverse of a homomorphic equivalence is homomorphic
invEq-hom : {X Y : Type} (e : X ≃ Y) (_·_ : X → X → X) (_*_ : Y → Y → Y)
  → ((a b : X) → equivFun e (a · b) ≡ equivFun e a * equivFun e b)
  → (c d : Y) → invEq e (c * d) ≡ invEq e c · invEq e d
invEq-hom e _·_ _*_ hom c d =
  cong (invEq e) (cong₂ _*_ (sym (secEq e c)) (sym (secEq e d)) ∙ sym (hom _ _)) ∙ retEq e _

cancel-l : {A : Type} {x y : A} (γ : x ≡ y) (p : x ≡ x) → γ ∙ (sym γ ∙ p) ≡ p
cancel-l γ p = assoc γ (sym γ) p ∙ cong (_∙ p) (rCancel γ) ∙ sym (lUnit p)

------------------------------------------------------------------------
-- Fibre loops in the total space of a family of paths; their centrality

module Fibre {X Y : Type} (f : X → Y) (y₀ : Y) where

  P : X → Type
  P x = f x ≡ y₀

  T : Type
  T = Σ X P

  Fam : T → Type
  Fam t = snd t ≡ snd t

  -- the fibre loops at t
  ι : (t : T) → Fam t → t ≡ t
  ι t q i = fst t , q i

  ι-∙ : (t : T) (q q' : Fam t) → ι t (q ∙ q') ≡ ι t q ∙ ι t q'
  ι-∙ t q q' = cong-∙ (λ n → (fst t , n)) q q'

  ι-inj : isGroupoid X → (t : T) {q q' : Fam t} → ι t q ≡ ι t q' → q ≡ q'
  ι-inj gpd t {q} {q'} h = subst (λ r → PathP (λ j → B' (r j)) q q') r₀ (cong snd H)
    where
    B' : fst t ≡ fst t → Type
    B' α = PathP (λ i → P (α i)) (snd t) (snd t)
    H : Path (Σ (fst t ≡ fst t) B') (refl , q) (refl , q')
    H = cong (λ γ → (cong fst γ , cong snd γ)) h
    r₀ : cong fst H ≡ refl
    r₀ = gpd (fst t) (fst t) refl refl (cong fst H) refl

  -- conjugation by a path is transport in Fam
  conj : {t t' : T} (γ : t ≡ t') (q : Fam t) → sym γ ∙ ι t q ∙ γ ≡ ι t' (subst Fam γ q)
  conj {t} γ q = J (λ t' γ → sym γ ∙ ι t q ∙ γ ≡ ι t' (subst Fam γ q))
    (sym (lUnit _) ∙ sym (rUnit _) ∙ cong (ι t) (sym (substRefl {B = Fam} q))) γ

  -- Fam t ≃ Ω²(Y, y₀), uniformly in t
  κ : (t : T) → Fam t → Path (y₀ ≡ y₀) refl refl
  κ t q = sym (lCancel (snd t)) ∙∙ cong (sym (snd t) ∙_) q ∙∙ lCancel (snd t)

  κ≃ : (t : T) → Fam t ≃ Path (y₀ ≡ y₀) refl refl
  κ≃ t = κ t , snd (compEquiv (congEquiv (compPathlEquiv (sym (snd t)))) (cj≃ (lCancel (snd t))))

  κ-hom : (t : T) (q q' : Fam t) → κ t (q ∙ q') ≡ κ t q ∙ κ t q'
  κ-hom t q q' = cong (cj (lCancel (snd t))) (cong-∙ (sym (snd t) ∙_) q q') ∙ cj-hom _ _ _

  κ-inj : (t : T) {q q' : Fam t} → κ t q ≡ κ t q' → q ≡ q'
  κ-inj t {q} {q'} h = invEq (congEquiv (congEquiv (compPathlEquiv (sym (snd t)))))
    (dc-inj (sym (lCancel (snd t))) (lCancel (snd t)) h)

  κ-subst : {t t' : T} (γ : t ≡ t') (q : Fam t) → κ t' (subst Fam γ q) ≡ κ t q
  κ-subst {t} γ q = J (λ t' γ → κ t' (subst Fam γ q) ≡ κ t q) (cong (κ t) (substRefl {B = Fam} q)) γ

  -- **the fibre loops are central**
  central : (t : T) (γ : t ≡ t) (q : Fam t) → ι t q ∙ γ ≡ γ ∙ ι t q
  central t γ q = sym (cancel-l γ (ι t q ∙ γ)) ∙ cong (γ ∙_) (conj γ q ∙ cong (ι t) tr)
    where
    tr : subst Fam γ q ≡ q
    tr = κ-inj t (κ-subst γ q)

  -- a loop lying over refl is a fibre loop
  over-refl : (t : T) (γ : t ≡ t) → cong fst γ ≡ refl → Σ[ q ∈ Fam t ] γ ≡ ι t q
  over-refl t γ r = q , cong g (ΣPathP (r , subst-filler B' r β))
    where
    B' : fst t ≡ fst t → Type
    B' α = PathP (λ i → P (α i)) (snd t) (snd t)
    β : B' (cong fst γ)
    β = cong snd γ
    q : Fam t
    q = subst B' r β
    g : Σ (fst t ≡ fst t) B' → t ≡ t
    g (α , β) i = α i , β i

------------------------------------------------------------------------
-- The criterion

module Criterion (E A B : AbGroup ℓ-zero) (p : AbGroupHom E A) (i : AbGroupHom B E)
  (psurj : (a : fst A) → ∥ Σ[ e ∈ fst E ] fst p e ≡ a ∥₁)
  (pi0 : (b : fst B) → fst p (fst i b) ≡ AbGroupStr.0g (snd A))
  (ker : (e : fst E) → fst p e ≡ AbGroupStr.0g (snd A) → ∥ Σ[ b ∈ fst B ] fst i b ≡ e ∥₁)
  {Y : Type} (Y2 : isOfHLevel 4 Y) (y₀ : Y)
  (f : EM₁ (AbGroup→Group A) → Y) (N : (y : EM₁ (AbGroup→Group E)) → f (Bhom {E} {A} p y) ≡ y₀) where

  open Fibre f y₀
  private
    module E = AbGroupStr (snd E)
    module A = AbGroupStr (snd A)
    module B = AbGroupStr (snd B)

    isGpdT : isGroupoid T
    isGpdT = isOfHLevelΣ 3 emsquash (λ x → isOfHLevelPath' 3 Y2 _ _)

    t₀ : T
    t₀ = embase , N embase

    isSetΩ : isSet (t₀ ≡ t₀)
    isSetΩ = isGpdT t₀ t₀

    s' : EM₁ (AbGroup→Group E) → T
    s' y = Bhom {E} {A} p y , N y

    ψ' : fst E → t₀ ≡ t₀
    ψ' e = cong s' (emloop e)

    ψ'-hom : (e e' : fst E) → ψ' (e E.+ e') ≡ ψ' e ∙ ψ' e'
    ψ'-hom e e' = cong (cong s') (emloop-comp _ e e') ∙ cong-∙ s' (emloop e) (emloop e')

  -- the fibre group F, and λ on the kernel
  F : Type
  F = Fam t₀

  λB : fst B → F
  λB b = fst (over-refl t₀ (ψ' (fst i b)) (cong emloop (pi0 b) ∙ emloop-1g _))

  private
    λB-spec : (b : fst B) → ψ' (fst i b) ≡ ι t₀ (λB b)
    λB-spec b = snd (over-refl t₀ (ψ' (fst i b)) (cong emloop (pi0 b) ∙ emloop-1g _))

  λB-hom : (b b' : fst B) → λB (b B.+ b') ≡ λB b ∙ λB b'
  λB-hom b b' = ι-inj emsquash t₀
    (sym (λB-spec (b B.+ b')) ∙ cong ψ' (IsGroupHom.pres· (snd i) b b') ∙ ψ'-hom _ _
     ∙ cong₂ _∙_ (λB-spec b) (λB-spec b') ∙ sym (ι-∙ t₀ _ _))

  -- **the criterion**: if λ extends to a homomorphism E → F, f is null
  null-criterion :
    ∥ Σ[ φ ∈ (fst E → F) ] ((e e' : fst E) → φ (e E.+ e') ≡ φ e ∙ φ e')
                         × ((b : fst B) → φ (fst i b) ≡ λB b) ∥₁
    → ∥ ((x : EM₁ (AbGroup→Group A)) → f x ≡ y₀) ∥₁
  null-criterion = PT.map λ (φ , φ-hom , φ-ext) → null φ φ-hom φ-ext
    where
    module _ (φ : fst E → F) (φ-hom : (e e' : fst E) → φ (e E.+ e') ≡ φ e ∙ φ e')
             (φ-ext : (b : fst B) → φ (fst i b) ≡ λB b) where

      ψ'' : fst E → t₀ ≡ t₀
      ψ'' e = ψ' e ∙ ι t₀ (sym (φ e))

      ψ''-hom : (e e' : fst E) → ψ'' (e E.+ e') ≡ ψ'' e ∙ ψ'' e'
      ψ''-hom e e' =
          cong₂ _∙_ (ψ'-hom e e') (cong (ι t₀) (cong sym (φ-hom e e') ∙ symDistr (φ e) (φ e'))
                                   ∙ ι-∙ t₀ _ _)
        ∙ comm4 (central t₀ (ι t₀ (sym (φ e'))) (sym (φ e))) (central t₀ (ψ' e') (sym (φ e)))
        where
        comm4 : {a b x y : t₀ ≡ t₀} → x ∙ y ≡ y ∙ x → x ∙ b ≡ b ∙ x
          → (a ∙ b) ∙ (y ∙ x) ≡ (a ∙ x) ∙ (b ∙ y)
        comm4 {a} {b} {x} {y} h1 h2 =
            cong ((a ∙ b) ∙_) (sym h1) ∙ sym (assoc a b (x ∙ y))
          ∙ cong (a ∙_) (assoc b x y ∙ cong (_∙ y) (sym h2) ∙ sym (assoc x b y))
          ∙ assoc a x (b ∙ y)

      ψ''-ker : (e : fst E) → fst p e ≡ A.0g → ψ'' e ≡ refl
      ψ''-ker e r = PT.rec (isSetΩ _ _)
        (λ (b , ib) → J (λ e _ → ψ'' e ≡ refl) (lem b) ib)
        (ker e r)
        where
        lem : (b : fst B) → ψ'' (fst i b) ≡ refl
        lem b = cong₂ _∙_ (λB-spec b) (cong (ι t₀) (cong sym (φ-ext b)))
              ∙ sym (ι-∙ t₀ _ _) ∙ cong (ι t₀) (rCancel (λB b))

      ψ''-const : (e e' : fst E) → fst p e ≡ fst p e' → ψ'' e ≡ ψ'' e'
      ψ''-const e e' r =
          cong ψ'' (sym dec) ∙ ψ''-hom _ e' ∙ cong (_∙ ψ'' e') (ψ''-ker _ pd) ∙ sym (lUnit _)
        where
        d = e E.+ (E.- e')
        dec : d E.+ e' ≡ e
        dec = sym (E.+Assoc _ _ _) ∙ cong (e E.+_) (E.+InvL e') ∙ E.+IdR e
        pd : fst p d ≡ A.0g
        pd = IsGroupHom.pres· (snd p) e (E.- e')
           ∙ cong₂ A._+_ r (IsGroupHom.presinv (snd p) e') ∙ A.+InvR _

      ψ : fst A → t₀ ≡ t₀
      ψ a = SetElim.rec→Set isSetΩ (λ (e , _) → ψ'' e)
        (λ (e , r) (e' , r') → ψ''-const e e' (r ∙ sym r')) (psurj a)

      ψ-spec : (a : fst A) (e : fst E) → fst p e ≡ a → ψ a ≡ ψ'' e
      ψ-spec a e r = PT.elim {P = λ t → SetElim.rec→Set isSetΩ (λ (e , _) → ψ'' e)
                                         (λ (e , r) (e' , r') → ψ''-const e e' (r ∙ sym r')) t ≡ ψ'' e}
        (λ _ → isSetΩ _ _) (λ (e₁ , r₁) → ψ''-const e₁ e (r₁ ∙ sym r)) (psurj a)

      ψ-hom : (a a' : fst A) → ψ (a A.+ a') ≡ ψ a ∙ ψ a'
      ψ-hom a a' = PT.rec2 (isSetΩ _ _)
        (λ (e , r) (e' , r') → ψ-spec _ (e E.+ e') (IsGroupHom.pres· (snd p) e e' ∙ cong₂ A._+_ r r')
                             ∙ ψ''-hom e e' ∙ cong₂ _∙_ (sym (ψ-spec a e r)) (sym (ψ-spec a' e' r')))
        (psurj a) (psurj a')

      ψ-lift : (a : fst A) → cong fst (ψ a) ≡ emloop a
      ψ-lift a = PT.rec (emsquash _ _ _ _)
        (λ (e , r) → cong (cong fst) (ψ-spec a e r)
                   ∙ cong-∙ fst (ψ' e) (ι t₀ (sym (φ e))) ∙ sym (rUnit _) ∙ cong emloop r)
        (psurj a)

      s : EM₁ (AbGroup→Group A) → T
      s = EM₁.rec' (AbGroup→Group A) isGpdT t₀ ψ ψ-hom

      sect : (x : EM₁ (AbGroup→Group A)) → fst (s x) ≡ x
      sect = EM₁.elimSet (AbGroup→Group A) (λ x → emsquash _ _) refl
        (λ a i j → ψ-lift a j i)

      null : (x : EM₁ (AbGroup→Group A)) → f x ≡ y₀
      null x = subst P (sect x) (snd (s x))
