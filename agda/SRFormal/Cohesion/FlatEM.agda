{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  ♭ and deloopings (Stage 16; card 118). [My] = Myers, arXiv:2106.15390v2; [Sh] = Shulman,
  arXiv:1509.07584v3.

  • ♭ of a crisp equivalence; con≡ respects crisp paths, composition, and crisp maps.
  • ♭ of a crisp abelian group is an abelian group (`♭Ab`).
  • [My] Lemma 2.1.4: "♭BG deloops ♭G". For a crisp abelian group A, K(♭A, 1) ≃ ♭K(A, 1)
    (`♭EM₁`), naturally in crisp homomorphisms (`♭EM₁-nat`). The proof checks it on loops
    ([Sh] Thm 6.1) and uses card 95's `connected-ΩEquiv→Equiv`.
  • ♭ of a projection with ♭-contractible fibre over a connected base is an equivalence
    (`♭fst-equiv`, from [My] Lemma 2.1.1, `flat-fib`).
-}

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash ; emloop-comp)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn ; connected-ΩEquiv→Equiv)

module SRFormal.Cohesion.FlatEM
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  where

open import SRFormal.Cohesion.FlatPath J♭crisp using (flat-path ; con≡ ; con≡-refl ; decode ; encode)
open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (♭-Conn)
open import SRFormal.Cohesion.FlatFib J♭crisp ♭crisp using (flat-fib)

------------------------------------------------------------------------
-- con≡ and ♭-map

-- con≡ respects crisp paths between crisp paths
con≡-cong : {@♭ A : Type} {@♭ u v : A} {@♭ p q : u ≡ v} (@♭ h : p ≡ q) → con≡ p ≡ con≡ q
con≡-cong {p = p} {q} h = fst (J♭crisp (λ p q _ → con≡ p ≡ con≡ q) (λ _ → refl)) p q h

-- con≡ respects composition
con≡-∙ : {@♭ A : Type} {@♭ x y z : A} (@♭ p : x ≡ y) (@♭ q : y ≡ z) → con≡ (p ∙ q) ≡ con≡ p ∙ con≡ q
con≡-∙ {x = x} p q =
  fst (J♭crisp (λ y z q → (@♭ p : x ≡ y) → con≡ (p ∙ q) ≡ con≡ p ∙ con≡ q)
    (λ y p → con≡-cong (sym (rUnit p)) ∙ rUnit (con≡ p) ∙ cong (con≡ p ∙_) (sym (con≡-refl y))))
    _ _ q p

-- con≡ is natural in crisp maps
con≡-map : {@♭ A B : Type} (@♭ f : A → B) {@♭ x y : A} (@♭ p : x ≡ y)
  → cong (♭-map f) (con≡ p) ≡ con≡ (cong f p)
con≡-map f p =
  fst (J♭crisp (λ x y p → cong (♭-map f) (con≡ p) ≡ con≡ (cong f p))
    (λ x → cong (cong (♭-map f)) (con≡-refl x) ∙ sym (con≡-refl (f x)))) _ _ p

-- ♭ of a crisp equivalence
♭-equiv : {@♭ A B : Type} (@♭ e : A ≃ B) → ♭ A ≃ ♭ B
♭-equiv e = isoToEquiv (iso (♭-map (equivFun e)) (♭-map (invEq e))
  (♭-ind _ (λ b → con≡ (secEq e b)))
  (♭-ind _ (λ a → con≡ (retEq e a))))

------------------------------------------------------------------------
-- ♭ preserves h-levels 1–3

♭-isProp : {@♭ A : Type} (@♭ pA : isProp A) → isProp (♭ A)
♭-isProp pA = ♭-ind (λ u → (v : ♭ _) → u ≡ v) (λ a → ♭-ind (λ v → con a ≡ v) (λ b → con≡ (pA a b)))

♭-isSet : {@♭ A : Type} (@♭ sA : isSet A) → isSet (♭ A)
♭-isSet sA = ♭-ind (λ u → (v : ♭ _) → isProp (u ≡ v))
  (λ a → ♭-ind (λ v → isProp (con a ≡ v))
    (λ b → isOfHLevelRespectEquiv 1 (invEquiv (isoToEquiv (flat-path a b))) (♭-isProp (sA a b))))

♭-isGroupoid : {@♭ A : Type} (@♭ gA : isGroupoid A) → isGroupoid (♭ A)
♭-isGroupoid gA = ♭-ind (λ u → (v : ♭ _) → isSet (u ≡ v))
  (λ a → ♭-ind (λ v → isSet (con a ≡ v))
    (λ b → isOfHLevelRespectEquiv 2 (invEquiv (isoToEquiv (flat-path a b))) (♭-isSet (gA a b))))

------------------------------------------------------------------------
-- ♭ of a crisp abelian group

module _ (@♭ A : AbGroup ℓ-zero) where
  private
    module A = AbGroupStr (snd A)
    C = fst A

    _+♭_ : ♭ C → ♭ C → ♭ C
    _+♭_ = ♭-ind (λ _ → ♭ C → ♭ C) (λ a → ♭-ind (λ _ → ♭ C) (λ b → con (a A.+ b)))

  ♭Ab : AbGroup ℓ-zero
  ♭Ab = makeAbGroup {G = ♭ C} (con A.0g) _+♭_ (♭-map (λ x → A.- x)) (♭-isSet A.is-set)
    (♭-ind _ λ a → ♭-ind _ λ b → ♭-ind _ λ c → con≡ (A.+Assoc a b c))
    (♭-ind _ λ a → con≡ (A.+IdR a))
    (♭-ind _ λ a → con≡ (A.+InvR a))
    (♭-ind _ λ a → ♭-ind _ λ b → con≡ (A.+Comm a b))

-- ♭ of a crisp homomorphism, and the counit, are homomorphisms
module _ {@♭ A B : AbGroup ℓ-zero} where

  ♭Hom : (@♭ f : AbGroupHom A B) → AbGroupHom (♭Ab A) (♭Ab B)
  ♭Hom f = ♭-map (fst f) , makeIsGroupHom
    (♭-ind _ λ a → ♭-ind _ λ b → con≡ (IsGroupHom.pres· (snd f) a b))

εHom : {@♭ A : AbGroup ℓ-zero} → AbGroupHom (♭Ab A) A
εHom = ε , makeIsGroupHom (♭-ind _ λ a → ♭-ind _ λ b → refl)

------------------------------------------------------------------------
-- [My] Lemma 2.1.4: K(♭A, 1) ≃ ♭K(A, 1)

module _ (@♭ A : AbGroup ℓ-zero) where
  private
    G = AbGroup→Group A
    ♭G = AbGroup→Group (♭Ab A)

    -- the loops: con a ↦ (emloop a)^{=♭}
    φ : ♭ (fst A) → Path (♭ (EM₁ G)) (con embase) (con embase)
    φ = ♭-ind _ (λ a → con≡ (emloop a))

    φ-hom : (x y : ♭ (fst A)) → φ (GroupStr._·_ (snd ♭G) x y) ≡ φ x ∙ φ y
    φ-hom = ♭-ind _ λ a → ♭-ind _ λ b →
      con≡-cong (emloop-comp G a b) ∙ con≡-∙ (emloop a) (emloop b)

    -- φ is decode after ♭ emloop, an equivalence
    φ≡ : (x : ♭ (fst A)) → φ x ≡ decode embase (con embase) (♭-map emloop x)
    φ≡ = ♭-ind _ λ a → refl

    φ-isEquiv : isEquiv φ
    φ-isEquiv = subst isEquiv (sym (funExt φ≡))
      (snd (compEquiv (♭-equiv (invEquiv (isoToEquiv (ΩEM₁Iso G))))
                      (invEquiv (isoToEquiv (flat-path embase embase)))))

  ♭EM₁-map : EM₁ ♭G → ♭ (EM₁ G)
  ♭EM₁-map = EM₁.rec' ♭G (♭-isGroupoid emsquash) (con embase) φ φ-hom

  private
    cong-map : (p : Path (EM₁ ♭G) embase embase) → cong ♭EM₁-map p ≡ φ (Iso.fun (ΩEM₁Iso ♭G) p)
    cong-map p = cong (cong ♭EM₁-map) (sym (Iso.leftInv (ΩEM₁Iso ♭G) p))

    map-Ω : isEquiv {A = Path (EM₁ ♭G) embase embase} (cong ♭EM₁-map)
    map-Ω = subst isEquiv (sym (funExt cong-map))
      (snd (compEquiv (isoToEquiv (ΩEM₁Iso ♭G)) (φ , φ-isEquiv)))

  -- (opaque: only that it is an equivalence is used)
  opaque
    ♭EM₁-isEquiv : isEquiv ♭EM₁-map
    ♭EM₁-isEquiv = connected-ΩEquiv→Equiv ♭EM₁-map embase
      (isConnected→Conn 0 (isConnectedEM₁ ♭G)) (♭-Conn (isConnected→Conn 0 (isConnectedEM₁ G))) map-Ω

  -- **[My] Lemma 2.1.4**
  ♭EM₁ : EM₁ ♭G ≃ ♭ (EM₁ G)
  ♭EM₁ = ♭EM₁-map , ♭EM₁-isEquiv

-- the delooping of a homomorphism, as in U1Fibre's Bπ
Bhom : {A B : AbGroup ℓ-zero} → AbGroupHom A B → EM₁ (AbGroup→Group A) → EM₁ (AbGroup→Group B)
Bhom {A} {B} f = EM₁.rec' (AbGroup→Group A) emsquash embase (λ a → emloop (fst f a))
  (λ a b → cong emloop (IsGroupHom.pres· (snd f) a b) ∙ emloop-comp _ (fst f a) (fst f b))

-- **naturality** of ♭EM₁ in crisp homomorphisms
♭EM₁-nat : {@♭ A B : AbGroup ℓ-zero} (@♭ f : AbGroupHom A B) (x : EM₁ (AbGroup→Group (♭Ab A)))
  → ♭-map (Bhom {A} {B} f) (♭EM₁-map A x) ≡ ♭EM₁-map B (Bhom {♭Ab A} {♭Ab B} (♭Hom f) x)
♭EM₁-nat {A} {B} f = EM₁.elimSet (AbGroup→Group (♭Ab A)) {B = Mot} (λ _ → ♭-isGroupoid emsquash _ _) refl
  (♭-ind (λ g → PathP (λ i → Mot (emloop g i)) refl refl) λ a → λ i j → sq a j i)
  where
  Mot : EM₁ (AbGroup→Group (♭Ab A)) → Type
  Mot x = ♭-map (Bhom {A} {B} f) (♭EM₁-map A x) ≡ ♭EM₁-map B (Bhom {♭Ab A} {♭Ab B} (♭Hom f) x)
  sq : (@♭ a : fst A) → cong (♭-map (Bhom {A} {B} f)) (con≡ (emloop a)) ≡ con≡ (emloop (fst f a))
  sq a = con≡-map (Bhom {A} {B} f) (emloop a)

------------------------------------------------------------------------
-- ♭ of a projection with ♭-contractible fibre over a crisp connected base

module _ {@♭ A : Type} (@♭ a₀ : A) (@♭ cA : Conn A) (@♭ P : A → Type)
         (@♭ hP : isContr (♭ (P a₀))) where

  private
    fib₀ : isContr (fiber (♭-map (fst {B = P})) (con a₀))
    fib₀ = isOfHLevelRespectEquiv 0
      (compEquiv (♭-equiv (invEquiv (fiberFst' a₀))) (flat-fib fst a₀)) hP
      where
      fiberFst' : (a : A) → fiber (fst {B = P}) a ≃ P a
      fiberFst' a = isoToEquiv (iso (λ ((a' , q) , p) → subst P p q) (λ q → (a , q) , refl)
        (λ q → substRefl {B = P} q)
        (λ ((a' , q) , p) i → ((p (~ i)) , subst-filler P p q (~ i)) , λ j → p (~ i ∨ j)))

  opaque
    ♭fst-equiv : isEquiv (♭-map (fst {B = P}))
    equiv-proof ♭fst-equiv z =
      PT.rec isPropIsContr (λ q → subst (λ z → isContr (fiber (♭-map fst) z)) (sym q) fib₀)
        (♭-Conn cA z (con a₀))
