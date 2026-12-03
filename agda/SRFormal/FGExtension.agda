{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Extensions along finitely generated quotients, by explicit division (card 172).

  Let B ↪ E ↠ A be a short exact sequence of abelian groups and F an abelian group with division
  by every positive integer (`Div F`, explicit; `MDiv F`, mere: an n-th part merely exists, as in
  a quotient of a divisible group, card 197). If A is finitely generated, given as a finite
  direct sum of cyclic groups (`FinCyc A`), every homomorphism λ : B → F extends along B ↪ E
  (`fincyc-extends`). This is the finitely generated case of Baer's theorem, and it uses no choice:
  • `cyclic-extends`: A cyclic with generator g of order n (n = 0: infinite cyclic). Lift g to
    ẽ ∈ E (a mere lift is enough, the conclusion being a proposition); n·ẽ lies in B; divide its
    image under λ by n in F to get γ, and set φ(i b + c·ẽ) = λ b + c·γ. This is well defined
    because c is determined modulo n and n·γ = λ(n·ẽ);
  • `prod-extends`: for A₁ ⊕ A₂, extend first along B ↪ p⁻¹(A₁ ⊕ 0) and then along
    p⁻¹(A₁ ⊕ 0) ↪ E;
  • `iso-extends`: invariance under isomorphism of the quotient.
  `ℚ-div`: ℚ has explicit division, y = [1/n]·x.
  `fincyc-splits` (card 197): with F = B and λ = id, the extension is a retraction, so the
  sequence splits: E ↠ A has a homomorphic section.

  A finite direct sum of cyclic groups is what "finitely generated" means constructively: the
  structure theorem gives this form classically, and at the levels of the series the groups come
  in it.
-}
module SRFormal.FGExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.NatPlusOne using (ℕ₊₁ ; 1+_)
open import Cubical.Data.Int as Int using (ℤ ; pos ; negsuc) renaming (_+_ to _+ℤ_ ; _·_ to _·ℤ_)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom ; invGroupIso ; GroupIso→GroupHom ; compGroupHom ; idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_ ; homPresℤ· ; distrℤ· ; rUnitℤ· ; ℤ·≡· ; rUnitℤ·ℤ)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom ; module AbGroupTheory ; subtrGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Rationals using (ℚCommRing)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.PropositionalTruncation.Properties using (module SetElim)
open import Cubical.HITs.SetQuotients using (eq/)
import Cubical.Data.Rationals.MoreRationals.QuoQ as Q
import Cubical.Data.Int.MoreInts.QuoInt as QI

------------------------------------------------------------------------
-- ℤ-multiples in an abelian group

infixr 30 _⋆⟨_⟩_
_⋆⟨_⟩_ : ℤ → (G : AbGroup ℓ-zero) → fst G → fst G
c ⋆⟨ G ⟩ x = c ℤ[ AbGroup→Group G ]· x

module ⋆L (G : AbGroup ℓ-zero) where
  open AbGroupStr (snd G)

  ⋆-+ : (c d : ℤ) (x : fst G) → (c +ℤ d) ⋆⟨ G ⟩ x ≡ (c ⋆⟨ G ⟩ x) + (d ⋆⟨ G ⟩ x)
  ⋆-+ c d x = distrℤ· (AbGroup→Group G) x c d

  ⋆-hom : (c : ℤ) (x y : fst G) → c ⋆⟨ G ⟩ (x + y) ≡ (c ⋆⟨ G ⟩ x) + (c ⋆⟨ G ⟩ y)
  ⋆-hom c = ℤ·isHom c G

  ⋆-assoc : (c d : ℤ) (x : fst G) → (c ·ℤ d) ⋆⟨ G ⟩ x ≡ c ⋆⟨ G ⟩ (d ⋆⟨ G ⟩ x)
  ⋆-assoc c d x = cong (_⋆⟨ G ⟩ x) (ℤ·≡· c d) ∙ homPresℤ· hx d c
    where
    hx : GroupHom ℤGroup (AbGroup→Group G)
    hx = (λ k → k ⋆⟨ G ⟩ x) , makeIsGroupHom (λ a b → ⋆-+ a b x)

  cancelR : {x y z : fst G} → x + z ≡ y + z → x ≡ y
  cancelR {x} {y} {z} r =
      sym (+IdR x) ∙ cong (x +_) (sym (+InvR z)) ∙ +Assoc x z (- z)
    ∙ cong (_+ (- z)) r
    ∙ sym (+Assoc y z (- z)) ∙ cong (y +_) (+InvR z) ∙ +IdR y

  subAdd : (x y : fst G) → (x + (- y)) + y ≡ x
  subAdd x y = sym (+Assoc x (- y) y) ∙ cong (x +_) (+InvL y) ∙ +IdR x

------------------------------------------------------------------------
-- Short exact sequences, division, cyclic groups

record SES (B E A : AbGroup ℓ-zero) : Type where
  field
    i : AbGroupHom B E
    p : AbGroupHom E A
    psurj : (a : fst A) → ∥ Σ[ e ∈ fst E ] fst p e ≡ a ∥₁
    pi0 : (b : fst B) → fst p (fst i b) ≡ AbGroupStr.0g (snd A)
    ker : (e : fst E) → fst p e ≡ AbGroupStr.0g (snd A) → ∥ Σ[ b ∈ fst B ] fst i b ≡ e ∥₁
    iinj : (b b' : fst B) → fst i b ≡ fst i b' → b ≡ b'

-- explicit division by every positive integer
Div : AbGroup ℓ-zero → Type
Div F = (m : ℕ) (x : fst F) → Σ[ y ∈ fst F ] pos (suc m) ⋆⟨ F ⟩ y ≡ x

-- mere division: an (m+1)-th part merely exists (division in a quotient of a divisible group)
MDiv : AbGroup ℓ-zero → Type
MDiv F = (m : ℕ) (x : fst F) → ∥ Σ[ y ∈ fst F ] pos (suc m) ⋆⟨ F ⟩ y ≡ x ∥₁

Div→MDiv : {F : AbGroup ℓ-zero} → Div F → MDiv F
Div→MDiv div m x = ∣ div m x ∣₁

-- a cyclic group: a generator g of order n (n = 0: infinite cyclic)
record Cyclic (A : AbGroup ℓ-zero) : Type where
  field
    gen : fst A
    ord : ℕ
    span : (a : fst A) → ∥ Σ[ c ∈ ℤ ] c ⋆⟨ A ⟩ gen ≡ a ∥₁
    ord-gen : pos ord ⋆⟨ A ⟩ gen ≡ AbGroupStr.0g (snd A)
    rel : (c c' : ℤ) → c ⋆⟨ A ⟩ gen ≡ c' ⋆⟨ A ⟩ gen → ∥ Σ[ d ∈ ℤ ] c ≡ (d ·ℤ pos ord) +ℤ c' ∥₁

-- the extension property along every short exact sequence with quotient A
Extends : AbGroup ℓ-zero → Type₁
Extends A = (F : AbGroup ℓ-zero) → MDiv F → (B E : AbGroup ℓ-zero) → (S : SES B E A)
  → (λ' : AbGroupHom B F)
  → ∥ Σ[ φ ∈ AbGroupHom E F ] ((b : fst B) → fst φ (fst (SES.i S) b) ≡ fst λ' b) ∥₁

------------------------------------------------------------------------
-- The cyclic case

module CyclicExt {A : AbGroup ℓ-zero} (C : Cyclic A) (F : AbGroup ℓ-zero) (div : MDiv F)
  (B E : AbGroup ℓ-zero) (S : SES B E A) (λ' : AbGroupHom B F) where
  open Cyclic C
  open SES S
  private
    module A = AbGroupStr (snd A)
    module B = AbGroupStr (snd B)
    module E = AbGroupStr (snd E)
    module F = AbGroupStr (snd F)
    module EL = ⋆L E
    module FL = ⋆L F

  fibProp : (e : fst E) → isProp (Σ[ b ∈ fst B ] fst i b ≡ e)
  fibProp e (b , r) (b' , r') = Σ≡Prop (λ _ → E.is-set _ _) (iinj b b' (r ∙ sym r'))

  kerB : (e : fst E) → fst p e ≡ A.0g → Σ[ b ∈ fst B ] fst i b ≡ e
  kerB e r = PT.rec (fibProp e) (λ x → x) (ker e r)

  module LiftE (ẽ : fst E) (pẽ : fst p ẽ ≡ gen) where

    pc : (c : ℤ) → fst p (c ⋆⟨ E ⟩ ẽ) ≡ c ⋆⟨ A ⟩ gen
    pc c = homPresℤ· p ẽ c ∙ cong (c ⋆⟨ A ⟩_) pẽ

    b₀ : fst B
    b₀ = fst (kerB (pos ord ⋆⟨ E ⟩ ẽ) (pc (pos ord) ∙ ord-gen))

    ib₀ : fst i b₀ ≡ pos ord ⋆⟨ E ⟩ ẽ
    ib₀ = snd (kerB (pos ord ⋆⟨ E ⟩ ẽ) (pc (pos ord) ∙ ord-gen))

    -- the division: γ with n·γ = λ(n·ẽ) (merely; explicit when F has `Div`)
    mkγ : (n : ℕ) (b : fst B) → fst i b ≡ pos n ⋆⟨ E ⟩ ẽ → ∥ Σ[ γ ∈ fst F ] pos n ⋆⟨ F ⟩ γ ≡ fst λ' b ∥₁
    mkγ zero b r = ∣ F.0g , sym (cong (fst λ') (iinj b B.0g (r ∙ sym (IsGroupHom.pres1 (snd i))))
                               ∙ IsGroupHom.pres1 (snd λ')) ∣₁
    mkγ (suc m) b r = div m (fst λ' b)

    mγ : ∥ Σ[ γ ∈ fst F ] pos ord ⋆⟨ F ⟩ γ ≡ fst λ' b₀ ∥₁
    mγ = mkγ ord b₀ ib₀

    module WithΓ (γ : fst F) (γ-spec : pos ord ⋆⟨ F ⟩ γ ≡ fst λ' b₀) where

      -- decompositions e = i b + c·ẽ
      Dec : fst E → Type
      Dec e = Σ[ bc ∈ fst B × ℤ ] fst i (fst bc) E.+ (snd bc ⋆⟨ E ⟩ ẽ) ≡ e

      val : {e : fst E} → Dec e → fst F
      val ((b , c) , _) = fst λ' b F.+ (c ⋆⟨ F ⟩ γ)

      dec-p : {e : fst E} (D : Dec e) → snd (fst D) ⋆⟨ A ⟩ gen ≡ fst p e
      dec-p ((b , c) , r) =
          sym (A.+IdL _) ∙ cong₂ A._+_ (sym (pi0 b)) (sym (pc c))
        ∙ sym (IsGroupHom.pres· (snd p) _ _) ∙ cong (fst p) r

      val-const : {e : fst E} (D D' : Dec e) → val D ≡ val D'
      val-const D@((b , c) , r) D'@((b' , c') , r') =
        PT.rec (F.is-set _ _) go (rel c c' (dec-p D ∙ sym (dec-p D')))
        where
        go : Σ[ d ∈ ℤ ] c ≡ (d ·ℤ pos ord) +ℤ c' → val D ≡ val D'
        go (d , q) = sym step
          where
          cẽ : c ⋆⟨ E ⟩ ẽ ≡ fst i (d ⋆⟨ B ⟩ b₀) E.+ (c' ⋆⟨ E ⟩ ẽ)
          cẽ = cong (_⋆⟨ E ⟩ ẽ) q ∙ EL.⋆-+ _ c' ẽ
             ∙ cong (E._+ (c' ⋆⟨ E ⟩ ẽ)) (EL.⋆-assoc d (pos ord) ẽ ∙ cong (d ⋆⟨ E ⟩_) (sym ib₀)
                                         ∙ sym (homPresℤ· i b₀ d))

          bb : b B.+ (d ⋆⟨ B ⟩ b₀) ≡ b'
          bb = iinj _ _ (IsGroupHom.pres· (snd i) _ _
                 ∙ EL.cancelR (sym (E.+Assoc _ _ _) ∙ cong (fst i b E.+_) (sym cẽ) ∙ r ∙ sym r'))

          step : val D' ≡ val D
          step = cong (λ x → fst λ' x F.+ (c' ⋆⟨ F ⟩ γ)) (sym bb)
               ∙ cong (F._+ (c' ⋆⟨ F ⟩ γ))
                   (IsGroupHom.pres· (snd λ') _ _
                    ∙ cong (fst λ' b F.+_) (homPresℤ· λ' b₀ d ∙ cong (d ⋆⟨ F ⟩_) (sym γ-spec)
                                            ∙ sym (FL.⋆-assoc d (pos ord) γ)))
               ∙ sym (F.+Assoc _ _ _)
               ∙ cong (fst λ' b F.+_) (sym (FL.⋆-+ _ c' γ) ∙ cong (_⋆⟨ F ⟩ γ) (sym q))

      dec-exists : (e : fst E) → ∥ Dec e ∥₁
      dec-exists e = PT.map mk (span (fst p e))
        where
        mk : Σ[ c ∈ ℤ ] c ⋆⟨ A ⟩ gen ≡ fst p e → Dec e
        mk (c , r) = (fst kb , c) , cong (E._+ (c ⋆⟨ E ⟩ ẽ)) (snd kb) ∙ EL.subAdd e _
          where
          pk : fst p (e E.+ (E.- (c ⋆⟨ E ⟩ ẽ))) ≡ A.0g
          pk = IsGroupHom.pres· (snd p) _ _
             ∙ cong (fst p e A.+_) (IsGroupHom.presinv (snd p) _ ∙ cong A.-_ (pc c ∙ r))
             ∙ A.+InvR _
          kb = kerB _ pk

      φ₀ : fst E → fst F
      φ₀ e = SetElim.rec→Set F.is-set val val-const (dec-exists e)

      φ-spec : (e : fst E) (D : Dec e) → φ₀ e ≡ val D
      φ-spec e D = PT.elim {P = λ t → SetElim.rec→Set F.is-set val val-const t ≡ val D}
        (λ _ → F.is-set _ _) (λ D' → val-const D' D) (dec-exists e)

      φ-hom : (e e' : fst E) → φ₀ (e E.+ e') ≡ φ₀ e F.+ φ₀ e'
      φ-hom e e' = PT.rec2 (F.is-set _ _) go (dec-exists e) (dec-exists e')
        where
        go : Dec e → Dec e' → φ₀ (e E.+ e') ≡ φ₀ e F.+ φ₀ e'
        go D@((b , c) , r) D'@((b' , c') , r') =
            φ-spec _ ((b B.+ b' , c +ℤ c') ,
                      cong₂ E._+_ (IsGroupHom.pres· (snd i) b b') (EL.⋆-+ c c' ẽ)
                      ∙ AbGroupTheory.comm-4 E _ _ _ _ ∙ cong₂ E._+_ r r')
          ∙ cong₂ F._+_ (IsGroupHom.pres· (snd λ') b b') (FL.⋆-+ c c' γ)
          ∙ AbGroupTheory.comm-4 F _ _ _ _
          ∙ cong₂ F._+_ (sym (φ-spec e D)) (sym (φ-spec e' D'))

      φ-ext : (b : fst B) → φ₀ (fst i b) ≡ fst λ' b
      φ-ext b = φ-spec (fst i b) ((b , pos 0) , E.+IdR _) ∙ F.+IdR _

  cyclic-ext : ∥ Σ[ φ ∈ AbGroupHom E F ] ((b : fst B) → fst φ (fst i b) ≡ fst λ' b) ∥₁
  cyclic-ext = PT.rec squash₁
    (λ (ẽ , pẽ) → PT.map (λ (γ , γ-spec) → let open LiftE.WithΓ ẽ pẽ γ γ-spec
                                            in (φ₀ , makeIsGroupHom φ-hom) , φ-ext)
                         (LiftE.mγ ẽ pẽ))
    (psurj gen)

cyclic-extends : {A : AbGroup ℓ-zero} → Cyclic A → Extends A
cyclic-extends C F div B E S λ' = CyclicExt.cyclic-ext C F div B E S λ'

------------------------------------------------------------------------
-- Direct sums

module ProdExt {A₁ A₂ : AbGroup ℓ-zero} (X₁ : Extends A₁) (X₂ : Extends A₂)
  (F : AbGroup ℓ-zero) (div : MDiv F) (B E : AbGroup ℓ-zero) (S : SES B E (dirProdAb A₁ A₂))
  (λ' : AbGroupHom B F) where
  open SES S
  private
    module A₁ = AbGroupStr (snd A₁)
    module A₂ = AbGroupStr (snd A₂)
    module E = AbGroupStr (snd E)

    sp : {e : fst E} → isProp (snd (fst p e) ≡ A₂.0g)
    sp = A₂.is-set _ _

  -- E₁ = p⁻¹(A₁ ⊕ 0)
  E₁ : AbGroup ℓ-zero
  E₁ = makeAbGroup {G = Σ[ e ∈ fst E ] snd (fst p e) ≡ A₂.0g}
    (E.0g , cong snd (IsGroupHom.pres1 (snd p)))
    (λ (e , s) (e' , s') → e E.+ e' , cong snd (IsGroupHom.pres· (snd p) e e') ∙ cong₂ A₂._+_ s s' ∙ A₂.+IdR _)
    (λ (e , s) → E.- e , cong snd (IsGroupHom.presinv (snd p) e) ∙ cong A₂.-_ s
                        ∙ GroupTheory.inv1g (AbGroup→Group A₂))
    (isSetΣ E.is-set (λ _ → isProp→isSet sp))
    (λ x y z → Σ≡Prop (λ _ → sp) (E.+Assoc _ _ _))
    (λ x → Σ≡Prop (λ _ → sp) (E.+IdR _))
    (λ x → Σ≡Prop (λ _ → sp) (E.+InvR _))
    (λ x y → Σ≡Prop (λ _ → sp) (E.+Comm _ _))

  S₁ : SES B E₁ A₁
  SES.i S₁ = (λ b → fst i b , cong snd (pi0 b)) ,
             makeIsGroupHom (λ b b' → Σ≡Prop (λ _ → sp) (IsGroupHom.pres· (snd i) b b'))
  SES.p S₁ = (λ x → fst (fst p (fst x))) ,
             makeIsGroupHom (λ x y → cong fst (IsGroupHom.pres· (snd p) (fst x) (fst y)))
  SES.psurj S₁ a = PT.map (λ (e , r) → (e , cong snd r) , cong fst r) (psurj (a , A₂.0g))
  SES.pi0 S₁ b = cong fst (pi0 b)
  SES.ker S₁ (e , s) r = PT.map (λ (b , ib) → b , Σ≡Prop (λ _ → sp) ib) (ker e (ΣPathP (r , s)))
  SES.iinj S₁ b b' r = iinj b b' (cong fst r)

  S₂ : SES E₁ E A₂
  SES.i S₂ = fst , makeIsGroupHom (λ _ _ → refl)
  SES.p S₂ = (λ e → snd (fst p e)) , makeIsGroupHom (λ x y → cong snd (IsGroupHom.pres· (snd p) x y))
  SES.psurj S₂ a = PT.map (λ (e , r) → e , cong snd r) (psurj (A₁.0g , a))
  SES.pi0 S₂ (e , s) = s
  SES.ker S₂ e r = ∣ (e , r) , refl ∣₁
  SES.iinj S₂ x y r = Σ≡Prop (λ _ → sp) r

  prod-ext : ∥ Σ[ φ ∈ AbGroupHom E F ] ((b : fst B) → fst φ (fst i b) ≡ fst λ' b) ∥₁
  prod-ext = PT.rec squash₁
    (λ (φ₁ , φ₁-ext) → PT.map (λ (φ , φ-ext) → φ , λ b → φ-ext (fst (SES.i S₁) b) ∙ φ₁-ext b)
                              (X₂ F div E₁ E S₂ φ₁))
    (X₁ F div B E₁ S₁ λ')

prod-extends : {A₁ A₂ : AbGroup ℓ-zero} → Extends A₁ → Extends A₂ → Extends (dirProdAb A₁ A₂)
prod-extends X₁ X₂ F div B E S λ' = ProdExt.prod-ext X₁ X₂ F div B E S λ'

-- invariance under isomorphism of the quotient
iso-extends : {A A' : AbGroup ℓ-zero} → AbGroupIso A A' → Extends A → Extends A'
iso-extends {A} {A'} e X F div B E S λ' = X F div B E S' λ'
  where
  open SES S
  module A = AbGroupStr (snd A)
  module A' = AbGroupStr (snd A')
  fun = Iso.fun (fst e)
  inv = Iso.inv (fst e)
  inv-hom : AbGroupHom A' A
  inv-hom = GroupIso→GroupHom (invGroupIso e)
  S' : SES B E A
  SES.i S' = i
  SES.p S' = compGroupHom p inv-hom
  SES.psurj S' a = PT.map (λ (x , r) → x , cong inv r ∙ Iso.leftInv (fst e) a) (psurj (fun a))
  SES.pi0 S' b = cong inv (pi0 b) ∙ IsGroupHom.pres1 (snd inv-hom)
  SES.ker S' x r = ker x (sym (Iso.rightInv (fst e) (fst p x)) ∙ cong fun r ∙ IsGroupHom.pres1 (snd e))
  SES.iinj S' = iinj

------------------------------------------------------------------------
-- Finite direct sums of cyclic groups

data FinCyc : AbGroup ℓ-zero → Type₁ where
  cyc  : {A : AbGroup ℓ-zero} → Cyclic A → FinCyc A
  prod : {A A' : AbGroup ℓ-zero} → FinCyc A → FinCyc A' → FinCyc (dirProdAb A A')
  iso  : {A A' : AbGroup ℓ-zero} → AbGroupIso A A' → FinCyc A → FinCyc A'

-- **the finitely generated case of Baer's theorem, by explicit division**
fincyc-extends : {A : AbGroup ℓ-zero} → FinCyc A → Extends A
fincyc-extends (cyc C) = cyclic-extends C
fincyc-extends (prod X Y) = prod-extends (fincyc-extends X) (fincyc-extends Y)
fincyc-extends (iso e X) = iso-extends e (fincyc-extends X)

------------------------------------------------------------------------
-- Splitting (card 197): with F = B and λ = id the extension is a retraction r, and
-- t = id − i∘r descends to a homomorphic section of E ↠ A

module Split {A B E : AbGroup ℓ-zero} (S : SES B E A) (r : AbGroupHom E B)
  (r-ret : (b : fst B) → fst r (fst (SES.i S) b) ≡ b) where
  open SES S
  private
    module A = AbGroupStr (snd A)
    module E = AbGroupStr (snd E)

  t : AbGroupHom E E
  t = subtrGroupHom E E idGroupHom (compGroupHom r i)

  t-i : (b : fst B) → fst t (fst i b) ≡ E.0g
  t-i b = cong (λ x → fst i b E.+ (E.- fst i x)) (r-ret b) ∙ E.+InvR _

  p-t : (e : fst E) → fst p (fst t e) ≡ fst p e
  p-t e = IsGroupHom.pres· (snd p) _ _
        ∙ cong (fst p e A.+_) (IsGroupHom.presinv (snd p) _ ∙ cong A.-_ (pi0 (fst r e))
                                ∙ GroupTheory.inv1g (AbGroup→Group A))
        ∙ A.+IdR _

  t-const : (e e' : fst E) → fst p e ≡ fst p e' → fst t e ≡ fst t e'
  t-const e e' q = PT.rec (E.is-set _ _) go (ker (e E.+ (E.- e')) pk)
    where
    pk : fst p (e E.+ (E.- e')) ≡ A.0g
    pk = IsGroupHom.pres· (snd p) _ _ ∙ cong (fst p e A.+_) (IsGroupHom.presinv (snd p) e')
       ∙ cong (λ x → x A.+ (A.- fst p e')) q ∙ A.+InvR _
    go : Σ[ k ∈ fst B ] fst i k ≡ e E.+ (E.- e') → fst t e ≡ fst t e'
    go (k , ik) = cong (fst t) (sym (⋆L.subAdd E e e'))
                ∙ IsGroupHom.pres· (snd t) _ _
                ∙ cong (E._+ fst t e') (cong (fst t) (sym ik) ∙ t-i k)
                ∙ E.+IdL _

  LiftOf : fst A → Type
  LiftOf a = Σ[ e ∈ fst E ] fst p e ≡ a

  s₀ : (a : fst A) → fst E
  s₀ a = SetElim.rec→Set E.is-set (λ x → fst t (fst x))
           (λ x y → t-const (fst x) (fst y) (snd x ∙ sym (snd y))) (psurj a)

  s-spec : (a : fst A) (x : LiftOf a) → s₀ a ≡ fst t (fst x)
  s-spec a x = PT.elim {P = λ u → SetElim.rec→Set E.is-set (λ x → fst t (fst x))
                                     (λ x y → t-const (fst x) (fst y) (snd x ∙ sym (snd y))) u
                                   ≡ fst t (fst x)}
    (λ _ → E.is-set _ _) (λ y → t-const (fst y) (fst x) (snd y ∙ sym (snd x))) (psurj a)

  s-sec : (a : fst A) → fst p (s₀ a) ≡ a
  s-sec a = PT.rec (A.is-set _ _) (λ x → cong (fst p) (s-spec a x) ∙ p-t (fst x) ∙ snd x) (psurj a)

  s-hom : (a a' : fst A) → s₀ (a A.+ a') ≡ s₀ a E.+ s₀ a'
  s-hom a a' = PT.rec2 (E.is-set _ _)
    (λ x y → s-spec (a A.+ a') (fst x E.+ fst y ,
                                IsGroupHom.pres· (snd p) _ _ ∙ cong₂ A._+_ (snd x) (snd y))
           ∙ IsGroupHom.pres· (snd t) _ _
           ∙ cong₂ E._+_ (sym (s-spec a x)) (sym (s-spec a' y)))
    (psurj a) (psurj a')

-- **a short exact sequence with finitely generated quotient and kernel with (mere) division
-- splits**: E ↠ A has a homomorphic section, merely
fincyc-splits : {A B E : AbGroup ℓ-zero} → FinCyc A → MDiv B → (S : SES B E A)
  → ∥ Σ[ s ∈ AbGroupHom A E ] ((a : fst A) → fst (SES.p S) (fst s a) ≡ a) ∥₁
fincyc-splits {A} {B} {E} X div S =
  PT.map (λ (r , r-ret) → let open Split S r r-ret in (s₀ , makeIsGroupHom s-hom) , s-sec)
         (fincyc-extends X B div B E S idGroupHom)

-- ℤ is cyclic (generator 1, infinite order), so ℤ^k is a finite direct sum of cyclic groups
ℤ-cyclic : Cyclic ℤAbGroup
Cyclic.gen ℤ-cyclic = pos 1
Cyclic.ord ℤ-cyclic = 0
Cyclic.span ℤ-cyclic a = ∣ a , rUnitℤ·ℤ a ∣₁
Cyclic.ord-gen ℤ-cyclic = refl
Cyclic.rel ℤ-cyclic c c' r = ∣ pos 0 , sym (rUnitℤ·ℤ c) ∙ r ∙ rUnitℤ·ℤ c' ∙ Int.pos0+ c' ∣₁

------------------------------------------------------------------------
-- Division in ℚ

ℚAb : AbGroup ℓ-zero
ℚAb = CommRing→AbGroup ℚCommRing

private
  module ℚR = CommRingStr (snd ℚCommRing)

  ℚG : Group ℓ-zero
  ℚG = AbGroup→Group ℚAb

  -- k · [1/b] = [k/b]
  ⋆unit : (b : ℕ₊₁) (k : ℕ) → pos k ℤ[ ℚG ]· Q.[ QI.pos 1 / b ] ≡ Q.[ QI.pos k / b ]
  ⋆unit b zero = eq/ _ _ (QI.·-zeroˡ {s = QI.spos} (Q.ℕ₊₁→ℤ b) ∙ sym (QI.·-zeroˡ {s = QI.spos} (QI.pos 1)))
  ⋆unit b (suc k) = cong (ℚR._+_ Q.[ QI.pos 1 / b ]) (⋆unit b k) ∙ eq/ _ _ lem
    where
    B = Q.ℕ₊₁→ℤ b
    lem : (QI.pos 1 QI.· B QI.+ QI.pos k QI.· B) QI.· B ≡ QI.pos (suc k) QI.· (B QI.· B)
    lem = cong (QI._· B) (QI.·-distribʳ (QI.pos 1) (QI.pos k) B)
        ∙ sym (QI.·-assoc (QI.pos 1 QI.+ QI.pos k) B B)
        ∙ cong (QI._· (B QI.· B)) (sym (QI.signed-distrib QI.spos 1 k))

  multHom : (x : fst ℚAb) → GroupHom ℚG ℚG
  multHom x = (λ a → a ℚR.· x) , makeIsGroupHom (λ a b → ℚR.·DistL+ a b x)

-- **explicit division in ℚ**: y = [1/(m+1)]·x
ℚ-div : Div ℚAb
ℚ-div m x = (u ℚR.· x) ,
    sym (homPresℤ· (multHom x) u (pos (suc m)))
  ∙ cong (ℚR._· x) (⋆unit (1+ m) (suc m) ∙ eq/ _ _ (QI.·-comm (QI.pos (suc m)) (QI.pos 1)))
  ∙ ℚR.·IdL x
  where
  u : fst ℚAb
  u = Q.[ QI.pos 1 / 1+ m ]

------------------------------------------------------------------------
-- ℤ², the case with content (K(ℤ²,1) is the torus, and H²(T²;ℚ) = ℚ)

ℤ² : AbGroup ℓ-zero
ℤ² = dirProdAb ℤAbGroup ℤAbGroup

ℤ²-fincyc : FinCyc ℤ²
ℤ²-fincyc = prod (cyc ℤ-cyclic) (cyc ℤ-cyclic)

-- the homomorphism ℤ² → G, (n , m) ↦ n·u + m·v
pairHom : (G : AbGroup ℓ-zero) (u v : fst G) → AbGroupHom ℤ² G
pairHom G u v = (λ x → (fst x ⋆⟨ G ⟩ u) G.+ (snd x ⋆⟨ G ⟩ v)) ,
  makeIsGroupHom (λ x y → cong₂ G._+_ (⋆L.⋆-+ G (fst x) (fst y) u) (⋆L.⋆-+ G (snd x) (snd y) v)
                        ∙ AbGroupTheory.comm-4 G _ _ _ _)
  where module G = AbGroupStr (snd G)
