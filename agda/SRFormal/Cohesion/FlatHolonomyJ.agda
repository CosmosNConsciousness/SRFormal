{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The flat holonomy at U(1): J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ) (Stage 16; card 118).

  P1 Rem "The choice of section, and the flat holonomy" (§3.3): "For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the
  indexing of §…, J(X) = Hⁿ(X;ℝ)/Hⁿ(X;ℤ)." Here n = 1, G = BU(1)_conn, for every type X.

  J(X) is card 114's: the image of j = π∞ ∘ (−)♭ : ♭G∞ → G on classes, with G∞ = fib(σ : G → ʃG)
  over the base point. The proof has the three steps card 117 listed:
  (A) G∞ ≃ BR_conn := BR ×_{BU(1)} BU(1)_conn, the groupoid of ℝ-connections. BR_conn → BU(1)_conn
      has fibres merely Bℤ (crisp, discrete), so it is an ∞-cover ([My] Prop 2.2.3, `infCover`),
      and ʃBR_conn = ∗ (card 108's ʃBR = ∗ and ʃ-contractible forms).
  (B) ♭G∞ ≃ ♭BR_conn ≃ ♭BR ≃ K(♭ℝ, 1): ♭Λ¹ = ∗ (cited, Infinitesimal) and [My] Lemma 2.1.4.
  (C) ker j = im H¹(X; ℤ): j factors as K(♭ℝ,1) → K(♭U(1),1) → BU(1)_conn, the second map injective
      on classes ((−)♭ : ♭BU(1)_conn → BU(1)_conn is an embedding: path types of BU(1)_conn are
      ♭U(1)-torsors, card 117), and the fibre of ♭Bπ is ♭Bℤ ≃ Bℤ (`flat-fib`).
  Hence J(X) ≅ im(H¹(X;♭ℝ) → H¹(X;♭U(1))) ≅ H¹(X;♭ℝ)/ker, and ker = im H¹(X;ℤ).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPathlEquiv ; compPathrEquiv ; symIso)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit ; rCancel ; assoc)
open import Cubical.Foundations.Equiv.PathSplit using (fromIsEquiv ; toIsEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash)
open import Cubical.HITs.SetQuotients as SQ using ()
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.HITs.Nullification
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.NullLemmas using (isNullConn ; Null-map ; null-equiv)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)

module SRFormal.Cohesion.FlatHolonomyJ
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

open FormClassifiers Rring char0
open import SRFormal.Cohesion.U1Group Rring char0 using (U1 ; G ; π ; πhom)
open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU ; Bπ ; F₀ ; Bℤ≃∙F₀)
open import SRFormal.Cohesion.ShapeBU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (F₀-isNull ; ʃBR-isContr)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (Λ¹ ; BΛ¹ ; Bd ; BU1conn)
open import SRFormal.Cohesion.Forms Rring char0 D using (Λ-contractible)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭← using (S ; ʃ ; ʃ-map ; φ ; isInfCover ; infCover ; fiberFst)

private
  0R : fst Rring
  0R = CommRingStr.0r (snd Rring)

  connBU : Conn BU
  connBU = isConnected→Conn 0 (isConnectedEM₁ U1)

  connBR : Conn BR
  connBR = isConnected→Conn 0 (isConnectedEM₁ G)

-- the base point of BU(1)_conn: the trivial bundle with the trivial connection
b₀ : BU1conn
b₀ = embase , refl

------------------------------------------------------------------------
-- (A) G∞ ≃ BR_conn

-- ℝ-connections: BR ×_{BU(1)} BU(1)_conn
BRconn : Type
BRconn = Σ[ y ∈ BR ] Bd (Bπ y) ≡ embase

r₀ : BRconn
r₀ = embase , refl

p : BRconn → BU1conn
p (y , c) = Bπ y , c

-- the fibres of p are those of Bπ
fiber-p : (b : BU1conn) → fiber p b ≃ fiber Bπ (fst b)
fiber-p b = isoToEquiv (iso to from (λ _ → refl) ret)
  where
  to : fiber p b → fiber Bπ (fst b)
  to ((y , c') , r) = y , cong fst r

  from : fiber Bπ (fst b) → fiber p b
  from (y , q) = (y , cong Bd q ∙ snd b) , ΣPathP (q , λ i → compPath-filler' (cong Bd q) (snd b) (~ i))

  ret : (w : fiber p b) → from (to w) ≡ w
  ret ((y , c') , r) = J (λ b r → from' b (to' b ((y , c') , r)) ≡ ((y , c') , r)) base r
    where
    to' : (b : BU1conn) → fiber p b → fiber Bπ (fst b)
    to' b ((y , c') , r) = y , cong fst r
    from' : (b : BU1conn) → fiber Bπ (fst b) → fiber p b
    from' b (y , q) = (y , cong Bd q ∙ snd b) , ΣPathP (q , λ i → compPath-filler' (cong Bd q) (snd b) (~ i))
    lu : c' ≡ refl ∙ c'
    lu = compPath-filler' refl c'
    s : Path BRconn (y , refl ∙ c') (y , c')
    s = ΣPathP (refl , sym lu)
    base : from' (p (y , c')) (to' (p (y , c')) ((y , c') , refl)) ≡ ((y , c') , refl)
    base = ΣPathP (s , λ k i → p (s (k ∨ i)))

private
  fib-mere : (x : BU) → ∥ fiber Bπ x ≃ F₀ ∥₁
  fib-mere = EM₁.elimProp U1 (λ _ → PT.squash₁) ∣ idEquiv F₀ ∣₁

  p-mere : (b : BU1conn) → ∥ fiber p b ≃ F₀ ∥₁
  p-mere b = PT.map (compEquiv (fiber-p b)) (fib-mere (fst b))

-- **BR_conn → BU(1)_conn is an ∞-cover** ([My] Prop 2.2.3)
opaque
  p-infCover : isInfCover p
  p-infCover = infCover F₀ F₀-isNull p p-mere

-- ʃBR_conn = ∗: the projection to BR has ʃ-contractible fibres (forms, card 109), and ʃBR = ∗
private
  ΩBΛ¹≃Λ¹ : Path BΛ¹ embase embase ≃ L D 0
  ΩBΛ¹≃Λ¹ = isoToEquiv (ΩEM₁Iso Λ¹)

  P' : BR → Type
  P' y = Bd (Bπ y) ≡ embase

  fst-conn : (y : BR) → isNullConn S (fiber (fst {B = P'}) y)
  fst-conn = EM₁.elimProp G (λ _ → isPropIsContr)
    (isOfHLevelRespectEquiv 0 (invEquiv (nullPreservesEquiv S (compEquiv (fiberFst P' embase) ΩBΛ¹≃Λ¹)))
      (Λ-contractible 0))

ʃBRconn-contr : isContr (ʃ BRconn)
ʃBRconn-contr = isOfHLevelRespectEquiv 0 (invEquiv (_ , null-equiv S fst fst-conn)) ʃBR-isContr

-- G∞ for G = BU(1)_conn: the fibre of the shape unit over the base point
σ : BU1conn → ʃ BU1conn
σ = ∣_∣

G∞ : Type
G∞ = fiber σ ∣ b₀ ∣

-- generic: an ∞-cover with ʃ-contractible total space is the fibre of the shape unit
module _ {E B : Type} (f : E → B) (cov : isInfCover f) (e₀ : E) (cE : isContr (ʃ E)) where

  private
    α : E ≃ Σ B (fiber f)
    α = isoToEquiv (iso (λ w → f w , w , refl) (λ (b , w , q) → w)
      (λ (b , w , q) → ΣPathP (q , ΣPathP (refl , λ i j → q (i ∧ j)))) (λ _ → refl))

    β : Σ B (fiber f) ≃ Σ B (λ b → fiber (ʃ-map f) ∣ b ∣)
    β = Σ-cong-equiv-snd (λ b → φ f b , cov b)

    centred : isContr (ʃ E)
    centred = ∣ e₀ ∣ , λ z → isContr→isProp cE ∣ e₀ ∣ z

    γ : Σ B (λ b → fiber (ʃ-map f) ∣ b ∣) ≃ Σ B (λ b → Path (ʃ B) ∣ f e₀ ∣ ∣ b ∣)
    γ = Σ-cong-equiv-snd (λ b → isoToEquiv (Σ-contractFstIso {B = λ z → ʃ-map f z ≡ ∣ b ∣} centred))

    δ : Σ B (λ b → Path (ʃ B) ∣ f e₀ ∣ ∣ b ∣) ≃ fiber (∣_∣ {X = B}) ∣ f e₀ ∣
    δ = Σ-cong-equiv-snd (λ b → isoToEquiv symIso)

  cover≃fib : E ≃ fiber (∣_∣ {X = B}) ∣ f e₀ ∣
  cover≃fib = compEquiv α (compEquiv β (compEquiv γ δ))

  cover≃fib-fst : (w : E) → fst (equivFun cover≃fib w) ≡ f w
  cover≃fib-fst w = refl

-- **(A) G∞ ≃ BR_conn**, over BU(1)_conn
BRconn≃G∞ : BRconn ≃ G∞
BRconn≃G∞ = cover≃fib p p-infCover r₀ ʃBRconn-contr

BRconn≃G∞-fst : (w : BRconn) → fst (equivFun BRconn≃G∞ w) ≡ p w
BRconn≃G∞-fst = cover≃fib-fst p p-infCover r₀ ʃBRconn-contr

------------------------------------------------------------------------
-- (B) ♭G∞ ≃ ♭BR_conn ≃ ♭BR ≃ K(♭ℝ, 1)

open import SRFormal.Cohesion.FlatEM J♭crisp ♭crisp ∥∥crisp
open import SRFormal.Cohesion.FlatPath J♭crisp using (cong-ε-isEquiv ; con≡)
open import SRFormal.Cohesion.FlatFib J♭crisp ♭crisp using (flat-fib ; ♭-discrete)

private
  U1-comm : (a b : fst U1) → GroupStr._·_ (snd U1) a b ≡ GroupStr._·_ (snd U1) b a
  U1-comm = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _) (λ a b → cong SQ.[_] (CommRingStr.+Comm (snd Rring) a b))

-- ℝ, U(1) as abelian groups, π : ℝ → U(1)
Rab : AbGroup ℓ-zero
Rab = CommRing→AbGroup Rring

U1ab : AbGroup ℓ-zero
U1ab = Group→AbGroup U1 U1-comm

πab : AbGroupHom Rab U1ab
πab = πhom

-- K(♭ℝ, 1) and K(♭U(1), 1)
K♭R K♭U : Type
K♭R = EM₁ (AbGroup→Group (♭Ab Rab))
K♭U = EM₁ (AbGroup→Group (♭Ab U1ab))

private
  infinitesimal : isContr (♭ (L D 0))
  infinitesimal = snd (snd res) 0

  ♭ΩBΛ¹-contr : isContr (♭ (Path BΛ¹ embase embase))
  ♭ΩBΛ¹-contr = isOfHLevelRespectEquiv 0 (invEquiv (♭-equiv ΩBΛ¹≃Λ¹)) infinitesimal

-- forgetting the connection is an equivalence after ♭ (♭Λ¹ = ∗)
♭fstR : ♭ BRconn ≃ ♭ BR
♭fstR = ♭-map fst , ♭fst-equiv embase connBR P' ♭ΩBΛ¹-contr

♭fstU : ♭ BU1conn ≃ ♭ BU
♭fstU = ♭-map fst , ♭fst-equiv embase connBU (λ x → Bd x ≡ embase) ♭ΩBΛ¹-contr

-- **(B) K(♭ℝ, 1) ≃ ♭G∞**
K♭R≃♭G∞ : K♭R ≃ ♭ G∞
K♭R≃♭G∞ = compEquiv (♭EM₁ Rab) (compEquiv (invEquiv ♭fstR) (♭-equiv BRconn≃G∞))

------------------------------------------------------------------------
-- (C) the map j, and its kernel

-- j = π∞ ∘ (−)♭ : ♭G∞ → G
j : ♭ G∞ → BU1conn
j v = fst (ε v)

-- path types of BU(1)_conn are discrete
private
  cst : {P : Type} (α : Unit) → P → (S α → P)
  cst α x _ = x

  nullOfInh : {P : Type} → (P → isNull S P) → isNull S P
  nullOfInh {P} h α = fromIsEquiv (cst α) (isoToIsEquiv (iso (cst α) (λ f → f 0R) rInv (λ _ → refl)))
    where
    rInv : (f : S α → P) → cst α (f 0R) ≡ f
    rInv f = cong (cst α) (sym (funExt⁻ (secEq E f) 0R)) ∙ secEq E f
      where
      E : P ≃ (S α → P)
      E = cst α , toIsEquiv (cst α) (h (f 0R) α)

open import SRFormal.Cohesion.FlatHolonomyU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D res using (ΩBU1conn≃♭U)

private
  loop-null₀ : isNull S (b₀ ≡ b₀)
  loop-null₀ = equivPreservesIsNull (invEquiv ΩBU1conn≃♭U) (r♭→ (♭ (fst U1)) ♭-discrete)

  -- translation by a connection form c
  T : (c : Bd embase ≡ embase) → BU1conn ≃ BU1conn
  T c = isoToEquiv (iso (λ (x , c') → x , c' ∙ sym c) (λ (x , c') → x , c' ∙ c)
    (λ (x , c') → ΣPathP (refl , sym (assoc c' c (sym c)) ∙ cong (c' ∙_) (rCancel c) ∙ sym (rUnit c')))
    (λ (x , c') → ΣPathP (refl , sym (assoc c' (sym c) c) ∙ cong (c' ∙_) (lCancel' c) ∙ sym (rUnit c'))))
    where
    lCancel' : (c : Bd embase ≡ embase) → sym c ∙ c ≡ refl
    lCancel' c = rCancel (sym c)

  -- generic: loops at a are loops at e a, then at b
  transl-null : {A : Type} (e : A ≃ A) (a b : A) → equivFun e a ≡ b → isNull S (b ≡ b) → isNull S (a ≡ a)
  transl-null e a b w nb = equivPreservesIsNull (invEquiv (compEquiv (congEquiv e)
    (compEquiv (compPathlEquiv (sym w)) (compPathrEquiv w)))) nb

  loop-null-base : (c : Bd embase ≡ embase) → isNull S (Path BU1conn (embase , c) (embase , c))
  loop-null-base c = transl-null (T c) (embase , c) b₀ (ΣPathP (refl , rCancel c)) loop-null₀

  LN : (x : BU) → Type
  LN x = (c : Bd x ≡ embase) → isNull S (Path BU1conn (x , c) (x , c))

  LN-prop : (x : BU) → isProp (LN x)
  LN-prop x = isPropΠ (λ c → isPropIsNull)

  LN-all : (x : BU) → LN x
  LN-all x = PT.rec (LN-prop x) (λ q → J (λ x _ → LN x) loop-null-base q) (connBU embase x)

  loop-null : (b : BU1conn) → isNull S (b ≡ b)
  loop-null b = LN-all (fst b) (snd b)

  path-null : (u v : BU1conn) → isNull S (u ≡ v)
  path-null u v = nullOfInh λ w → equivPreservesIsNull (invEquiv (compPathlEquiv (sym w))) (loop-null v)

-- **(−)♭ : ♭BU(1)_conn → BU(1)_conn is an embedding**
opaque
 ε-emb : (x y : ♭ BU1conn) → isEquiv {A = x ≡ y} (cong (ε {A = BU1conn}))
 ε-emb = ♭-ind (λ x → (y : ♭ BU1conn) → isEquiv {A = x ≡ y} (cong (ε {A = BU1conn})))
  λ u → ♭-ind (λ y → isEquiv {A = con u ≡ y} (cong (ε {A = BU1conn})))
    λ v → cong-ε-isEquiv u v (r♭← (u ≡ v) (path-null u v))

-- so it is injective on classes
ε-inj₂ : {X : Type} (k k' : X → ♭ BU1conn)
  → ∣ (λ x → ε (k x)) ∣₂ ≡ ∣ (λ x → ε (k' x)) ∣₂ → ∣ k ∣₂ ≡ ∣ k' ∣₂
ε-inj₂ k k' q = PT.rec (squash₂ _ _)
  (λ r → cong ∣_∣₂ (funExt λ x → invEq (_ , ε-emb (k x) (k' x)) (funExt⁻ r x)))
  (Iso.fun PathIdTrunc₀Iso q)

-- the fibre of ♭Bπ : ♭BR → ♭BU over the base point is Bℤ ([My] Lemma 2.1.1; F₀ is discrete)
fib♭π : fiber (♭-map Bπ) (con embase) ≃ EM₁ ℤGroup
fib♭π = compEquiv (invEquiv (flat-fib Bπ embase))
  (compEquiv (ε , r♭← F₀ F₀-isNull) (invEquiv (fst Bℤ≃∙F₀)))

incℤ : EM₁ ℤGroup → ♭ BR
incℤ z = fst (invEq fib♭π z)

-- exactness of classes at the total space of a fibre sequence
module _ {A B : Type} (f : A → B) (b : B) {X : Type} where

  ker→lift : (h : X → A) → ∣ (λ x → f (h x)) ∣₂ ≡ ∣ (λ _ → b) ∣₂
    → ∥ Σ[ k ∈ (X → fiber f b) ] (λ x → fst (k x)) ≡ h ∥₁
  ker→lift h q = PT.map (λ r → (λ x → h x , funExt⁻ r x) , refl) (Iso.fun PathIdTrunc₀Iso q)

  lift→ker : (k : X → fiber f b) → ∣ (λ x → f (fst (k x))) ∣₂ ≡ ∣ (λ _ → b) ∣₂
  lift→ker k = cong ∣_∣₂ (funExt λ x → snd (k x))

------------------------------------------------------------------------
-- (D) J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ)

open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom ; coHomGr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM ; inducedFun-EM-pres+ₖ)
open import Cubical.Algebra.Group.IsomorphismTheorems using (isoThm1 ; kerNormalSubgroup)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.QuotientGroup using (_/_)

-- ♭π : ♭ℝ → ♭U(1)
♭π : AbGroupHom (♭Ab Rab) (♭Ab U1ab)
♭π = ♭Hom πab

-- K(♭π, 1) : K(♭ℝ,1) → K(♭U(1),1)
f1 : K♭R → K♭U
f1 = inducedFun-EM {G' = ♭Ab Rab} {H' = ♭Ab U1ab} ♭π 1

private
  L-R : K♭R → ♭ BR
  L-R = ♭EM₁-map Rab

  L-U : K♭U → ♭ BU
  L-U = ♭EM₁-map U1ab

  Bπ≡ : (y : BR) → Bπ y ≡ Bhom {Rab} {U1ab} πab y
  Bπ≡ = EM₁.elimSet G (λ _ → emsquash _ _) refl (λ g i → refl)

  ♭Bπ≡ : (v : ♭ BR) → ♭-map Bπ v ≡ ♭-map (Bhom {Rab} {U1ab} πab) v
  ♭Bπ≡ = ♭-ind _ (λ y → con≡ (Bπ≡ y))

  Bhom≡ind : (z : K♭R) → Bhom {♭Ab Rab} {♭Ab U1ab} ♭π z ≡ f1 z
  Bhom≡ind = EM₁.elimSet (AbGroup→Group (♭Ab Rab))
    {B = λ z → Bhom {♭Ab Rab} {♭Ab U1ab} ♭π z ≡ f1 z}
    (λ _ → emsquash _ _) refl (λ g i → refl)

  -- K(♭π,1) and ♭Bπ agree under [My] Lemma 2.1.4
  nat : (z : K♭R) → L-U (f1 z) ≡ ♭-map Bπ (L-R z)
  nat z = cong L-U (sym (Bhom≡ind z)) ∙ sym (♭EM₁-nat {A = Rab} {B = U1ab} πab z) ∙ sym (♭Bπ≡ (L-R z))

-- K(♭U(1),1) → BU(1)_conn: the flat bundle with its flat connection
Ψ : K♭U → BU1conn
Ψ z = ε (invEq ♭fstU (L-U z))

-- the flat ℝ-connection z, seen in ♭G∞
η : K♭R → ♭ G∞
η = equivFun K♭R≃♭G∞

-- **j ∘ η = Ψ ∘ K(♭π,1)**
key : (z : K♭R) → j (η z) ≡ Ψ (f1 z)
key z = cong fst (ε-natural (equivFun BRconn≃G∞) w) ∙ BRconn≃G∞-fst (ε w) ∙ sym (ε-natural p w)
      ∙ cong ε (sym (retEq ♭fstU (♭-map p w)) ∙ cong (invEq ♭fstU) (sq ∙ sym (nat z)))
  where
  w : ♭ BRconn
  w = invEq ♭fstR (L-R z)
  fstp : (w : ♭ BRconn) → ♭-map fst (♭-map p w) ≡ ♭-map Bπ (♭-map fst w)
  fstp = ♭-ind _ (λ _ → refl)
  sq : ♭-map fst (♭-map p w) ≡ ♭-map Bπ (L-R z)
  sq = fstp w ∙ cong (♭-map Bπ) (secEq ♭fstR (L-R z))

-- ST.map respects composition (generic, so that nothing is unfolded)
map-map : {A B C : Type} (f : A → B) (g : B → C) (a : ∥ A ∥₂) → ST.map g (ST.map f a) ≡ ST.map (λ x → g (f x)) a
map-map f g = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) (λ _ → refl)

-- post-composition with an equivalence followed by a map injective on classes is injective
post-inj : {X A B C : Type} (e : A ≃ B) (g : B → C)
  → ((k k' : X → B) → Path ∥ (X → C) ∥₂ ∣ (λ x → g (k x)) ∣₂ ∣ (λ x → g (k' x)) ∣₂ → Path ∥ (X → B) ∥₂ ∣ k ∣₂ ∣ k' ∣₂)
  → (c c' : X → A)
  → Path ∥ (X → C) ∥₂ ∣ (λ x → g (equivFun e (c x))) ∣₂ ∣ (λ x → g (equivFun e (c' x))) ∣₂
  → Path ∥ (X → A) ∥₂ ∣ c ∣₂ ∣ c' ∣₂
post-inj {X} {A} {B} {C} e g ginj c c' q =
  sym (back c) ∙ cong (ST.map (λ (k : X → B) x → invEq e (k x)))
    (ginj (λ x → equivFun e (c x)) (λ x → equivFun e (c' x)) q) ∙ back c'
  where
  back : (c : X → A) → ST.map (λ (k : X → B) x → invEq e (k x)) ∣ (λ x → equivFun e (c x)) ∣₂ ≡ ∣ c ∣₂
  back c = cong ∣_∣₂ (funExt λ x → retEq e (c x))

module _ (X : Type) where

  H¹♭R H¹♭U : AbGroup ℓ-zero
  H¹♭R = coHomGr 1 (♭Ab Rab) X
  H¹♭U = coHomGr 1 (♭Ab U1ab) X

  H¹ℤ : Type
  H¹ℤ = ∥ (X → EM₁ ℤGroup) ∥₂

  -- the change of coefficients ♭ℝ → ♭U(1), a homomorphism
  fHom : AbGroupHom H¹♭R H¹♭U
  fHom = ST.map (λ a x → f1 (a x)) , makeIsGroupHom
    (ST.elim2 (λ _ _ → isProp→isSet (squash₂ _ _))
      λ a b → cong ∣_∣₂ (funExt λ x → inducedFun-EM-pres+ₖ {G' = ♭Ab Rab} {H' = ♭Ab U1ab} ♭π 1 (a x) (b x)))

  -- integral classes, through the fibre of ♭Bπ (≃ Bℤ)
  gℤ : H¹ℤ → fst H¹♭R
  gℤ = ST.map (λ k x → invEq (♭EM₁ Rab) (incℤ (k x)))

  Being : Type
  Being = ∥ (X → BU1conn) ∥₂

  -- **card 114's J(X), for G = BU(1)_conn**: the image of j on classes
  inJ : Being → Type
  inJ O = ∥ Σ[ v ∈ ∥ (X → ♭ G∞) ∥₂ ] ST.map (λ k x → j (k x)) v ≡ O ∥₁

  Φ : fst H¹♭R → Being
  Φ = ST.map (λ a x → j (η (a x)))

  Ψ₂ : fst H¹♭U → Being
  Ψ₂ = ST.map (λ c x → Ψ (c x))

  Φ≡Ψf : (a : fst H¹♭R) → Φ a ≡ Ψ₂ (fst fHom a)
  Φ≡Ψf = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ a → cong ∣_∣₂ (funExt λ x → key (a x))

  -- (i) J(X) is the image of H¹(X; ♭ℝ)
  J→Φ : (O : Being) → inJ O → ∥ Σ[ a ∈ fst H¹♭R ] Φ a ≡ O ∥₁
  J→Φ O = PT.map λ (v , q) → ST.map (λ k x → invEq K♭R≃♭G∞ (k x)) v , lem v ∙ q
    where
    lem : (v : ∥ (X → ♭ G∞) ∥₂) → Φ (ST.map (λ k x → invEq K♭R≃♭G∞ (k x)) v) ≡ ST.map (λ k x → j (k x)) v
    lem = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      λ k → cong ∣_∣₂ (funExt λ x → cong j (secEq K♭R≃♭G∞ (k x)))

  Φ→J : (a : fst H¹♭R) → inJ (Φ a)
  Φ→J a = ∣ ST.map (λ k x → η (k x)) a , map-map (λ k x → η (k x)) (λ k x → j (k x)) a ∣₁

  -- (ii) Ψ is injective on classes
  Ψ₂-inj : (c c' : fst H¹♭U) → Ψ₂ c ≡ Ψ₂ c' → c ≡ c'
  Ψ₂-inj = ST.elim2 (λ _ _ → isSetΠ λ _ → isProp→isSet (squash₂ _ _))
    (post-inj (compEquiv (♭EM₁ U1ab) (invEquiv ♭fstU)) ε ε-inj₂)

  -- (iii) **ker j = im H¹(X; ℤ)**, as ker(♭ℝ → ♭U(1)) = im H¹(X; ℤ)
  private
    q' : (a : X → K♭R) → Path ∥ (X → K♭U) ∥₂ ∣ (λ x → f1 (a x)) ∣₂ ∣ (λ _ → embase) ∣₂
       → Path ∥ (X → ♭ BU) ∥₂ ∣ (λ x → ♭-map Bπ (L-R (a x))) ∣₂ ∣ (λ _ → con embase) ∣₂
    q' a q = cong ∣_∣₂ (funExt λ x → sym (nat (a x))) ∙ cong (ST.map (λ (k : X → K♭U) x → L-U (k x))) q

    lift-eq : (a : X → K♭R) (k : X → fiber (♭-map Bπ) (con embase))
      → (λ x → fst (k x)) ≡ (λ x → L-R (a x))
      → gℤ ∣ (λ x → equivFun fib♭π (k x)) ∣₂ ≡ ∣ a ∣₂
    lift-eq a k r = cong ∣_∣₂ (funExt λ x →
      cong (invEq (♭EM₁ Rab)) (cong fst (retEq fib♭π (k x)) ∙ funExt⁻ r x) ∙ retEq (♭EM₁ Rab) (a x))

    ker⊂im-rep : (a : X → K♭R) → Path ∥ (X → K♭U) ∥₂ ∣ (λ x → f1 (a x)) ∣₂ ∣ (λ _ → embase) ∣₂
      → ∥ Σ[ c ∈ H¹ℤ ] gℤ c ≡ ∣ a ∣₂ ∥₁
    ker⊂im-rep a q = PT.map (λ (k , r) → ∣ (λ x → equivFun fib♭π (k x)) ∣₂ , lift-eq a k r)
      (ker→lift (♭-map Bπ) (con embase) {X = X} (λ x → L-R (a x)) (q' a q))

  ker⊂im : (a : fst H¹♭R) → fst fHom a ≡ AbGroupStr.0g (snd H¹♭U) → ∥ Σ[ c ∈ H¹ℤ ] gℤ c ≡ a ∥₁
  ker⊂im = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁) ker⊂im-rep

  im⊂ker : (c : H¹ℤ) → fst fHom (gℤ c) ≡ AbGroupStr.0g (snd H¹♭U)
  im⊂ker = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ k → cong ∣_∣₂ (funExt λ x → pt (k x))
    where
    pt : (z : EM₁ ℤGroup) → f1 (invEq (♭EM₁ Rab) (incℤ z)) ≡ embase
    pt z = sym (retEq (♭EM₁ U1ab) _)
      ∙ cong (invEq (♭EM₁ U1ab)) (nat (invEq (♭EM₁ Rab) (incℤ z))
                                  ∙ cong (♭-map Bπ) (secEq (♭EM₁ Rab) (incℤ z)) ∙ snd (invEq fib♭π z))
      ∙ retEq (♭EM₁ U1ab) embase

  -- (iv) the image of the change of coefficients is H¹(X; ♭ℝ)/ker (first isomorphism theorem)
  private
    GR GU : Group ℓ-zero
    GR = AbGroup→Group H¹♭R
    GU = AbGroup→Group H¹♭U

    fG : GroupHom GR GU
    fG = fHom

  im≅quotient : GroupIso (imGroup {G = GR} {H = GU} fG) (GR / kerNormalSubgroup {G = GR} {H = GU} fG)
  im≅quotient = isoThm1 {G = GR} {H = GU} fG

  -- (v) **J(X) ≃ im(H¹(X; ♭ℝ) → H¹(X; ♭U(1)))**, as sets
  J≃im : (Σ[ O ∈ Being ] inJ O) ≃ (Σ[ c ∈ fst H¹♭U ] isInIm fHom c)
  J≃im = isoToEquiv (iso to from sec ret)
    where
    U : Being → Type
    U O = Σ[ c ∈ fst H¹♭U ] isInIm fHom c × (Ψ₂ c ≡ O)
    U-prop : (O : Being) → isProp (U O)
    U-prop O (c , i , p) (c' , i' , p') = Σ≡Prop (λ _ → isProp× PT.squash₁ (squash₂ _ _))
      (Ψ₂-inj c c' (p ∙ sym p'))
    pick : (O : Being) → inJ O → U O
    pick O h = PT.rec (U-prop O) (λ (a , q) → fst fHom a , ∣ a , refl ∣₁ , sym (Φ≡Ψf a) ∙ q) (J→Φ O h)
    to : (Σ[ O ∈ Being ] inJ O) → (Σ[ c ∈ fst H¹♭U ] isInIm fHom c)
    to (O , h) = fst (pick O h) , fst (snd (pick O h))
    from : (Σ[ c ∈ fst H¹♭U ] isInIm fHom c) → (Σ[ O ∈ Being ] inJ O)
    from (c , i) = Ψ₂ c , PT.rec PT.squash₁ (λ (a , q) → subst inJ (Φ≡Ψf a ∙ cong Ψ₂ q) (Φ→J a)) i
    sec : (w : Σ[ c ∈ fst H¹♭U ] isInIm fHom c) → to (from w) ≡ w
    sec (c , i) = Σ≡Prop (λ _ → PT.squash₁)
      (Ψ₂-inj _ c (snd (snd (pick (Ψ₂ c) (snd (from (c , i)))))))
    ret : (w : Σ[ O ∈ Being ] inJ O) → from (to w) ≡ w
    ret (O , h) = Σ≡Prop (λ _ → PT.squash₁) (snd (snd (pick O h)))

------------------------------------------------------------------------
-- **J(X) is divisible** (card 119), with R a ℚ-algebra

open import SRFormal.Cohesion.CoeffChange
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_ ; homPresℤ·)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)

module Divisibility (@♭ qa : ℚAlgebra Rring) where

  -- ♭ℝ, as one name (so that conversion does not unfold it)
  ♭A : AbGroup ℓ-zero
  ♭A = ♭Ab Rab

  ------------------------------------------------------------------------
  -- Multiplication on ♭ℝ, and 1/(n+1)

  private
    R : Type
    R = fst Rring
    open CommRingStr (snd Rring)
    open RingTheory (CommRing→Ring Rring) using (0LeftAnnihilates ; 0RightAnnihilates)
    GR = AbGroup→Group Rab

    -- ring lemmas for the ℤ-action
    ℤ·-mulR : (k : ℕ) (a s : R) → pos k ℤ[ GR ]· (a · s) ≡ a · (pos k ℤ[ GR ]· s)
    ℤ·-mulR zero a s = sym (0RightAnnihilates a)
    ℤ·-mulR (suc k) a s = cong ((a · s) +_) (ℤ·-mulR k a s) ∙ sym (·DistR+ a s _)

    ℤ·-1 : (k : ℕ) (r : R) → pos k ℤ[ GR ]· r ≡ (pos k ℤ[ GR ]· 1r) · r
    ℤ·-1 zero r = sym (0LeftAnnihilates r)
    ℤ·-1 (suc k) r = cong₂ _+_ (sym (·IdL r)) (ℤ·-1 k r) ∙ sym (·DistL+ 1r _ r)

    ♭G = AbGroup→Group ♭A

    _·♭_ : ♭ R → ♭ R → ♭ R
    _·♭_ = ♭-ind (λ _ → ♭ R → ♭ R) (λ a → ♭-ind (λ _ → ♭ R) (λ b → con (a · b)))

    mul : ♭ R → AbGroupHom ♭A ♭A
    mul s = (λ x → x ·♭ s) , makeIsGroupHom (λ x y → dist x y s)
      where
      dist : (x y s : ♭ R) → (GroupStr._·_ (snd (AbGroup→Group ♭A)) x y) ·♭ s
           ≡ GroupStr._·_ (snd (AbGroup→Group ♭A)) (x ·♭ s) (y ·♭ s)
      dist = ♭-ind _ λ a → ♭-ind _ λ b → ♭-ind _ λ c → con≡ (·DistL+ a b c)

    ·♭-0 : (x : ♭ R) → GroupStr.1g (snd ♭G) ≡ x ·♭ GroupStr.1g (snd ♭G)
    ·♭-0 = ♭-ind _ λ a → con≡ (sym (0RightAnnihilates a))

    ·♭-dist : (x y z : ♭ R) → x ·♭ (GroupStr._·_ (snd ♭G) y z) ≡ GroupStr._·_ (snd ♭G) (x ·♭ y) (x ·♭ z)
    ·♭-dist = ♭-ind _ λ a → ♭-ind _ λ b → ♭-ind _ λ c → con≡ (·DistR+ a b c)

    times-mul : (k : ℕ) (x s : ♭ R) → pos k ℤ[ ♭G ]· (x ·♭ s) ≡ x ·♭ (pos k ℤ[ ♭G ]· s)
    times-mul zero x s = ·♭-0 x
    times-mul (suc k) x s = cong (GroupStr._·_ (snd ♭G) (x ·♭ s)) (times-mul k x s) ∙ sym (·♭-dist x s _)

    ·♭-1 : (x : ♭ R) → x ·♭ con 1r ≡ x
    ·♭-1 = ♭-ind _ λ a → con≡ (·IdR a)

    -- natural numbers are crisp
    ♭ℕ : ℕ → ♭ ℕ
    ♭ℕ zero = con zero
    ♭ℕ (suc n) = ♭-map suc (♭ℕ n)

    -- the k-fold sum on ♭ℝ, computed through a crisp k
    F : ♭ ℕ → ♭ R → ♭ R
    F = ♭-ind (λ _ → ♭ R → ♭ R) (λ k → ♭-ind (λ _ → ♭ R) (λ a → con (pos k ℤ[ GR ]· a)))

    F-suc : (y : ♭ ℕ) (x : ♭ R) → F (♭-map suc y) x ≡ GroupStr._·_ (snd ♭G) x (F y x)
    F-suc = ♭-ind _ λ k → ♭-ind _ λ a → refl

    times≡F : (n : ℕ) (x : ♭ R) → pos n ℤ[ ♭G ]· x ≡ F (♭ℕ n) x
    times≡F zero = ♭-ind _ λ a → refl
    times≡F (suc n) x = cong (GroupStr._·_ (snd ♭G) x) (times≡F n x) ∙ sym (F-suc (♭ℕ n) x)

  -- s n = 1/(n+1) in ♭ℝ (from the ℚ-algebra axiom)
  inv♭ : ℕ → ♭ R
  inv♭ n = ♭-ind (λ _ → ♭ R) (λ m → con (fst (qa m))) (♭ℕ n)

  private
    inv-gen : (y : ♭ ℕ) → F (♭-map suc y) (♭-ind (λ _ → ♭ R) (λ m → con (fst (qa m))) y) ≡ con 1r
    inv-gen = ♭-ind _ λ m → con≡ (ℤ·-1 (suc m) (fst (qa m)) ∙ snd (qa m))

  inv♭-inv : (n : ℕ) → pos (suc n) ℤ[ ♭G ]· inv♭ n ≡ con 1r
  inv♭-inv n = times≡F (suc n) (inv♭ n) ∙ inv-gen (♭ℕ n)

  -- (n+1)·(a·s) = a
  mul-inv : (n : ℕ) (a : ♭ R) → fst (timesHom {♭A} {♭A} (suc n) (mul (inv♭ n))) a ≡ a
  mul-inv n a = timesHom-fst {♭A} {♭A} (suc n) (mul (inv♭ n)) a
      ∙ times-ℤ ♭A (suc n) (a ·♭ inv♭ n) ∙ times-mul (suc n) a (inv♭ n)
      ∙ cong (a ·♭_) (inv♭-inv n) ∙ ·♭-1 a

  ------------------------------------------------------------------------
  -- **H¹(X; ♭ℝ) is divisible, and so is J(X)**

  module _ (X : Type) where

    -- division by n+1 on H¹(X; ♭ℝ)
    div : ℕ → fst (H¹♭R X) → fst (H¹♭R X)
    div n = CM {♭A} {♭A} X (mul (inv♭ n))

    private
      p1 : (n : ℕ) (x : coHom 1 ♭A X)
        → times (coHomGr 1 ♭A X) (suc n) (CM {♭A} {♭A} X (mul (inv♭ n)) x)
        ≡ CM {♭A} {♭A} X (timesHom {♭A} {♭A} (suc n) (mul (inv♭ n))) x
      p1 n x = sym (CM-times {♭A} {♭A} X (suc n) (mul (inv♭ n)) x)

      p2 : (n : ℕ) (x : coHom 1 ♭A X)
        → CM {♭A} {♭A} X (timesHom {♭A} {♭A} (suc n) (mul (inv♭ n))) x ≡ CM {♭A} {♭A} X (idH {♭A}) x
      p2 n x = CM≡ {♭A} {♭A} X (timesHom {♭A} {♭A} (suc n) (mul (inv♭ n))) (idH {♭A}) (mul-inv n) x

    H¹-div : (n : ℕ) (x : coHom 1 ♭A X)
      → times (coHomGr 1 ♭A X) (suc n) (CM {♭A} {♭A} X (mul (inv♭ n)) x) ≡ x
    H¹-div n x = p1 n x ∙ p2 n x ∙ CM-id {♭A} X x

    -- J(X) ⊆ H¹(X; ♭U(1)) is the image of fHom (card 118, `J≃im`). The group structure below is
    -- coHomGr 1 ♭U' X, the same group as card 118's H¹♭U X written through the alias ♭U'; the
    -- two are definitionally equal, but Agda 2.8 compares their records field by field, which
    -- does not finish, so elements are passed between them and structures are not.
    private
      ♭U' : AbGroup ℓ-zero
      ♭U' = ♭Ab U1ab

      ♭π' : AbGroupHom ♭A ♭U'
      ♭π' = ♭Hom πab

      fHom' : AbGroupHom (coHomGr 1 ♭A X) (coHomGr 1 ♭U' X)
      fHom' = CM {♭A} {♭U'} X ♭π' , makeIsGroupHom
        (ST.elim2 (λ _ _ → isProp→isSet (squash₂ _ _))
          λ a b → cong ∣_∣₂ (funExt λ x → inducedFun-EM-pres+ₖ {G' = ♭A} {H' = ♭U'} ♭π' 1 (a x) (b x)))

      q1 : (n : ℕ) (a : coHom 1 ♭A X)
        → times (coHomGr 1 ♭U' X) (suc n) (fst fHom' (div n a)) ≡ fst fHom' a
      q1 n a = times-ℤ (coHomGr 1 ♭U' X) (suc n) (fst fHom' (div n a))
        ∙ sym (homPresℤ· fHom' (div n a) (pos (suc n)))
        ∙ cong (fst fHom') (sym (times-ℤ (coHomGr 1 ♭A X) (suc n) (div n a)) ∙ H¹-div n a)

    -- **J(X) is divisible**
    J-div : (n : ℕ) (c : fst (H¹♭U X)) → isInIm (fHom X) c
      → ∥ Σ[ c' ∈ coHom 1 ♭U' X ] isInIm (fHom X) c' × (times (coHomGr 1 ♭U' X) (suc n) c' ≡ c) ∥₁
    J-div n c = PT.map λ (a , q) → fst fHom' (div n a)
      , ∣ div n a , refl ∣₁
      , q1 n a ∙ q
