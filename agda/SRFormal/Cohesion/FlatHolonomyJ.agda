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
open import SRFormal.Cohesion.FlatPath J♭crisp using (cong-ε-isEquiv)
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
