{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The modal fracture hexagon (Stage 14, c2; card 110). [My] = Myers, arXiv:2106.15390v2.

  [My] Theorem 2.4.2: "For a crisp ∞-group G, there is a modal fracture hexagon:

                    G∞ ─────────────→ g
             (−)♭ ↗     ↘ π       θ ↗     ↘ (−)ʃ
          ♭G∞             G               ʃg
             ♭π ↘     ↗ (−)♭  (−)ʃ ↘     ↗ ʃθ
                    ♭G ─────────────→ ʃG

  where θ : G → g is the infinitesimal remainder of G, the quotient G // ♭G, and π : G∞ → G is
  the universal (contractible) ∞-cover of G. Moreover,
    1. The middle diagonal sequences are fiber sequences.
    2. The top and bottom sequences are fiber sequences.
    3. Both squares are pullbacks.
  Furthermore, the homotopy type of g is a delooping of ♭G∞: ʃg = ♭BG∞."

  G is given by its delooping: a crisp, crisply pointed, 0-connected type BG, with G = Ω(BG, pt).
  • G∞ = fib((−)ʃ : G → ʃG) ([My] Def 2.2.5), BG∞ = fib((−)ʃ : BG → ʃBG) ([My] Prop 2.2.9);
  • g = fib((−)♭ : ♭BG → BG) and θ l = (pt♭ , l) ([My] Def 2.3.1).
  A fibre sequence A → B → C is an equivalence from A to the fibre of B → C over the base point,
  under which A → B is the projection. A square is a pullback when its canonical maps on fibres
  are equivalences (GoodFib `isInfCover` for ʃ-squares, FlatFib `δ` for ♭-squares).

  Axioms used: crisp Id-, ♭- and truncation-induction, and real cohesion in both directions (which
  gives [My]'s Unity of Opposites, Axiom 2, for ʃ = R-nullification; not taken as a parameter).
  The line enters only through ʃ: no ring axiom, Kock–Lawvere or form classifier is used.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Function using (_∘_ ; homotopyNatural)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit ; assoc ; lCancel)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.CommRing
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.Nullification

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.EMRecognition using (Conn)

module SRFormal.Cohesion.Hexagon
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ BG : Type)
  (@♭ pt : BG)
  (@♭ conn : Conn BG)
  where

open import SRFormal.Cohesion.FlatPath J♭crisp using (flat-path ; cong-ε-is-ε)
open import SRFormal.Cohesion.FlatConn J♭crisp ∥∥crisp using (♭-Conn)
open import SRFormal.Cohesion.FlatFib J♭crisp ♭crisp using (♭-discrete ; flat-fib ; δ ; flat-pullback)
open import SRFormal.Cohesion.GoodFib J♭crisp ∥∥crisp Rring r♭→ r♭←
  using (S ; ʃ ; ʃ-map ; φ ; isInfCover ; infCover ; shape-fibre ; fiberFst)

------------------------------------------------------------------------
-- Discreteness: Unity of Opposites for ʃ = R-nullification

-- a null type is its own shape
∣∣-equiv : {X : Type} → isNull S X → X ≃ ʃ X
∣∣-equiv nX = isoToEquiv (iso ∣_∣ (rec nX (λ x → x))
  (elim (λ _ → isNull≡ (isNull-Null S)) (λ _ → refl)) (λ _ → refl))

-- [My] Axiom 2 (Unity of Opposites), one direction: a crisp ʃ-modal type is crisply discrete
UoO : {@♭ X : Type} → isNull S X → isEquiv (ε {A = X})
UoO {X} nX = r♭← X nX

-- for crisp A, ♭A is discrete ([Sh] Thm 6.18 and R♭)
♭-null : (@♭ A : Type) → isNull S (♭ A)
♭-null A = r♭→ (♭ A) ♭-discrete

------------------------------------------------------------------------
-- The objects and maps of the hexagon

G : Type
G = pt ≡ pt

-- the universal ∞-cover ([My] Def 2.2.5)
-- the shape units of G and BG
σG : G → ʃ G
σG = ∣_∣

σBG : BG → ʃ BG
σBG = ∣_∣

G∞ : Type
G∞ = fiber σG ∣ refl ∣

π∞ : G∞ → G
π∞ = fst

BG∞ : Type
BG∞ = fiber σBG ∣ pt ∣

-- the infinitesimal remainder ([My] Def 2.3.1)
g : Type
g = fiber (ε {A = BG}) pt

g₀ : g
g₀ = con pt , refl

θ : G → g
θ l = con pt , l

♭π : ♭ G∞ → ♭ G
♭π = ♭-map π∞

-- the bottom maps
σε : ♭ G → ʃ G
σε u = ∣ ε u ∣

ʃθ : ʃ G → ʃ g
ʃθ = ʃ-map θ

------------------------------------------------------------------------
-- 1. The middle diagonal sequences are fibre sequences

-- G∞ → G → ʃG: by definition
diag-G∞ : fiber σG ∣ refl ∣ ≡ G∞
diag-G∞ = refl

-- ♭G → G → g ([My] Lemma 2.3.7 over θ refl): fib_θ(pt♭ , p) ≃ (pt♭ = pt♭) ≃ ♭G
private
  -- the paths l over a, with endpoint p, form a singleton
  lift-contr : {u : ♭ BG} (a : con pt ≡ u) (p : ε u ≡ pt)
    → isContr (Σ[ l ∈ pt ≡ pt ] PathP (λ i → ε (a i) ≡ pt) l p)
  lift-contr = J (λ u a → (p : ε u ≡ pt) → isContr (Σ[ l ∈ pt ≡ pt ] PathP (λ i → ε (a i) ≡ pt) l p))
    (λ p → isContrSingl' p)
    where
    isContrSingl' : {A : Type} (p : A) → isContr (Σ[ l ∈ A ] l ≡ p)
    isContrSingl' p = (p , refl) , λ (l , q) i → q (~ i) , λ j → q (~ i ∨ j)

  fibθ-loops : (p : pt ≡ pt) → fiber θ (con pt , p) ≃ (con pt ≡ con pt)
  fibθ-loops p = isoToEquiv (iso
    (λ (l , r) → cong fst r)
    (λ a → fst (fst (lift-contr a p)) , ΣPathP (a , snd (fst (lift-contr a p))))
    (λ a → refl)
    (λ (l , r) → λ i → fst (snd (lift-contr (cong fst r) p) (l , cong snd r) i)
                      , ΣPathP (cong fst r , snd (snd (lift-contr (cong fst r) p) (l , cong snd r) i))))

  -- a path over a, from l to s, gives l ≡ ap (−)♭ a ∙ s
  over : {u : ♭ BG} (a : con pt ≡ u) {l : pt ≡ pt} {s : ε u ≡ pt}
    → PathP (λ i → ε (a i) ≡ pt) l s → l ≡ cong ε a ∙ s
  over = J (λ u a → {l : pt ≡ pt} {s : ε u ≡ pt} → PathP (λ i → ε (a i) ≡ pt) l s → l ≡ cong ε a ∙ s)
    (λ q → q ∙ lUnit _)

-- the fibre of θ over θ refl is ♭G
fibθ : fiber θ g₀ ≃ ♭ G
fibθ = compEquiv (fibθ-loops refl) (isoToEquiv (flat-path pt pt))

-- under which the projection to G is (−)♭
fibθ-ε : (w : fiber θ g₀) → fst w ≡ ε (equivFun fibθ w)
fibθ-ε (l , r) = lem ∙ cong-ε-is-ε pt pt (cong fst r)
  where
  -- r : (pt♭ , l) ≡ (pt♭ , refl) gives l ≡ ap (−)♭ (ap fst r)
  lem : l ≡ cong ε (cong fst r)
  lem = over (cong fst r) (cong snd r) ∙ sym (rUnit _)

------------------------------------------------------------------------
-- 3. Both squares are pullbacks

-- the right square: θ is an ∞-cover ([My] Prop 2.3.11), its fibres being merely ♭G
private
  ♭G-null : isNull S (♭ G)
  ♭G-null = ♭-null G

  fibθ-mere : (t : g) → ∥ fiber θ t ≃ ♭ G ∥₁
  fibθ-mere (T , p) = PT.map (λ c → J (λ T c → (p : ε T ≡ pt) → fiber θ (T , p) ≃ ♭ G)
                                      (λ p → compEquiv (fibθ-loops p) (isoToEquiv (flat-path pt pt))) c p)
                             (♭-Conn conn (con pt) T)

right-square : isInfCover θ
right-square = infCover (♭ G) ♭G-null θ fibθ-mere

-- the left square: the ♭-naturality square of π∞ ([My] Prop 2.2.7)
private
  fibπ-null : (x : G) → isNull S (fiber π∞ x)
  fibπ-null x = equivPreservesIsNull e n
    where
    e : Path (ʃ G) ∣ x ∣ ∣ refl ∣ ≃ fiber π∞ x
    e = invEquiv (fiberFst (λ (l : G) → Path (ʃ G) ∣ l ∣ ∣ refl ∣) x)
    nʃG : isNull S (ʃ G)
    nʃG = isNull-Null S
    n : isNull S (Path (ʃ G) ∣ x ∣ ∣ refl ∣)
    n = isNull≡ nʃG

left-square : (u : ♭ G) → isEquiv (δ π∞ u)
left-square = flat-pullback π∞ (λ x → UoO (fibπ-null x))

------------------------------------------------------------------------
-- 2. The top and bottom sequences are fibre sequences

-- ♭ of a fibre of a map into a crisp discrete type
module _ {@♭ X Z : Type} (@♭ f : X → Z) (@♭ nZ : isNull S Z) (@♭ z : Z) where

  flat-fib-discrete : ♭ (fiber f z) ≃ fiber (f ∘ ε) z
  flat-fib-discrete =
    compEquiv (flat-fib f z)
    (compEquiv (Σ-cong-equiv-snd (λ u → _ , isEquivCong (ε , UoO nZ)))
               (Σ-cong-equiv-snd (λ u → compPathlEquiv (sym (ε-natural f u)))))

private
  nʃG : isNull S (ʃ G)
  nʃG = isNull-Null S

  nʃBG : isNull S (ʃ BG)
  nʃBG = isNull-Null S

  -- transport in a family of fibres does not move the point upstairs
  subst-fiber-fst : {A B : Type} (f : A → B) {b b' : B} (p : b ≡ b') (y : fiber f b)
    → fst (subst (fiber f) p y) ≡ fst y
  subst-fiber-fst f p y = J (λ b' p → fst (subst (fiber f) p y) ≡ fst y) (cong fst (transportRefl y)) p

-- the bottom sequence at ♭G: ♭G∞ → ♭G → ʃG, with the map ♭π
bottom-♭G : ♭ G∞ ≃ fiber σε ∣ refl ∣
bottom-♭G = flat-fib-discrete σG nʃG ∣ refl ∣

bottom-♭π : (v : ♭ G∞) → fst (equivFun bottom-♭G v) ≡ ♭π v
bottom-♭π = ♭-ind (λ v → fst (equivFun bottom-♭G v) ≡ ♭π v) (λ w → refl)

-- the bottom sequence at ʃG: ♭G → ʃG → ʃg, with the map (−)ʃ ∘ (−)♭ (from the right square)
bottom-ʃG : fiber ʃθ ∣ g₀ ∣ ≃ ♭ G
bottom-ʃG = compEquiv (invEquiv (φ θ g₀ , right-square g₀)) fibθ

bottom-σε : (w : fiber ʃθ ∣ g₀ ∣) → fst w ≡ σε (equivFun bottom-ʃG w)
bottom-σε w = cong fst (sym (secEq (φ θ g₀ , right-square g₀) w)) ∙ cong ∣_∣ (fibθ-ε v)
  where
  v : fiber θ g₀
  v = invEq (φ θ g₀ , right-square g₀) w

-- the top sequence: ♭G∞ → G∞ → g, with the map (−)♭ (pasting the left square on ♭G → G → g)
private
  s1 : fiber (θ ∘ π∞) g₀ ≃ (Σ[ w ∈ fiber θ g₀ ] fiber π∞ (fst w))
  s1 = isoToEquiv (iso (λ (x , r) → (π∞ x , r) , (x , refl))
    (λ ((l , r) , (x , q)) → x , cong θ q ∙ r)
    (λ ((l , r) , (x , q)) → J (λ l q → (r : θ l ≡ g₀) → Path (Σ[ w ∈ fiber θ g₀ ] fiber π∞ (fst w))
                                   ((π∞ x , cong θ q ∙ r) , (x , refl)) ((l , r) , (x , q)))
                               (λ r → λ i → (π∞ x , lUnit r (~ i)) , (x , refl)) q r)
    (λ (x , r) i → x , lUnit r (~ i)))

  s2 : (Σ[ w ∈ fiber θ g₀ ] fiber π∞ (fst w)) ≃ (Σ[ u ∈ ♭ G ] fiber π∞ (ε u))
  s2 = Σ-cong-equiv fibθ (λ w → pathToEquiv (cong (fiber π∞) (fibθ-ε w)))

  s3 : (Σ[ u ∈ ♭ G ] fiber π∞ (ε u)) ≃ (Σ[ u ∈ ♭ G ] fiber ♭π u)
  s3 = Σ-cong-equiv-snd (λ u → invEquiv (δ π∞ u , left-square u))

  s4 : (Σ[ u ∈ ♭ G ] fiber ♭π u) ≃ ♭ G∞
  s4 = isoToEquiv (iso (λ (u , v , q) → v) (λ v → ♭π v , v , refl)
    (λ v → refl) (λ (u , v , q) i → q i , v , λ j → q (i ∧ j)))

top : fiber (θ ∘ π∞) g₀ ≃ ♭ G∞
top = compEquiv s1 (compEquiv s2 (compEquiv s3 s4))

top-ε : (w : fiber (θ ∘ π∞) g₀) → ε (equivFun top w) ≡ fst w
top-ε (x , r) =
  cong fst (secEq (δ π∞ u , left-square u) z) ∙ subst-fiber-fst π∞ (fibθ-ε (π∞ x , r)) (x , refl)
  where
  u : ♭ G
  u = equivFun fibθ (π∞ x , r)
  z : fiber π∞ (ε u)
  z = transport (cong (fiber π∞) (fibθ-ε (π∞ x , r))) (x , refl)

------------------------------------------------------------------------
-- ʃg = ♭BG∞

-- [My] Lemma 2.4.1 for (−)♭ : ♭BG → BG, and ♭ of the fibre of the shape unit of BG
ʃg≃♭BG∞ : ʃ g ≃ ♭ BG∞
ʃg≃♭BG∞ =
  compEquiv (invEquiv (shape-fibre (ε {A = BG}) pt conn))
  (compEquiv (invEquiv (Σ-cong-equiv-fst {B = λ z → ʃ-map (ε {A = BG}) z ≡ ∣ pt ∣} (∣∣-equiv (♭-null BG))))
             (invEquiv (flat-fib-discrete σBG nʃBG ∣ pt ∣)))

-- the top sequence at g: G∞ → g → ʃg (P1 eq. (fibq), fib(q) ≃ Π_dR), from the right square:
-- the vertical fibres of a pullback square agree
σg : g → ʃ g
σg = ∣_∣

module _ where
  -- the gap map G → g ×_{ʃg} ʃG, as the total map of the fibrewise maps φ θ (public: card 115)
  P : Type
  P = Σ[ b ∈ g ] fiber ʃθ ∣ b ∣

  gap : G ≃ P
  gap = compEquiv α (Σ-cong-equiv-snd (λ b → φ θ b , right-square b))
    where
    α : G ≃ Σ g (fiber θ)
    α = isoToEquiv (iso (λ a → θ a , a , refl) (λ (b , a , q) → a)
      (λ (b , a , q) → ΣPathP (q , ΣPathP (refl , λ i j → q (i ∧ j)))) (λ _ → refl))

  proj : P → ʃ G
  proj (b , c' , q) = c'

  fiber-proj : (c : ʃ G) → fiber proj c ≃ fiber σg (ʃθ c)
  fiber-proj c = isoToEquiv (iso
    (λ ((b , c' , q) , r) → b , sym q ∙ cong ʃθ r)
    (λ (b , s) → (b , c , sym s) , refl)
    (λ (b , s) → ΣPathP (refl , sym (rUnit s)))
    (λ ((b , c' , q) , r) → J (λ c r → Path (fiber proj c)
                                          ((b , c , sym (sym q ∙ cong ʃθ r)) , refl) ((b , c' , q) , r))
                              (λ i → (b , c' , sym (rUnit (sym q) (~ i))) , refl) r))

-- **the top sequence at g**: fib((−)ʃ : g → ʃg) ≃ G∞, with the map θ ∘ π∞
top-g : G∞ ≃ fiber σg ∣ g₀ ∣
top-g = compEquiv (Σ-cong-equiv-fst {B = λ a → proj a ≡ ∣ refl ∣} gap) (fiber-proj ∣ refl ∣)

top-g-θ : (x : G∞) → fst (equivFun top-g x) ≡ θ (π∞ x)
top-g-θ x = refl

------------------------------------------------------------------------
-- Consequences used at U(1) (card 112)

-- Ω(ʃg) ≃ ♭G∞: the top sequence, looped once
Ωʃg≃♭G∞ : Path (ʃ g) ∣ g₀ ∣ ∣ g₀ ∣ ≃ ♭ G∞
Ωʃg≃♭G∞ =
  compEquiv (invEquiv (fiberFst (λ t → σg t ≡ ∣ g₀ ∣) g₀))
  (compEquiv (invEquiv (Σ-cong-equiv-fst {B = λ w → fst w ≡ g₀} top-g)) top)

private
  over' : {u : ♭ BG} (a : con pt ≡ u) {l : pt ≡ pt} {s : ε u ≡ pt}
    → PathP (λ i → ε (a i) ≡ pt) l s → l ≡ cong ε a ∙ s
  over' = J (λ u a → {l : pt ≡ pt} {s : ε u ≡ pt} → PathP (λ i → ε (a i) ≡ pt) l s → l ≡ cong ε a ∙ s)
    (λ q → q ∙ lUnit _)

  cancelR : {x y z : BG} {q q' : x ≡ y} (s : y ≡ z) → q ∙ s ≡ q' ∙ s → q ≡ q'
  cancelR {q = q} {q'} s h = J (λ z s → (h : q ∙ s ≡ q' ∙ s) → q ≡ q') (λ h → rUnit q ∙ h ∙ sym (rUnit q')) s h

-- if BG is a groupoid and (−)♭ : ♭G → G is injective, the infinitesimal remainder g is a set
module _ (gpd : (x y : BG) → isSet (x ≡ y)) (ε-inj : (a b : ♭ G) → ε a ≡ ε b → a ≡ b) where

  private
    congε-inj : (a b : con pt ≡ con pt) → cong ε a ≡ cong ε b → a ≡ b
    congε-inj a b p = isoFunInjective (flat-path pt pt) a b
      (ε-inj _ _ (sym (cong-ε-is-ε pt pt a) ∙ p ∙ cong-ε-is-ε pt pt b))

    base-prop : (p p' : pt ≡ pt) → isProp (Path g (con pt , p) (con pt , p'))
    base-prop p p' = isOfHLevelRetractFromIso 1 (invIso ΣPathIsoPathΣ) λ (a , r) (b , r') →
      Σ≡Prop (λ c → isOfHLevelPathP' 1 (gpd _ _) _ _)
        (congε-inj a b (cancelR p' (sym (over' a r) ∙ over' b r')))

  isSet-g : isSet g
  isSet-g (T , p) (T' , p') = PT.rec2 isPropIsProp
    (λ c c' → J (λ T c → (p : ε T ≡ pt) → isProp (Path g (T , p) (T' , p')))
      (λ p → J (λ T' c' → (p' : ε T' ≡ pt) → isProp (Path g (con pt , p) (T' , p'))) (base-prop p) c' p')
      c p)
    (♭-Conn conn (con pt) T) (♭-Conn conn (con pt) T')

  -- **q = (−)ʃ : g → ʃg has no section**, unless ♭G∞ is a proposition
  no-section : ¬ isProp (♭ G∞) → ¬ (Σ[ s ∈ (ʃ g → g) ] ((y : ʃ g) → σg (s y) ≡ y))
  no-section notProp (s , H) = notProp (isOfHLevelRespectEquiv 1 Ωʃg≃♭G∞ Ωprop)
    where
    y₀ : ʃ g
    y₀ = ∣ g₀ ∣
    all-refl : (ℓ : y₀ ≡ y₀) → ℓ ≡ refl
    all-refl ℓ = lUnit ℓ ∙ cong (_∙ ℓ) (sym (lCancel (H y₀))) ∙ sym (assoc _ _ _)
      ∙ cong (sym (H y₀) ∙_) (homotopyNatural H ℓ ∙ cong (_∙ H y₀) flat ∙ sym (lUnit _)) ∙ lCancel (H y₀)
      where
      flat : cong (σg ∘ s) ℓ ≡ refl
      flat = cong (cong σg) (isSet-g _ _ (cong s ℓ) refl)
    Ωprop : isProp (y₀ ≡ y₀)
    Ωprop ℓ ℓ' = all-refl ℓ ∙ sym (all-refl ℓ')

------------------------------------------------------------------------
-- [My] Prop 2.3.8: g is infinitesimal, ♭g = ∗

private
  -- ♭((−)♭) agrees with the counit of ♭BG, so it is an equivalence
  ♭ε≡ε : (v : ♭ (♭ BG)) → ♭-map ε v ≡ ε v
  ♭ε≡ε = ♭-ind (λ v → ♭-map ε v ≡ ε v) (fst (♭crisp (λ w → con (ε w) ≡ w) (λ x → refl)))

  ♭ε-isEquiv : isEquiv (♭-map (ε {A = BG}))
  ♭ε-isEquiv = subst isEquiv (sym (funExt ♭ε≡ε)) ♭-discrete

♭g-contr : isContr (♭ g)
♭g-contr = isOfHLevelRespectEquiv 0 (invEquiv (flat-fib (ε {A = BG}) pt))
  (equiv-proof ♭ε-isEquiv (con pt))

-- **P1 §3.3.2: q = (−)ʃ : g → ʃg has no section as a morphism unless ʃg is trivial.** A crisp
-- section factors through ♭g = ∗.
no-crisp-section : (@♭ h : ʃ g → g) → ((y : ʃ g) → σg (h y) ≡ y) → isContr (ʃ g)
no-crisp-section h H = σg (ε c) , λ y → cong σg (cong ε (snd ♭g-contr (♭-map h (invEq eʃ y)))) ∙ through y
  where
  c : ♭ g
  c = fst ♭g-contr
  eʃ : ♭ (ʃ g) ≃ ʃ g
  eʃ = ε , UoO (isNull-Null S)
  -- every y is σg (h y) = σg (ε (♭h v)) for v = (−)♭⁻¹ y
  through : (y : ʃ g) → σg (ε (♭-map h (invEq eʃ y))) ≡ y
  through y = cong σg (ε-natural h (invEq eʃ y)) ∙ H _ ∙ secEq eʃ y
