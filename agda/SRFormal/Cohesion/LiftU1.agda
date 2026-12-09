{-# OPTIONS --cubical --safe --guardedness --cohesion -WnoUnsupportedIndexedMatch #-}
{-
  P2 Def 6.9 in cohesive form: R-valued lifts along BR → BU(1), and the winding read off them
  (card 210).

  A gauge transformation of C_N with values in the line R (in turns, 2π ↦ 1) is a map
  τ : ℤ → R with τ(j + N) = τ(j) + w for some integer w (`GaugeR`); w(τ) = τ_N − τ_0 is read off
  without choice (`windingR`, unique since ℤ → R is injective).

  For a state f : X → BU(1)_conn, `LiftR f` is the type of lifts of its bundle along
  Bπ : BR → BU(1). A lift of the trivial state f₀ is a map X → F₀ into the fibre of Bπ, and
  F₀ ≃ Bℤ ≃ S¹ ≃ ʃU(1); the winding map `wind : LiftR f₀ → π₀(X → ʃU(1))` is postcomposition
  with this equivalence. On C_N, π₀(LiftR f₀) ≅ ℤ by it (`π₀Lift≅ℤ`).

  Every Θ : GaugeR N gives a lift `liftθ m Θ` of f₀ over C_N (vertices to embase, the edge
  j → j+1 to the loop of the increment τ_{j+1} − τ_j, the homotopy to Bπ ∘ θ̃ ≡ embase from the
  vertex values), and the integer read off it is w(Θ) (`wind-liftθ`): the cohesive form of
  "the charge n is read off the lift, as the winding w(θ) = (θ_N − θ_0)/2π" (P3 Thm 4.9's
  proof, citing P2 Def 6.9). Its class in π₀(C_N → ʃU(1)) is that of the gauge transformation
  gN of winding w(Θ) (`wind-liftθ-class`).

  `HarmonicR`, under the ℚ-algebra hypothesis (ledger group (c)): the harmonic θ⁽ⁿ⁾_j = nj/N of
  the winding sector A⁽ⁿ⁾, in R, and the charge read off its lift is n, the winding of card 196's
  θ⁽ⁿ⁾ in ℚ.
-}
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Int as ℤ using (ℤ ; pos) renaming (_+_ to _+ℤ_)
open import Cubical.Data.FinData using (Fin ; zero ; suc ; weakenFin ; fromℕ ; toℕ)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_ ; distrℤ· ; homPresℤ·)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.CommRing
open import Cubical.HITs.S1 using (S¹ ; base ; loop ; intLoop ; intLoop-hom ; isGroupoidS¹ ; ΩS¹Isoℤ)
open import Cubical.HITs.S1.Properties using (isConnectedS¹)
open import Cubical.HITs.SetTruncation.Properties using (setTruncIso)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso ; isConnectedEM₁)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn ; connected-ΩEquiv→Equiv)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash ; emloop-comp ; emloop-1g)
open import Cubical.Tactics.CommRingSolver

open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.CycleGraph using (Cyc ; v ; e ; close ; Cyc≅S¹)
open import SRFormal.LargeGauge using (θ)
open import SRFormal.WindingConstructive using (winding ; θ⁽ⁿ⁾)

module SRFormal.Cohesion.LiftU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open import SRFormal.Cohesion.U1Group Rring char0 using (R ; G ; U1 ; ιhom ; ι-inj ; π ; ker≅ℤ)
open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU ; Bπ ; Bι ; F₀ ; Φ ; Bℤ≃∙F₀)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D using (BU1conn)
open import SRFormal.Cohesion.CircleU1 J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← using (ʃU1≃S¹)
open import SRFormal.Cohesion.Rebase J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭←
  using (ʃU1∙ ; θʃ ; charge-θʃ ; π₀Map-S¹-ʃU1≅ℤ ; π₀Map-Cyc-ʃU1≅ℤ)

open CommRingStr (snd Rring) using (0r ; 1r ; _·_ ; -_ ; _+_ ; is-set)

private
  ι : ℤ → R
  ι = fst ιhom

------------------------------------------------------------------------
-- P2 Def 6.9 with values in the line R (in turns: 2π ↦ 1)

IsLiftR : (N : ℕ) → (ℤ → R) → ℤ → Type
IsLiftR N τ w = (j : ℤ) → τ (j +ℤ pos N) ≡ τ j + ι w

GaugeR : ℕ → Type
GaugeR N = Σ[ τ ∈ (ℤ → R) ] ∥ Σ[ w ∈ ℤ ] IsLiftR N τ w ∥₁

WindingOfR : (N : ℕ) → (ℤ → R) → Type
WindingOfR N τ = Σ[ w ∈ ℤ ] τ (pos N) ≡ τ (pos 0) + ι w

isPropWindingOfR : (N : ℕ) (τ : ℤ → R) → isProp (WindingOfR N τ)
isPropWindingOfR N τ (w , r) (w' , r') =
  Σ≡Prop (λ _ → is-set _ _) (ι-inj w w' (GroupTheory.·CancelL G (τ (pos 0)) (sym r ∙ r')))

windingOfR : (N : ℕ) (θ : GaugeR N) → WindingOfR N (fst θ)
windingOfR N (τ , h) = PT.rec (isPropWindingOfR N τ)
  (λ (w , l) → w , cong τ (ℤ.pos0+ (pos N)) ∙ l (pos 0)) h

-- **w(θ) = (θ_N − θ_0)/2π**, by unique choice
windingR : (N : ℕ) → GaugeR N → ℤ
windingR N θ = fst (windingOfR N θ)

windingR-spec : (N : ℕ) (θ : GaugeR N) → fst θ (pos N) ≡ fst θ (pos 0) + ι (windingR N θ)
windingR-spec N θ = snd (windingOfR N θ)

------------------------------------------------------------------------
-- Lifts along BR → BU(1), and the winding map

-- the trivial state: the trivial bundle with the trivial connection
f₀ : (X : Type) → X → BU1conn
f₀ X _ = embase , refl

-- R-valued lifts of a state f along Bπ : BR → BU(1) (of its underlying bundle)
LiftR : {X : Type} → (X → BU1conn) → Type
LiftR {X} f = Σ[ θ̃ ∈ (X → BR) ] ((x : X) → Bπ (θ̃ x) ≡ fst (f x))

-- a lift of the trivial state is a map into the fibre F₀ of Bπ
toF₀ : {X : Type} → LiftR (f₀ X) → X → F₀
toF₀ (θ̃ , H) x = θ̃ x , H x

LiftR≅F₀ : (X : Type) → Iso (LiftR (f₀ X)) (X → F₀)
LiftR≅F₀ X = iso toF₀ (λ k → (λ x → fst (k x)) , (λ x → snd (k x))) (λ _ → refl) (λ _ → refl)

-- Bℤ → S¹
K : EM₁ ℤGroup → S¹
K = EM₁.rec' ℤGroup isGroupoidS¹ base intLoop (λ a b → sym (intLoop-hom a b))

-- F₀ ≃ Bℤ → S¹ ≃ ʃU(1)
Eʃ : F₀ → typ ʃU1∙
Eʃ = invEq ʃU1≃S¹ ∘ K ∘ invEq (fst Bℤ≃∙F₀)

-- **the winding map** LiftR(f₀) → π₀(X → ʃU(1))
wind : {X : Type} → LiftR (f₀ X) → ∥ (X → typ ʃU1∙) ∥₂
wind ℓ = ∣ Eʃ ∘ toF₀ ℓ ∣₂

-- on C_N, read as an integer
windℤ : (m : ℕ) → LiftR (f₀ (Cyc m)) → ℤ
windℤ m ℓ = Iso.fun (π₀Map-Cyc-ʃU1≅ℤ m) (wind ℓ)

------------------------------------------------------------------------
-- The gauge transformation of winding w on C_N, into ʃU(1)

gN : (m : ℕ) → ℤ → Cyc m → typ ʃU1∙
gN m w = θʃ w ∘ Iso.fun (Cyc≅S¹ m)

gN-class : (m : ℕ) (w : ℤ) → Iso.fun (π₀Map-Cyc-ʃU1≅ℤ m) ∣ gN m w ∣₂ ≡ w
gN-class m w = cong (λ f → Iso.fun π₀Map-S¹-ʃU1≅ℤ ∣ f ∣₂) (funExt λ x → cong (θʃ w) (Iso.rightInv (Cyc≅S¹ m) x))
             ∙ charge-θʃ w

------------------------------------------------------------------------
-- The lift of a Def 6.9 gauge transformation

private
  lemR : (a b d c : R) → a + b ≡ d + c → emloop {Group = G} a ∙ emloop b ≡ emloop d ∙ emloop c
  lemR a b d c q = sym (emloop-comp G a b) ∙ cong emloop q ∙ emloop-comp G d c

  lemR0 : (a b d : R) → a + b ≡ d + 0r → emloop {Group = G} a ∙ emloop b ≡ emloop d ∙ refl
  lemR0 a b d q = lemR a b d 0r q ∙ cong (emloop d ∙_) (emloop-1g G)

  lemU0 : (a b d : R) → π (a + b) ≡ π (d + 0r) → emloop {Group = U1} (π a) ∙ emloop (π b) ≡ emloop (π d) ∙ refl
  lemU0 a b d q = sym (emloop-comp U1 (π a) (π b)) ∙ cong emloop q ∙ emloop-comp U1 (π d) (π 0r)
                ∙ cong (emloop (π d) ∙_) (emloop-1g U1)

  arithE : (a b : R) → (b + (- a)) + (- b) ≡ (- a) + 0r
  arithE a b = solve! Rring

  arithC : (t0 tm iw : R) → ((t0 + iw) + (- tm)) + (- t0) ≡ (- tm) + iw
  arithC t0 tm iw = solve! Rring

  -- the fibre path (embase , refl) ≡ (embase , emloop (π r))
  path-r : (r : R) → Path F₀ (embase , refl) (embase , emloop (π r))
  path-r r = ΣPathP (sym (emloop r) , λ i j → emloop (π r) (j ∨ ~ i))

module _ (m : ℕ) (Θ : GaugeR (suc m)) where
  private
    N = suc m
    w = windingR N Θ

    τ : Fin (suc m) → R
    τ j = fst Θ (pos (toℕ j))

    θN : R
    θN = fst Θ (pos N)

    -- the increments θ_{j+1} − θ_j
    c : Fin m → R
    c j = τ (suc j) + (- τ (weakenFin j))

    cN : R
    cN = θN + (- τ (fromℕ m))

    -- the R-valued cocycle of θ on C_N
    θ̃ : Cyc m → BR
    θ̃ (v j) = embase
    θ̃ (e j i) = emloop (c j) i
    θ̃ (close i) = emloop cN i

    Hv : (j : Fin (suc m)) → Bπ embase ≡ embase
    Hv j = emloop (π (- τ j))

    eqC : cN + (- τ zero) ≡ (- τ (fromℕ m)) + ι w
    eqC = cong (λ t → (t + (- τ (fromℕ m))) + (- τ zero)) (windingR-spec N Θ) ∙ arithC (τ zero) (τ (fromℕ m)) (ι w)

    sqHE : (j : Fin m) → Square (Hv (weakenFin j)) (Hv (suc j)) (emloop (π (c j))) refl
    sqHE j = compPath→Square (lemU0 (c j) (- τ (suc j)) (- τ (weakenFin j))
      (cong π (arithE (τ (weakenFin j)) (τ (suc j)))))

    sqHC : Square (Hv (fromℕ m)) (Hv zero) (emloop (π cN)) refl
    sqHC = compPath→Square (lemU0 cN (- τ zero) (- τ (fromℕ m))
      (cong π eqC ∙ cong (λ u → GroupStr._·_ (snd U1) (π (- τ (fromℕ m))) u) (snd (Iso.fun ker≅ℤ w))))

    -- its trivialization in BU(1): the U(1)-valued gauge transformation g_j = e^{iθ_j}, inverted
    H : (x : Cyc m) → Bπ (θ̃ x) ≡ embase
    H (v j) = Hv j
    H (e j i) = sqHE j i
    H (close i) = sqHC i

  -- **the lift of θ** along BR → BU(1): a lift of the trivial state f₀
  liftθ : LiftR (f₀ (Cyc m))
  liftθ = θ̃ , H

  private
    -- the class of winding w in Bℤ: the loop emloop w on the closing edge
    cw : Cyc m → EM₁ ℤGroup
    cw (v j) = embase
    cw (e j i) = embase
    cw (close i) = emloop w i

    homV : (j : Fin (suc m)) → toF₀ liftθ (v j) ≡ Φ embase
    homV j = sym (path-r (- τ j))

    homE : (j : Fin m) → Square (homV (weakenFin j)) (homV (suc j)) (cong (toF₀ liftθ) (e j)) refl
    homE j = ΣSquareSet (λ y → emsquash (Bπ y) embase)
      (compPath→Square (lemR0 (c j) (- τ (suc j)) (- τ (weakenFin j)) (arithE (τ (weakenFin j)) (τ (suc j)))))

    homC : Square (homV (fromℕ m)) (homV zero) (cong (toF₀ liftθ) close) (cong Φ (emloop w))
    homC = ΣSquareSet (λ y → emsquash (Bπ y) embase)
      (compPath→Square (lemR cN (- τ zero) (- τ (fromℕ m)) (ι w) eqC))

    -- the lift is Φ ∘ cw: the fibre F₀ ≃ Bℤ sees exactly the winding
    hom : (x : Cyc m) → toF₀ liftθ x ≡ Φ (cw x)
    hom (v j) = homV j
    hom (e j i) = homE j i
    hom (close i) = homC i

    -- K ∘ cw is θ w on S¹, through C_N ≃ S¹
    kc : (x : Cyc m) → K (cw x) ≡ θ w (Iso.fun (Cyc≅S¹ m) x)
    kc (v j) = refl
    kc (e j i) = refl
    kc (close i) = refl

    wind-gN : wind liftθ ≡ ∣ gN m w ∣₂
    wind-gN = cong ∣_∣₂ (funExt λ x →
        cong Eʃ (hom x)
      ∙ cong (invEq ʃU1≃S¹ ∘ K) (retEq (fst Bℤ≃∙F₀) (cw x))
      ∙ cong (invEq ʃU1≃S¹) (kc x))

  -- **P2 Def 6.9, cohesive form**: the winding read off the lift of θ is w(θ) = (θ_N − θ_0)/2π
  wind-liftθ : windℤ m liftθ ≡ windingR N Θ
  wind-liftθ = cong (Iso.fun (π₀Map-Cyc-ʃU1≅ℤ m)) wind-gN ∙ gN-class m w

  -- and the lift's class in π₀(C_N → ʃU(1)) is that of the gauge transformation of winding w(θ)
  wind-liftθ-class : wind liftθ ≡ ∣ gN m (windingR N Θ) ∣₂
  wind-liftθ-class = wind-gN

------------------------------------------------------------------------
-- The lifts of the trivial state form a space whose components the winding labels

private
  congK : isEquiv {A = Path (EM₁ ℤGroup) embase embase} (cong K)
  congK = subst isEquiv (funExt λ q → cong (cong K) (Iso.leftInv (ΩEM₁Iso ℤGroup) q))
    (isoToIsEquiv (compIso (ΩEM₁Iso ℤGroup) (invIso ΩS¹Isoℤ)))

  S¹-Conn : Conn S¹
  S¹-Conn x y = PT.map2 (λ p q → sym p ∙ q) (isConnectedS¹ x) (isConnectedS¹ y)

-- Bℤ ≃ S¹
K≃ : EM₁ ℤGroup ≃ S¹
K≃ = K , connected-ΩEquiv→Equiv K embase (isConnected→Conn 0 (isConnectedEM₁ ℤGroup)) S¹-Conn congK

Eʃ≃ : F₀ ≃ typ ʃU1∙
Eʃ≃ = compEquiv (invEquiv (fst Bℤ≃∙F₀)) (compEquiv K≃ (invEquiv ʃU1≃S¹))

-- **π₀ of the lifts of the trivial state over C_N is ℤ, by the winding**
π₀Lift≅ℤ : (m : ℕ) → Iso ∥ LiftR (f₀ (Cyc m)) ∥₂ ℤ
π₀Lift≅ℤ m = compIso (setTruncIso (compIso (LiftR≅F₀ (Cyc m)) (codomainIso (equivToIso Eʃ≃))))
                     (π₀Map-Cyc-ʃU1≅ℤ m)

π₀Lift≅ℤ-wind : (m : ℕ) (ℓ : LiftR (f₀ (Cyc m))) → Iso.fun (π₀Lift≅ℤ m) ∣ ℓ ∣₂ ≡ windℤ m ℓ
π₀Lift≅ℤ-wind m ℓ = refl

------------------------------------------------------------------------
-- The harmonic gauge transformation θ⁽ⁿ⁾_j = n j / N in R (needs 1/N: R a ℚ-algebra)

module HarmonicR (qa : ℚAlgebra Rring) where
  open CommRingStr (snd Rring) using (·DistL+ ; ·IdL ; ·IdR)

  private
    module _ (m : ℕ) (n : ℤ) where
      r : R
      r = fst (qa m)

      δ : R
      δ = ι n · r

      ρ : GroupHom G G
      ρ = (λ x → x · δ) , makeIsGroupHom (λ x y → ·DistL+ x y δ)

      Nδ : pos (suc m) ℤ[ G ]· δ ≡ ι n
      Nδ = cong (pos (suc m) ℤ[ G ]·_) (sym (·IdL δ))
         ∙ sym (homPresℤ· ρ 1r (pos (suc m)))
         ∙ lem (ι (pos (suc m))) (ι n) r
         ∙ cong (ι n ·_) (snd (qa m)) ∙ ·IdR (ι n)
        where
        lem : (a b c : R) → a · (b · c) ≡ b · (a · c)
        lem a b c = solve! Rring

  τR⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → ℤ → R
  τR⁽ⁿ⁾ m n j = j ℤ[ G ]· δ m n

  τR⁽ⁿ⁾-lift : (m : ℕ) (n : ℤ) → IsLiftR (suc m) (τR⁽ⁿ⁾ m n) n
  τR⁽ⁿ⁾-lift m n j = distrℤ· G (δ m n) j (pos (suc m)) ∙ cong (τR⁽ⁿ⁾ m n j +_) (Nδ m n)

  -- **θ⁽ⁿ⁾ in R**, the gauge transformation of the winding sector A⁽ⁿ⁾ (P2 Thm 6.13)
  θR⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → GaugeR (suc m)
  θR⁽ⁿ⁾ m n = τR⁽ⁿ⁾ m n , ∣ n , τR⁽ⁿ⁾-lift m n ∣₁

  windingR-θ⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → windingR (suc m) (θR⁽ⁿ⁾ m n) ≡ n
  windingR-θ⁽ⁿ⁾ m n = refl


  -- **the charge read off the lift of θ⁽ⁿ⁾ is n**, as is the winding of card 196's θ⁽ⁿ⁾ in ℚ
  wind-θR⁽ⁿ⁾ : (m : ℕ) (n : ℤ) → windℤ m (liftθ m (θR⁽ⁿ⁾ m n)) ≡ n
  wind-θR⁽ⁿ⁾ m n = wind-liftθ m (θR⁽ⁿ⁾ m n)

  wind-θR⁽ⁿ⁾-ℚ : (m : ℕ) (n : ℤ) → windℤ m (liftθ m (θR⁽ⁿ⁾ m n)) ≡ winding (suc m) (θ⁽ⁿ⁾ m n)
  wind-θR⁽ⁿ⁾-ℚ m n = wind-θR⁽ⁿ⁾ m n
