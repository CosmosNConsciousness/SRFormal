{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  The delooped hexagon at U(1) (Stage 15, c5.2; card 116).

  With the form classifiers of card 109, d : U(1) → Λ¹ is a homomorphism of abelian groups, so it
  deloops in every degree: dₖ : K(U(1), k) → K(Λ¹, k). Put
      Y k := fib(dₖ),
  so that Y 1 ≃ BU(1)_conn (card 111: BU(1)_conn := fib(Bd)) and Ω Y (k+1) ≃ Y k. Thus
      B(BU(1)_conn) := Y 2,   B²(BU(1)_conn) := Y 3, …
  are crisp deloopings of BU(1)_conn as a higher group (the group structure is the tensor product
  of line bundles with connection). They use Λ¹ only.

  Then:
  • card 113's class sequences, for G = BU(1)_conn, are in bijection with the class groups of the
    hexagon one degree up (Deloop), compatibly with all six maps;
  • those groups are abelian, since the hexagon deloops once more;
  • so they form exact sequences of abelian groups, and they give an instance of the Agda mirror of
    Stage 6's `Hexagon` (Stage6Hexagon) for every test type X, whose Be is Being(X) =
    π₀(X → BU(1)_conn).
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathlEquiv ; compPathrEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit ; lCancel ; rCancel)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.HITs.SetQuotients as SQ using ([_] ; squash/)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM ; inducedFun-EM0ₖ ; EMFun-EM→ΩEM+1 ; EM≃ΩEM+1 ; EM→ΩEM+1 ; EM→ΩEM+1-0ₖ ; isConnectedEM)
open import Cubical.Homotopy.Connected using (isConnectedPath)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited
open import SRFormal.Cohesion.FibreGroups using (Ωfib ; Ωfib≃ ; rebase)
open import SRFormal.EMRecognition using (Conn ; isConnected→Conn)

module SRFormal.Cohesion.DeloopU1
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ♭crisp : ♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  (@♭ D : FormClassifiers.FormData Rring char0)
  where

open FormClassifiers Rring char0
open import SRFormal.Cohesion.U1Group Rring char0 using (U1)
open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
  using (Λ¹ ; Bd ; BU1conn)

------------------------------------------------------------------------
-- U(1) and Λ¹ as abelian groups, and d

U1-comm : (a b : fst U1) → GroupStr._·_ (snd U1) a b ≡ GroupStr._·_ (snd U1) b a
U1-comm = SQ.elimProp2 (λ _ _ → squash/ _ _) (λ a b → cong [_] (CommRingStr.+Comm (snd Rring) a b))

U1ab : AbGroup ℓ-zero
U1ab = Group→AbGroup U1 U1-comm

Λab : AbGroup ℓ-zero
Λab = LeftModule→AbGroup (FormData.Λ D 0)

dab : AbGroupHom U1ab Λab
dab = FormData.d₀ D

------------------------------------------------------------------------
-- The tower Y k = fib(dₖ : K(U(1),k) → K(Λ¹,k))

dk : (k : ℕ) → EM U1ab k → EM Λab k
dk k = inducedFun-EM dab k

-- (over the image of the base point, which is the base point: `inducedFun-EM0ₖ`)
Y : ℕ → Type
Y k = fiber (dk k) (dk k (0ₖ k))

y₀ : (k : ℕ) → Y k
y₀ k = 0ₖ k , refl

-- **Ω Y (k+2) ≃ Y (k+1)**: K(−, k+1) ≃ ΩK(−, k+2), naturally in the group (library)
opaque
 ΩY : (k : ℕ) → Y (suc k) ≃ Path (Y (suc (suc k))) (y₀ (suc (suc k))) (y₀ (suc (suc k)))
 ΩY k = Ωfib≃ (dk (suc k)) (dk (suc (suc k))) (0ₖ (suc k)) (0ₖ (suc (suc k)))
   (EM≃ΩEM+1 (suc k)) (EM≃ΩEM+1 (suc k))
   (cong (EM→ΩEM+1 (suc k)) (inducedFun-EM0ₖ (suc k)) ∙ EM→ΩEM+1-0ₖ (suc k))
   (λ x → EMFun-EM→ΩEM+1 (suc k) x)

------------------------------------------------------------------------
-- Y 1 ≃ BU(1)_conn  (card 111: BU(1)_conn := fib(Bd))

private
  d₁≡Bd : (x : EM₁ U1) → dk 1 x ≡ Bd x
  d₁≡Bd = EM₁.elimSet U1 (λ _ → emsquash _ _) refl (λ g i → refl)

Y₁≃BU1conn : Y 1 ≃ BU1conn
Y₁≃BU1conn = Σ-cong-equiv-snd (λ x → compPathlEquiv (sym (d₁≡Bd x)))

------------------------------------------------------------------------
-- Y (k+2) is connected

private
  EM-conn : {G : AbGroup ℓ-zero} (n : ℕ) → Conn (EM G (suc (suc n)))
  EM-conn n = isConnected→Conn (suc n) (isConnectedEM (suc (suc n)))

  ΩEM-conn : {G : AbGroup ℓ-zero} (n : ℕ) (x : EM G (suc (suc n))) → Conn (x ≡ x)
  ΩEM-conn n x = isConnected→Conn n (isConnectedPath (suc (suc n)) (isConnectedEM (suc (suc n))) x x)

module _ (n : ℕ) where
  private
    k = suc (suc n)

    base-case : (p : dk k (0ₖ k) ≡ dk k (0ₖ k)) → ∥ Path (Y k) (0ₖ k , p) (y₀ k) ∥₁
    base-case p = PT.map (cong (λ p → (0ₖ k , p))) (ΩEM-conn {G = Λab} n (0ₖ k) p refl)

    motive : (x : EM U1ab k) → 0ₖ k ≡ x → Type
    motive x _ = (p : dk k x ≡ dk k (0ₖ k)) → ∥ Path (Y k) (x , p) (y₀ k) ∥₁

    step : (x : EM U1ab k) (a : x ≡ 0ₖ k) → motive x (sym a)
    step x a = J motive base-case (sym a)

    to-base : (w : Y k) → ∥ w ≡ y₀ k ∥₁
    to-base w = PT.rec PT.squash₁ (λ a → step (fst w) a (snd w)) (EM-conn {G = U1ab} n (fst w) (0ₖ k))

  Y-conn : Conn (Y (suc (suc n)))
  Y-conn w w' = PT.rec2 PT.squash₁ (λ p q → ∣ p ∙ sym q ∣₁) (to-base w) (to-base w')

-- connectedness transfers along equivalences
Conn-equiv : {A B : Type} → A ≃ B → Conn B → Conn A
Conn-equiv e c x y = PT.map (λ p → sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y) (c (equivFun e x) (equivFun e y))

------------------------------------------------------------------------
-- Loops of a pointed equivalence

Ω≃ : {A B : Type} {a : A} {b : B} (e : A ≃ B) → equivFun e a ≡ b → (a ≡ a) ≃ (b ≡ b)
Ω≃ e p = compEquiv (congEquiv e) (compEquiv (compPathlEquiv (sym p)) (compPathrEquiv p))

Ω≃-pt : {A B : Type} {a : A} {b : B} (e : A ≃ B) (p : equivFun e a ≡ b) → equivFun (Ω≃ e p) refl ≡ refl
Ω≃-pt e p = cong (_∙ p) (sym (rUnit (sym p))) ∙ lCancel p

-- the inverse of a re-based ΩY, pointed
private
  ΩY⁻ : (k : ℕ) → Σ[ e ∈ Path (Y (suc (suc k))) (y₀ (suc (suc k))) (y₀ (suc (suc k))) ≃ Y (suc k) ] equivFun e refl ≡ y₀ (suc k)
  ΩY⁻ k = invEquiv (fst r) , sym (cong (invEq (fst r)) (snd r)) ∙ retEq (fst r) (y₀ (suc k))
    where r = rebase (y₀ (suc k)) (ΩY k)

------------------------------------------------------------------------
-- The pointed deloopings used below: Y 4 and its loop spaces

Y₄ : Type
Y₄ = Y 4

pt₄ : Y₄
pt₄ = y₀ 4

ΩY₄ : Type
ΩY₄ = pt₄ ≡ pt₄

Ω²Y₄ : Type
Ω²Y₄ = Path ΩY₄ refl refl

Ω³Y₄ : Type
Ω³Y₄ = Path Ω²Y₄ refl refl

private
  -- ΩY₄ ≃ Y 3 and Ω²Y₄ ≃ Y 2, pointed
  a₃ : Σ[ e ∈ ΩY₄ ≃ Y 3 ] equivFun e refl ≡ y₀ 3
  a₃ = ΩY⁻ 2

  a₂ : Σ[ e ∈ Ω²Y₄ ≃ Y 2 ] equivFun e refl ≡ y₀ 2
  a₂ = compEquiv (Ω≃ (fst a₃) (snd a₃)) (fst (ΩY⁻ 1))
     , cong (equivFun (fst (ΩY⁻ 1))) (Ω≃-pt (fst a₃) (snd a₃)) ∙ snd (ΩY⁻ 1)

conn₄ : Conn Y₄
conn₄ = Y-conn 2

connΩ₄ : Conn ΩY₄
connΩ₄ = Conn-equiv (fst a₃) (Y-conn 1)

connΩ²₄ : Conn Ω²Y₄
connΩ²₄ = Conn-equiv (fst a₂) (Y-conn 0)

-- **Ω³Y₄ ≃ BU(1)_conn**: Y 4 is a triple delooping of BU(1)_conn
Ω³Y₄≃BU1conn : Ω³Y₄ ≃ BU1conn
Ω³Y₄≃BU1conn = compEquiv (Ω≃ (fst a₂) (snd a₂)) (compEquiv (fst (ΩY⁻ 0)) Y₁≃BU1conn)

Ω³Y₄≃BU1conn-pt : equivFun Ω³Y₄≃BU1conn refl ≡ (embase , refl)
Ω³Y₄≃BU1conn-pt = cong (λ w → equivFun Y₁≃BU1conn (equivFun (fst (ΩY⁻ 0)) w)) (Ω≃-pt (fst a₂) (snd a₂))
  ∙ cong (equivFun Y₁≃BU1conn) (snd (ΩY⁻ 0)) ∙ ΣPathP (refl , sym (lUnit refl))
