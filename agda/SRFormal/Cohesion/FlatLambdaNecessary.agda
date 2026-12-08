{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  ♭Λ¹ = ∗ is necessary for the (d) rows that use `Infinitesimal` (item 3 after the review of
  #59–#63; card 199). [My] = Myers, arXiv:2106.15390v2; [Sh] = Shulman, arXiv:1509.07584v3.

  Four counted rows use the cited hypothesis `Infinitesimal` (♭Λᵏ = ∗) of the form classifiers:
  r120 (P1 §3.1.2, the U(1) clause), r122 (P1 §3.3.1, J(X)), r126 (P1 Lem coefficient-truncated)
  and r131 (P1 Rem flat-vs-charge). Each goes through one of
    (B)  ♭BR_conn ≃ K(♭ℝ, 1)          (FlatHolonomyJ, step (B); r120, r122),
    ΓÊ   ♭BU(1)_conn ≃ K(♭U(1), 1)    (CoefficientTruncated.ΓÊ≃B♭U; r126, and r131 through it).
  Here, for every crisp form data D with d₀ ∘ ε = 0 (the second clause of `LongExact`, exactness
  at U(1) in one direction), each of these conclusions implies ♭Λ¹ = ∗:

  • `flatΛ¹-of-connected`, `flatΛ¹-of-connectedR`: if ♭BU(1)_conn (resp. ♭BR_conn) is connected,
    then ♭Λ¹ is contractible. A crisp connection ω on the trivial bundle is a point of
    BU(1)_conn; a crisp path from it to the trivial connection is ([Sh] Thm 6.1, `flat-path`) a
    crisp gauge transformation u with ω = d₀ u, and d₀ u = d₀ ((u♭)) = 0.
  • `flatΛ¹-of-ΓÊ`, `flatΛ¹-of-B`: the same from ♭BU(1)_conn ≃ K(H, 1), ♭BR_conn ≃ K(H, 1), any H.
  • `flatΛ¹-of-constant-classes`: the same if every constant loop S¹ → ♭BU(1)_conn lies in the
    class of the constant loop at the base point, as it does when the classes are detected by
    holonomy (r131: constant loops have trivial holonomy).

  So, given exactness at U(1), the hypothesis `Infinitesimal` cannot be dropped from these rows:
  at n = 0 it follows from their conclusions. The counterexample: the form data D₀ with
  Λᵏ = ℝ, d₀ = 0 and d = 0 satisfies d₀ ∘ ε = 0 but ♭Λ¹ = ♭ℝ is not contractible (0 ≠ 1, by
  characteristic 0), so `no-ΓÊ-D₀`, `no-B-D₀`: ♭BU(1)_conn and ♭BR_conn are not K(H, 1) for D₀.
  D₀ is not exact at U(1) in the other direction, so it is not a model of `FormResolution`; the
  necessity theorems are the precise statement.
-}
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit ; rUnit)
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ ; pos ; injPos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.FinData using (Fin ; zero)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.Algebra.Module.Instances.FinVec using (FinVecLeftModule)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.SetTruncation.Properties using (PathIdTrunc₀Iso)
open import Cubical.HITs.S1 using (S¹ ; base)
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁ ; embase ; emloop ; emsquash)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso)

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms
open import SRFormal.Cohesion.Cited

module SRFormal.Cohesion.FlatLambdaNecessary
  (@♭ J♭crisp : J♭Crisp)
  (@♭ ∥∥crisp : ∥∥Crisp)
  (@♭ S¹crisp : S¹Crisp J♭crisp)
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  (@♭ r♭→ : R♭→ Rring)
  (@♭ r♭← : R♭← Rring)
  where

open FormClassifiers Rring char0
open import SRFormal.Cohesion.U1Group Rring char0 using (U1 ; G ; π)
open import SRFormal.Cohesion.U1Fibre Rring char0 using (BR ; BU ; Bπ)
open import SRFormal.Cohesion.FlatPath J♭crisp using (flat-path ; con≡)
import SRFormal.Cohesion.BU1Conn as BU1ConnM

private
  U : Type
  U = fst U1

  -- a path in a fibre, read off on the second component
  snd-path : {A B : Type} (f : A → B) {b : B} {x y : fiber f b} (q : x ≡ y)
    → snd x ≡ cong f (cong fst q) ∙ snd y
  snd-path f {x = x} = J (λ y q → snd x ≡ cong f (cong fst q) ∙ snd y) (lUnit (snd x))

  -- any two points of K(H, 1) are merely equal
  EM₁-merely : {H : Group ℓ-zero} (x y : EM₁ H) → ∥ x ≡ y ∥₁
  EM₁-merely {H} x y = PT.map2 (λ p q → p ∙ sym q) (to-base x) (to-base y)
    where
    to-base : (z : EM₁ H) → ∥ z ≡ embase ∥₁
    to-base = EM₁.elimProp H (λ _ → squash₁) ∣ refl ∣₁

  connected-of-≃ : {X : Type} {H : Group ℓ-zero} → X ≃ EM₁ H → (x y : X) → ∥ x ≡ y ∥₁
  connected-of-≃ e x y = PT.map (invEq (congEquiv e)) (EM₁-merely (equivFun e x) (equivFun e y))

module _ (@♭ D : FormData) where

  open import SRFormal.Cohesion.BU1Conn J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D
    using (Λ¹ ; Bd ; BU1conn)

  private
    0Λ : L D 0
    0Λ = 0L D 0

    isSetΛ : isSet (L D 0)
    isSetΛ = LeftModuleStr.is-set (snd (FormData.Λ D 0))

    -- the loop of K(Λ¹, 1) at ω, and back
    unloop : Path (EM₁ Λ¹) embase embase → L D 0
    unloop = Iso.fun (ΩEM₁Iso Λ¹)

    unloop-loop : (ω : L D 0) → unloop (emloop ω) ≡ ω
    unloop-loop = Iso.rightInv (ΩEM₁Iso Λ¹)

  -- BR_conn as in FlatHolonomyJ (A)
  BRconn : Type
  BRconn = Σ[ y ∈ BR ] Bd (Bπ y) ≡ embase

  -- the trivial bundle with the connection ω, and with the trivial connection
  pt : L D 0 → BU1conn
  pt ω = embase , emloop ω

  b₀ : BU1conn
  b₀ = embase , refl

  ptR : L D 0 → BRconn
  ptR ω = embase , emloop ω

  r₀ : BRconn
  r₀ = embase , refl

  module _ (@♭ flat-d₀ : (a : ♭ U) → d₀fun D (ε a) ≡ 0Λ) where

    -- a crisp path pt ω ≡ b₀ is a crisp gauge transformation u with ω = d₀ u, and d₀ u = 0
    core : (@♭ ω : L D 0) (@♭ r : pt ω ≡ b₀) → ω ≡ 0Λ
    core ω r =
      sym (unloop-loop ω)
      ∙ cong unloop (snd-path Bd r ∙ sym (rUnit _)
                     ∙ cong (cong Bd) (sym (Iso.leftInv (ΩEM₁Iso U1) (cong fst r))))
      ∙ unloop-loop (d₀fun D u)
      ∙ flat-d₀ (con u)
      where
      u : U
      u = Iso.fun (ΩEM₁Iso U1) (cong fst r)

    coreR : (@♭ ω : L D 0) (@♭ r : ptR ω ≡ r₀) → ω ≡ 0Λ
    coreR ω r =
      sym (unloop-loop ω)
      ∙ cong unloop (snd-path (λ y → Bd (Bπ y)) r ∙ sym (rUnit _)
                     ∙ cong (cong (λ y → Bd (Bπ y))) (sym (Iso.leftInv (ΩEM₁Iso G) (cong fst r))))
      ∙ unloop-loop (d₀fun D (π v))
      ∙ flat-d₀ (con (π v))
      where
      v : fst G
      v = Iso.fun (ΩEM₁Iso G) (cong fst r)

    zero-of-path : (@♭ ω : L D 0) → con (pt ω) ≡ con b₀ → ω ≡ 0Λ
    zero-of-path ω q = ♭-ind (λ _ → ω ≡ 0Λ) (λ r → core ω r) (Iso.fun (flat-path (pt ω) b₀) q)

    zero-of-pathR : (@♭ ω : L D 0) → con (ptR ω) ≡ con r₀ → ω ≡ 0Λ
    zero-of-pathR ω q = ♭-ind (λ _ → ω ≡ 0Λ) (λ r → coreR ω r) (Iso.fun (flat-path (ptR ω) r₀) q)

    -- every crisp element of Λ¹ is 0, hence ♭Λ¹ = ∗
    private
      contr-of-zero : (@♭ z : (@♭ ω : L D 0) → ω ≡ 0Λ) → isContr (♭ (L D 0))
      contr-of-zero z = con 0Λ , ♭-ind (λ x → con 0Λ ≡ x) (λ ω → con≡ (sym (z ω)))

    -- ♭BU(1)_conn connected ⇒ ♭Λ¹ = ∗
    flatΛ¹-of-connected : (@♭ conn : (x y : ♭ BU1conn) → ∥ x ≡ y ∥₁) → isContr (♭ (L D 0))
    flatΛ¹-of-connected conn = contr-of-zero
      (λ ω → PT.rec (isSetΛ _ _) (zero-of-path ω) (conn (con (pt ω)) (con b₀)))

    -- ♭BR_conn connected ⇒ ♭Λ¹ = ∗
    flatΛ¹-of-connectedR : (@♭ conn : (x y : ♭ BRconn) → ∥ x ≡ y ∥₁) → isContr (♭ (L D 0))
    flatΛ¹-of-connectedR conn = contr-of-zero
      (λ ω → PT.rec (isSetΛ _ _) (zero-of-pathR ω) (conn (con (ptR ω)) (con r₀)))

    -- r126 (CoefficientTruncated.ΓÊ≃B♭U): ♭BU(1)_conn ≃ K(H, 1) ⇒ ♭Λ¹ = ∗
    flatΛ¹-of-ΓÊ : {@♭ H : Group ℓ-zero} (@♭ e : ♭ BU1conn ≃ EM₁ H) → isContr (♭ (L D 0))
    flatΛ¹-of-ΓÊ e = flatΛ¹-of-connected (connected-of-≃ e)

    -- r120, r122 (FlatHolonomyJ, step (B)): ♭BR_conn ≃ K(H, 1) ⇒ ♭Λ¹ = ∗
    flatΛ¹-of-B : {@♭ H : Group ℓ-zero} (@♭ e : ♭ BRconn ≃ EM₁ H) → isContr (♭ (L D 0))
    flatΛ¹-of-B e = flatΛ¹-of-connectedR (connected-of-≃ e)

    -- r131 (FlatOutputU1.flat-output-classes): if the constant loops all lie in the class of
    -- the constant loop at the base point, then ♭Λ¹ = ∗
    flatΛ¹-of-constant-classes :
      (@♭ cls : (x : ♭ BU1conn) → Path ∥ (S¹ → ♭ BU1conn) ∥₂ ∣ (λ _ → x) ∣₂ ∣ (λ _ → con b₀) ∣₂)
      → isContr (♭ (L D 0))
    flatΛ¹-of-constant-classes cls = flatΛ¹-of-connected conn
      where
      ev : ∥ (S¹ → ♭ BU1conn) ∥₂ → ∥ ♭ BU1conn ∥₂
      ev = ST.map (λ γ → γ base)

      conn : (x y : ♭ BU1conn) → ∥ x ≡ y ∥₁
      conn x y = Iso.fun PathIdTrunc₀Iso (cong ev (cls x ∙ sym (cls y)))

------------------------------------------------------------------------
-- The counterexample: Λᵏ = ℝ, d₀ = 0, d = 0

private
  R : Type
  R = fst Rring

  0R : R
  0R = CommRingStr.0r (snd Rring)

  1R : R
  1R = fromℤ Rring (pos 1)

ΛR : LeftModule (CommRing→Ring Rring) ℓ-zero
ΛR = FinVecLeftModule (CommRing→Ring Rring) {1}

D₀ : FormData
FormData.Λ D₀ _ = ΛR
FormData.d₀ D₀ = trivGroupHom
FormData.d D₀ _ = trivGroupHom

-- D₀ satisfies d₀ ∘ ε = 0
flat-d₀-D₀ : (a : ♭ U) → d₀fun D₀ (ε a) ≡ 0L D₀ 0
flat-d₀-D₀ _ = refl

-- but ♭Λ¹ = ♭ℝ is not contractible: 0 ≠ 1 by characteristic 0
not-flatΛ¹-D₀ : isContr (♭ (L D₀ 0)) → ⊥
not-flatΛ¹-D₀ c = snotz (injPos (char0 (pos 1) (sym (funExt⁻ (cong ε p) zero))))
  where
  p : con (λ _ → 0R) ≡ con (λ _ → 1R)
  p = isContr→isProp c _ _

module B₀ = BU1ConnM J♭crisp ∥∥crisp S¹crisp Rring char0 r♭→ r♭← D₀

-- hence for D₀, ♭BU(1)_conn and ♭BR_conn are not K(H, 1) for any H
no-ΓÊ-D₀ : {@♭ H : Group ℓ-zero} (@♭ e : ♭ B₀.BU1conn ≃ EM₁ H) → ⊥
no-ΓÊ-D₀ e = not-flatΛ¹-D₀ (flatΛ¹-of-ΓÊ D₀ flat-d₀-D₀ e)

no-B-D₀ : {@♭ H : Group ℓ-zero} (@♭ e : ♭ (BRconn D₀) ≃ EM₁ H) → ⊥
no-B-D₀ e = not-flatΛ¹-D₀ (flatΛ¹-of-B D₀ flat-d₀-D₀ e)
