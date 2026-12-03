{-# OPTIONS --cubical --safe --guardedness #-}
{-
  Additive and explicit Synthesis maps, finitely generated case, without choice
  (P1 Thm 3.3 "Analysis retracts Synthesis" (i); card 197, the Agda port of Lean card 183).

  P1 (2 December, with the decision of 3 December): "Hence Synthesis maps exist, additive ones
  when h is additive, which holds constructively when π₀Becoming_ω(X) is [finitely generated]".
  The Lean card 183 proves this with Lean's standard axioms, which include `Classical.choice`.
  Here the same statements are proved in `--safe` cubical Agda, with no choice principle and no
  module parameter:

  • `Hexagon`: the class-level hexagon of abelian groups (as in Lean's `Hexagon`), with the
    existential clauses (exactness) as mere existence;
  • `additive-synthesis` (P1's "additive ones when h is additive, constructively when
    π₀Becoming is finitely generated"): for h additive, π₀Becoming = Bc a finite direct sum of
    cyclic groups (`FinCyc`) and L with division (`Div`; L is a real vector space in P1, so
    J = im j is divisible), an additive Synthesis map merely exists. Proof: the gauge-fixed
    classes G = {O | θ O = h(ch(A O))} form a subgroup, J ↪ G ↠ Bc is exact, J has (mere)
    division because it is a quotient of L, and `fincyc-splits` (card 172's extension by
    explicit division, with mere division) gives a homomorphic section;
  • `explicitSynthesis` (P1's "Hence Synthesis maps exist", with the map explicit): from an
    additive lift S₀ of A, a diagonal a : D → Be and a Hodge section K of d,
    S p = S₀ p + a(K(h(ch p) − θ(S₀ p))) is a Synthesis map; it is additive when h is;
  • `additive-lift`: an additive lift S₀ merely exists (ker A has division, being J + a(D)),
    so `explicitSynthesis-exists` gives a Synthesis map for every section h.
  The conclusions are mere existence (the paper's "exist"); the maps themselves are explicit
  once the finitely many lifts of the generators are given.
-}
module SRFormal.HexagonSynthesis where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom ; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom ; subtrGroupHom)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)

open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Data.Unit using (tt*)

open import SRFormal.FGExtension using (_⋆⟨_⟩_ ; module ⋆L ; SES ; Div ; MDiv ; FinCyc ; cyc ; fincyc-splits ; ℚAb ; ℚ-div)
open import SRFormal.Z2Cyclic using (Z2 ; Z2-cyclic)

------------------------------------------------------------------------
-- subgroups given by a predicate

module Sub (G : AbGroup ℓ-zero) (P : fst G → Type) (isPropP : (x : fst G) → isProp (P x))
  (P0 : P (AbGroupStr.0g (snd G)))
  (P+ : {x y : fst G} → P x → P y → P (AbGroupStr._+_ (snd G) x y))
  (P- : {x : fst G} → P x → P (AbGroupStr.-_ (snd G) x)) where
  private module G = AbGroupStr (snd G)

  SubAb : AbGroup ℓ-zero
  SubAb = makeAbGroup {G = Σ[ x ∈ fst G ] P x} (G.0g , P0)
    (λ (x , u) (y , v) → x G.+ y , P+ u v) (λ (x , u) → G.- x , P- u)
    (isSetΣ G.is-set (λ x → isProp→isSet (isPropP x)))
    (λ _ _ _ → Σ≡Prop isPropP (G.+Assoc _ _ _)) (λ _ → Σ≡Prop isPropP (G.+IdR _))
    (λ _ → Σ≡Prop isPropP (G.+InvR _)) (λ _ _ → Σ≡Prop isPropP (G.+Comm _ _))

  incl : AbGroupHom SubAb G
  incl = fst , makeIsGroupHom (λ _ _ → refl)

  -- (mere) division in the subgroup from division of its elements inside it
  sub-mdiv : ((m : ℕ) (x : fst G) → P x → ∥ Σ[ y ∈ fst G ] P y × (pos (suc m) ⋆⟨ G ⟩ y ≡ x) ∥₁)
    → MDiv SubAb
  sub-mdiv dv m (x , u) = PT.map (λ (y , v , r) → (y , v) , Σ≡Prop isPropP (homPresℤ· incl (y , v) (pos (suc m)) ∙ r))
    (dv m x u)

-- kernels and equalizers are closed under the group operations
module HomLemmas (X Y : AbGroup ℓ-zero) (f : AbGroupHom X Y) where
  private
    module X = AbGroupStr (snd X)
    module Y = AbGroupStr (snd Y)

  ker+ : {x y : fst X} → fst f x ≡ Y.0g → fst f y ≡ Y.0g → fst f (x X.+ y) ≡ Y.0g
  ker+ u v = IsGroupHom.pres· (snd f) _ _ ∙ cong₂ Y._+_ u v ∙ Y.+IdR _

  ker- : {x : fst X} → fst f x ≡ Y.0g → fst f (X.- x) ≡ Y.0g
  ker- u = IsGroupHom.presinv (snd f) _ ∙ cong Y.-_ u ∙ GroupTheory.inv1g (AbGroup→Group Y)

module EqLemmas (X Y : AbGroup ℓ-zero) (f g : AbGroupHom X Y) where
  private
    module X = AbGroupStr (snd X)
    module Y = AbGroupStr (snd Y)

  eq0 : fst f X.0g ≡ fst g X.0g
  eq0 = IsGroupHom.pres1 (snd f) ∙ sym (IsGroupHom.pres1 (snd g))

  eq+ : {x y : fst X} → fst f x ≡ fst g x → fst f y ≡ fst g y → fst f (x X.+ y) ≡ fst g (x X.+ y)
  eq+ u v = IsGroupHom.pres· (snd f) _ _ ∙ cong₂ Y._+_ u v ∙ sym (IsGroupHom.pres· (snd g) _ _)

  eq- : {x : fst X} → fst f x ≡ fst g x → fst f (X.- x) ≡ fst g (X.- x)
  eq- u = IsGroupHom.presinv (snd f) _ ∙ cong Y.-_ u ∙ sym (IsGroupHom.presinv (snd g) _)

------------------------------------------------------------------------
-- the class-level hexagon (Lean: `SRFormal.Classes.Hexagon`)

record Hexagon : Type₁ where
  field
    Be Bc F P L D : AbGroup ℓ-zero
    θ  : AbGroupHom Be F
    A  : AbGroupHom Be Bc
    q  : AbGroupHom F P
    ch : AbGroupHom Bc P
    j  : AbGroupHom L Be
    d  : AbGroupHom D F
  private
    module F = AbGroupStr (snd F)
    module Bc = AbGroupStr (snd Bc)
    module P = AbGroupStr (snd P)
  field
    -- exactness at Be: im j = ker (θ, A)
    θj : (l : fst L) → fst θ (fst j l) ≡ F.0g
    Aj : (l : fst L) → fst A (fst j l) ≡ Bc.0g
    exact-left : (O : fst Be) → fst θ O ≡ F.0g → fst A O ≡ Bc.0g → ∥ Σ[ l ∈ fst L ] fst j l ≡ O ∥₁
    -- the square commutes
    square : (O : fst Be) → fst q (fst θ O) ≡ fst ch (fst A O)
    -- exactness at F ⊕ Bc
    exact-right : (f : fst F) (b : fst Bc) → fst q f ≡ fst ch b
      → ∥ Σ[ O ∈ fst Be ] (fst θ O ≡ f) × (fst A O ≡ b) ∥₁
    -- the top outer sequence: ker q = im d
    qd : (δ : fst D) → fst q (fst d δ) ≡ P.0g
    ker-q : (f : fst F) → fst q f ≡ P.0g → ∥ Σ[ δ ∈ fst D ] fst d δ ≡ f ∥₁

module _ (H : Hexagon) where
  open Hexagon H
  private
    module Be = AbGroupStr (snd Be)
    module Bc = AbGroupStr (snd Bc)
    module F = AbGroupStr (snd F)
    module P = AbGroupStr (snd P)
    module L = AbGroupStr (snd L)
    module D = AbGroupStr (snd D)

  -- a gauge-fixing section h : P → F with q ∘ h = id and h 0 = 0
  record Section : Type where
    field
      h : fst P → fst F
      qh : (x : fst P) → fst q (h x) ≡ x
      h0 : h P.0g ≡ F.0g

  module _ (σ : Section) where
    open Section σ

    -- O is gauge-fixed over p: A O = p and θ O = h(ch p)
    GaugeFixedOver : fst Bc → fst Be → Type
    GaugeFixedOver p O = (fst A O ≡ p) × (fst θ O ≡ h (fst ch p))

    record SynthesisMap : Type where
      field
        S : fst Bc → fst Be
        gf : (p : fst Bc) → GaugeFixedOver p (S p)
        S0 : S Bc.0g ≡ Be.0g

    -- every p ∈ Bc has a gauge-fixed class over it, merely
    gaugeFixed-exists : (p : fst Bc) → ∥ Σ[ O ∈ fst Be ] GaugeFixedOver p O ∥₁
    gaugeFixed-exists p = PT.map (λ (O , t , a) → O , a , t) (exact-right (h (fst ch p)) p (qh (fst ch p)))

    --------------------------------------------------------------------
    -- J = ker θ ∩ ker A, as an abelian group, with division from L

    module JL = Sub Be (λ O → (fst θ O ≡ F.0g) × (fst A O ≡ Bc.0g))
      (λ O → isProp× (F.is-set _ _) (Bc.is-set _ _))
      (IsGroupHom.pres1 (snd θ) , IsGroupHom.pres1 (snd A))
      (λ (u , v) (u' , v') → HomLemmas.ker+ Be F θ u u' , HomLemmas.ker+ Be Bc A v v')
      (λ (u , v) → HomLemmas.ker- Be F θ u , HomLemmas.ker- Be Bc A v)

    J : AbGroup ℓ-zero
    J = JL.SubAb

    -- J is a quotient of L, so it has (mere) division when L has division
    J-mdiv : Div L → MDiv J
    J-mdiv divL = JL.sub-mdiv λ m O (t , a) → PT.map
      (λ (l , jl) → fst j (fst (divL m l)) , (θj _ , Aj _) ,
                    sym (homPresℤ· j (fst (divL m l)) (pos (suc m))) ∙ cong (fst j) (snd (divL m l)) ∙ jl)
      (exact-left O t a)

    --------------------------------------------------------------------
    -- the additive case

    module Additive (hadd : (x y : fst P) → h (x P.+ y) ≡ h x F.+ h y) where

      hHom : AbGroupHom P F
      hHom = h , makeIsGroupHom hadd

      -- O ↦ h(ch(A O))
      gA : AbGroupHom Be F
      gA = compGroupHom A (compGroupHom ch hHom)

      gA0 : {O : fst Be} → fst A O ≡ Bc.0g → h (fst ch (fst A O)) ≡ F.0g
      gA0 a = cong (λ b → h (fst ch b)) a ∙ cong h (IsGroupHom.pres1 (snd ch)) ∙ h0

      -- the gauge-fixed classes form a subgroup (h additive)
      module GL = Sub Be (λ O → fst θ O ≡ fst gA O) (λ O → F.is-set _ _)
        (EqLemmas.eq0 Be F θ gA) (EqLemmas.eq+ Be F θ gA) (EqLemmas.eq- Be F θ gA)

      G : AbGroup ℓ-zero
      G = GL.SubAb

      -- J ↪ G ↠ π₀Becoming
      ses : SES J G Bc
      SES.i ses = (λ (O , t , a) → O , t ∙ sym (gA0 a)) , makeIsGroupHom (λ _ _ → Σ≡Prop (λ _ → F.is-set _ _) refl)
      SES.p ses = (λ (O , _) → fst A O) , makeIsGroupHom (λ _ _ → IsGroupHom.pres· (snd A) _ _)
      SES.psurj ses p = PT.map (λ (O , a , t) → (O , t ∙ cong (λ b → h (fst ch b)) (sym a)) , a)
                               (gaugeFixed-exists p)
      SES.pi0 ses (O , t , a) = a
      SES.ker ses (O , g) a = ∣ (O , g ∙ gA0 a , a) , Σ≡Prop (λ _ → F.is-set _ _) refl ∣₁
      SES.iinj ses x y r = Σ≡Prop (λ O → isProp× (F.is-set _ _) (Bc.is-set _ _)) (cong fst r)

      -- **P1 Thm 3.3 (i), additive case, π₀Becoming finitely generated: an additive Synthesis
      -- map exists, without choice**
      additive-synthesis : FinCyc Bc → Div L
        → ∥ Σ[ S ∈ AbGroupHom Bc Be ] ((p : fst Bc) → GaugeFixedOver p (fst S p)) ∥₁
      additive-synthesis X divL = PT.map
        (λ (s , s-sec) → compGroupHom s GL.incl ,
           λ p → s-sec p , snd (fst s p) ∙ cong (λ b → h (fst ch b)) (s-sec p))
        (fincyc-splits X (J-mdiv divL) ses)

      additive-synthesisMap : FinCyc Bc → Div L → ∥ SynthesisMap ∥₁
      additive-synthesisMap X divL = PT.map
        (λ (S , gf) → record { S = fst S ; gf = gf ; S0 = IsGroupHom.pres1 (snd S) })
        (additive-synthesis X divL)

    --------------------------------------------------------------------
    -- the explicit Synthesis map (any section h)

    -- the diagonal a : D → Be with θ ∘ a = d and A ∘ a = 0
    record Diagonal : Type where
      field
        a : AbGroupHom D Be
        θa : (δ : fst D) → fst θ (fst a δ) ≡ fst d δ
        Aa : (δ : fst D) → fst A (fst a δ) ≡ Bc.0g

    -- a Hodge section K of d: d (K f) = f when q f = 0
    record HodgeSection : Type where
      field
        K : AbGroupHom F D
        dK : (f : fst F) → fst q f ≡ P.0g → fst d (fst K f) ≡ f

    module Explicit (Δ : Diagonal) (Kh : HodgeSection) (S₀ : AbGroupHom Bc Be)
      (hS₀ : (p : fst Bc) → fst A (fst S₀ p) ≡ p) where
      open Diagonal Δ
      open HodgeSection Kh

      -- the curvature defect of S₀ at p
      defect : fst Bc → fst F
      defect p = h (fst ch p) F.+ (F.- fst θ (fst S₀ p))

      defect-q : (p : fst Bc) → fst q (defect p) ≡ P.0g
      defect-q p = IsGroupHom.pres· (snd q) _ _
        ∙ cong₂ P._+_ (qh (fst ch p))
                      (IsGroupHom.presinv (snd q) _ ∙ cong P.-_ (square (fst S₀ p) ∙ cong (fst ch) (hS₀ p)))
        ∙ P.+InvR _

      S : fst Bc → fst Be
      S p = fst S₀ p Be.+ fst a (fst K (defect p))

      S-A : (p : fst Bc) → fst A (S p) ≡ p
      S-A p = IsGroupHom.pres· (snd A) _ _ ∙ cong₂ Bc._+_ (hS₀ p) (Aa _) ∙ Bc.+IdR p

      S-θ : (p : fst Bc) → fst θ (S p) ≡ h (fst ch p)
      S-θ p = IsGroupHom.pres· (snd θ) _ _
        ∙ cong (fst θ (fst S₀ p) F.+_) (θa _ ∙ dK (defect p) (defect-q p))
        ∙ F.+Comm _ _ ∙ ⋆L.subAdd F (h (fst ch p)) (fst θ (fst S₀ p))

      S-0 : S Bc.0g ≡ Be.0g
      S-0 = cong (λ O → O Be.+ fst a (fst K (h (fst ch Bc.0g) F.+ (F.- fst θ O)))) (IsGroupHom.pres1 (snd S₀))
          ∙ cong (λ x → Be.0g Be.+ fst a (fst K (h x F.+ (F.- fst θ Be.0g)))) (IsGroupHom.pres1 (snd ch))
          ∙ cong (λ y → Be.0g Be.+ fst a (fst K (h P.0g F.+ (F.- y)))) (IsGroupHom.pres1 (snd θ))
          ∙ cong (λ y → Be.0g Be.+ fst a (fst K y)) (cong (F._+ (F.- F.0g)) h0 ∙ F.+InvR F.0g)
          ∙ cong (λ y → Be.0g Be.+ fst a y) (IsGroupHom.pres1 (snd K))
          ∙ cong (Be.0g Be.+_) (IsGroupHom.pres1 (snd a)) ∙ Be.+IdR _

      -- **P1 "Hence Synthesis maps exist", with the map explicit**
      explicitSynthesis : SynthesisMap
      explicitSynthesis = record { S = S ; gf = λ p → S-A p , S-θ p ; S0 = S-0 }

      explicitSynthesis-apply : (p : fst Bc)
        → SynthesisMap.S explicitSynthesis p ≡ fst S₀ p Be.+ fst a (fst K (h (fst ch p) F.+ (F.- fst θ (fst S₀ p))))
      explicitSynthesis-apply p = refl

      -- it is additive when h is
      explicitSynthesis-add : ((x y : fst P) → h (x P.+ y) ≡ h x F.+ h y)
        → (p p' : fst Bc) → S (p Bc.+ p') ≡ S p Be.+ S p'
      explicitSynthesis-add hadd = IsGroupHom.pres· (snd Shom)
        where
        Shom : AbGroupHom Bc Be
        Shom = addGroupHom Bc Be S₀
                 (compGroupHom (subtrGroupHom Bc F (compGroupHom ch (h , makeIsGroupHom hadd)) (compGroupHom S₀ θ))
                               (compGroupHom K a))

    --------------------------------------------------------------------
    -- an additive lift S₀ of A, merely (ker A = J + a(D) has division)

    module LiftL (Δ : Diagonal) where
      open Diagonal Δ

      module KL = Sub Be (λ O → fst A O ≡ Bc.0g) (λ O → Bc.is-set _ _)
        (IsGroupHom.pres1 (snd A)) (HomLemmas.ker+ Be Bc A) (HomLemmas.ker- Be Bc A)

      KerA : AbGroup ℓ-zero
      KerA = KL.SubAb

      sesA : SES KerA Be Bc
      SES.i sesA = KL.incl
      SES.p sesA = A
      SES.psurj sesA p = PT.map (λ (O , a' , _) → O , a') (gaugeFixed-exists p)
      SES.pi0 sesA (O , a') = a'
      SES.ker sesA O a' = ∣ (O , a') , refl ∣₁
      SES.iinj sesA x y r = Σ≡Prop (λ _ → Bc.is-set _ _) r

      -- every O ∈ ker A is merely j l + a δ
      kerA-decomp : (O : fst Be) → fst A O ≡ Bc.0g
        → ∥ Σ[ l ∈ fst L ] Σ[ δ ∈ fst D ] fst j l Be.+ fst a δ ≡ O ∥₁
      kerA-decomp O aO = PT.rec squash₁ step
        (ker-q (fst θ O) (square O ∙ cong (fst ch) aO ∙ IsGroupHom.pres1 (snd ch)))
        where
        step : Σ[ δ ∈ fst D ] fst d δ ≡ fst θ O → _
        step (δ , dδ) = PT.map (λ (l , jl) → l , δ , cong (Be._+ fst a δ) jl ∙ ⋆L.subAdd Be O (fst a δ))
          (exact-left (O Be.+ (Be.- fst a δ))
            (IsGroupHom.pres· (snd θ) _ _ ∙ cong (fst θ O F.+_) (IsGroupHom.presinv (snd θ) _ ∙ cong F.-_ (θa δ ∙ dδ))
             ∙ F.+InvR _)
            (HomLemmas.ker+ Be Bc A aO (HomLemmas.ker- Be Bc A (Aa δ))))

      KerA-mdiv : Div L → Div D → MDiv KerA
      KerA-mdiv divL divD = KL.sub-mdiv λ m O aO → PT.map
        (λ (l , δ , r) → let l' = fst (divL m l) ; δ' = fst (divD m δ) ; n = pos (suc m) in
           fst j l' Be.+ fst a δ' ,
           HomLemmas.ker+ Be Bc A (Aj l') (Aa δ') ,
           ⋆L.⋆-hom Be n _ _
           ∙ cong₂ Be._+_ (sym (homPresℤ· j l' n) ∙ cong (fst j) (snd (divL m l)))
                          (sym (homPresℤ· a δ' n) ∙ cong (fst a) (snd (divD m δ)))
           ∙ r)
        (kerA-decomp O aO)

      -- **an additive lift of A exists, without choice**
      additive-lift : FinCyc Bc → Div L → Div D
        → ∥ Σ[ S₀ ∈ AbGroupHom Bc Be ] ((p : fst Bc) → fst A (fst S₀ p) ≡ p) ∥₁
      additive-lift X divL divD = fincyc-splits X (KerA-mdiv divL divD) sesA

    -- **P1 Thm 3.3 (i), any section h, π₀Becoming finitely generated: a Synthesis map exists,
    -- explicitly from an additive lift, without choice**
    explicitSynthesis-exists : FinCyc Bc → Div L → Div D → (Δ : Diagonal) (Kh : HodgeSection)
      → ∥ Σ[ S₀ ∈ AbGroupHom Bc Be ] Σ[ hS₀ ∈ ((p : fst Bc) → fst A (fst S₀ p) ≡ p) ]
            ((p : fst Bc) → SynthesisMap.S (Explicit.explicitSynthesis Δ Kh S₀ hS₀) p
                            ≡ fst S₀ p Be.+ fst (Diagonal.a Δ) (fst (HodgeSection.K Kh)
                                (h (fst ch p) F.+ (F.- fst θ (fst S₀ p))))) ∥₁
    explicitSynthesis-exists X divL divD Δ Kh =
      PT.map (λ (S₀ , hS₀) → S₀ , hS₀ , λ p → refl) (LiftL.additive-lift Δ X divL divD)

------------------------------------------------------------------------
-- non-vacuity: a hexagon with torsion π₀Becoming = ℤ/2 (Lean: `torsionHexagon`, here with
-- L = ℚ in place of ℝ and Be = ℚ × ℤ/2): the free case would not reach it

torsionHexagon : Hexagon
Hexagon.Be torsionHexagon = dirProdAb ℚAb Z2
Hexagon.Bc torsionHexagon = Z2
Hexagon.F torsionHexagon = UnitAbGroup
Hexagon.P torsionHexagon = UnitAbGroup
Hexagon.L torsionHexagon = ℚAb
Hexagon.D torsionHexagon = UnitAbGroup
Hexagon.θ torsionHexagon = (λ _ → tt*) , makeIsGroupHom (λ _ _ → refl)
Hexagon.A torsionHexagon = snd , makeIsGroupHom (λ _ _ → refl)
Hexagon.q torsionHexagon = (λ _ → tt*) , makeIsGroupHom (λ _ _ → refl)
Hexagon.ch torsionHexagon = (λ _ → tt*) , makeIsGroupHom (λ _ _ → refl)
Hexagon.j torsionHexagon = (λ l → l , AbGroupStr.0g (snd Z2)) ,
  makeIsGroupHom (λ _ _ → ΣPathP (refl , sym (AbGroupStr.+IdR (snd Z2) _)))
Hexagon.d torsionHexagon = (λ _ → tt*) , makeIsGroupHom (λ _ _ → refl)
Hexagon.θj torsionHexagon _ = refl
Hexagon.Aj torsionHexagon _ = refl
Hexagon.exact-left torsionHexagon O _ a = ∣ fst O , ΣPathP (refl , sym a) ∣₁
Hexagon.square torsionHexagon _ = refl
Hexagon.exact-right torsionHexagon f b _ = ∣ (AbGroupStr.0g (snd ℚAb) , b) , refl , refl ∣₁
Hexagon.qd torsionHexagon _ = refl
Hexagon.ker-q torsionHexagon f _ = ∣ tt* , refl ∣₁

torsionSection : Section torsionHexagon
torsionSection = record { h = λ _ → tt* ; qh = λ _ → refl ; h0 = refl }

-- **an additive Synthesis map over the torsion group ℤ/2 exists, without choice**
torsion-additive-synthesis :
  ∥ Σ[ S ∈ AbGroupHom Z2 (dirProdAb ℚAb Z2) ]
      ((p : fst Z2) → GaugeFixedOver torsionHexagon torsionSection p (fst S p)) ∥₁
torsion-additive-synthesis =
  Additive.additive-synthesis torsionHexagon torsionSection (λ _ _ → refl) (cyc Z2-cyclic) ℚ-div
