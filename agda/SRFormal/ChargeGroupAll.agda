{-# OPTIONS --cubical --safe --guardedness #-}
{-
  The charge group for every k (Stage 10, item 2; card 100).

  For a connected H-space G and every k ≥ 1, the pointwise product on the charge [S^k, G] goes to
  the π_k group law under [S^k, G] ≅ π_k(G) (card 88), so Φ_G is a group isomorphism for every k.
  This completes card 92 (which did k = 1).

  Route: a pair of based maps S^k → G is one based map ⟨f, g⟩ : S^k → G × G, and the pointwise
  product is μ ∘ ⟨f, g⟩. Under S^k-maps ≅ Ω^k (naturality, library `Ω^→≈post∘∙`) it becomes the
  k-fold loop map of μ, and Ω^k μ on G × G is the composite of the two components
  (Eckmann–Hilton at level k, `Ωμ`), by induction on k with the base case card 92's `EH-H`.
-}
module SRFormal.ChargeGroupAll where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.GroupPath using (InducedGroupFromPres· ; InducedGroupEquivFromPres·)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.Sn
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HSpace
open import Cubical.Homotopy.EilenbergMacLane.Base

open import SRFormal.Delooping using (πEM)
open import SRFormal.ChargeWitnessHSpace using (leftInv ; free≅based ; charge≅π ; Φ-G)
open import SRFormal.ChargeGroup using (conj ; conj-∙ ; conj-natural ; EH-H)

private
  variable
    ℓ : Level

------------------------------------------------------------------------
-- Conjugation by a 2-loop is trivial (Ω² is abelian)

private
  conj-comp : {A : Type ℓ} {x y z : A} (P : x ≡ y) (R : y ≡ z) (X : x ≡ x)
    → conj (P ∙ R) X ≡ conj R (conj P X)
  conj-comp P R X =
    J (λ z R → conj (P ∙ R) X ≡ conj R (conj P X))
      (cong (λ Q → conj Q X) (sym (rUnit P)) ∙ rUnit (conj P X)) R

  conj-2loop : {A : Pointed ℓ} (R Y : typ ((Ω^ 2) A)) → conj R Y ≡ Y
  conj-2loop {A = A} R Y =
      doubleCompPath-elim' (sym R) Y R
    ∙ cong (sym R ∙_) (EH 0 Y R)
    ∙ assoc (sym R) R Y
    ∙ cong (_∙ Y) (lCancel R)
    ∙ sym (lUnit Y)

  -- Eckmann–Hilton for the composition of loops, conjugated by the right unit at refl
  core : {A : Pointed ℓ} (u v : typ ((Ω^ 2) A))
    → conj (sym (rUnit refl)) (cong₂ _∙_ u v) ≡ u ∙ v
  core {A = A} u v =
      cong (conj (sym (rUnit refl))) (cong₂Funct _∙_ u v)
    ∙ conj-∙ (sym (rUnit refl)) _ _
    ∙ cong₂ _∙_ (conj-natural (λ x → x ∙ refl) (λ x → sym (rUnit x)) u) right
    where
    R : Path (pt A ≡ pt A) refl refl
    R = lUnit refl ∙ sym (rUnit refl)
    splitQ : sym (rUnit (refl {x = pt A})) ≡ sym (lUnit refl) ∙ R
    splitQ = lUnit (sym (rUnit refl)) ∙ cong (_∙ sym (rUnit refl)) (sym (lCancel (lUnit refl)))
           ∙ sym (assoc (sym (lUnit refl)) (lUnit refl) (sym (rUnit refl)))
    right : conj (sym (rUnit refl)) (cong (refl ∙_) v) ≡ v
    right = cong (λ Q → conj Q (cong (refl ∙_) v)) splitQ
          ∙ conj-comp (sym (lUnit refl)) R (cong (refl ∙_) v)
          ∙ cong (conj R) (conj-natural (refl ∙_) (λ x → sym (lUnit x)) v)
          ∙ conj-2loop R v

  -- the inductive step: Eckmann–Hilton for conjugated composites
  K : {A : Pointed ℓ} {A₀ B₀ : pt A ≡ pt A} (a : A₀ ≡ refl) (b : B₀ ≡ refl)
      (u : A₀ ≡ A₀) (v : B₀ ≡ B₀)
    → conj (cong₂ _∙_ a b ∙ sym (rUnit refl)) (cong₂ _∙_ u v) ≡ conj a u ∙ conj b v
  K {A = A} {A₀} {B₀} a b =
    J (λ A₀' a' → (u : A₀' ≡ A₀') (v : B₀ ≡ B₀)
          → conj (cong₂ _∙_ (sym a') b ∙ sym (rUnit refl)) (cong₂ _∙_ u v)
          ≡ conj (sym a') u ∙ conj b v)
      (J (λ B₀' b' → (u : refl ≡ refl) (v : B₀' ≡ B₀')
            → conj (cong₂ _∙_ refl (sym b') ∙ sym (rUnit refl)) (cong₂ _∙_ u v)
            ≡ conj refl u ∙ conj (sym b') v)
         (λ u v → cong (λ Q → conj Q (cong₂ _∙_ u v)) (sym (lUnit (sym (rUnit refl))))
                ∙ core {A = A} u v
                ∙ cong₂ _∙_ (rUnit u) (rUnit v))
         (sym b))
      (sym a)

------------------------------------------------------------------------
-- Eckmann–Hilton at level k for an H-space

module _ (G : Pointed ℓ) (hG : HSpace G) (conn : (x : typ G) → ∥ pt G ≡ x ∥₁) where

  open HSpace hG

  private
    e₀ : typ G
    e₀ = pt G

  μ∙ : (G ×∙ G) →∙ G
  μ∙ = (λ x → μ (fst x) (snd x)) , μₗ e₀

  fst∙ snd∙ : (G ×∙ G) →∙ G
  fst∙ = fst , refl
  snd∙ = snd , refl

  -- the pointwise composite of the two component k-loop maps
  Pμ : (m : ℕ) → (Ω^ (suc m)) (G ×∙ G) →∙ (Ω^ (suc m)) G
  fst (Pμ m) X = fst (Ω^→ (suc m) fst∙) X ∙ fst (Ω^→ (suc m) snd∙) X
  snd (Pμ m) = cong₂ _∙_ (snd (Ω^→ (suc m) fst∙)) (snd (Ω^→ (suc m) snd∙)) ∙ sym (rUnit refl)

  -- Ω^k μ is the composite of the components: functions, then pointed maps
  Ωμ : (m : ℕ) (X : typ ((Ω^ (suc m)) (G ×∙ G)))
    → fst (Ω^→ (suc m) μ∙) X ≡ fst (Pμ m) X
  Ωμ∙ : (m : ℕ) → Ω^→ (suc m) μ∙ ≡ Pμ m

  Ωμ zero X = EH-H G hG conn (cong fst X) (cong snd X)
            ∙ cong₂ _∙_ (rUnit (cong fst X)) (rUnit (cong snd X))
  Ωμ (suc m) X =
      cong (λ h → fst (Ω→ h) X) (Ωμ∙ m)
    ∙ K {A = (Ω^ m) G} (snd (Ω^→ (suc m) fst∙)) (snd (Ω^→ (suc m) snd∙))
        (cong (fst (Ω^→ (suc m) fst∙)) X) (cong (fst (Ω^→ (suc m) snd∙)) X)

  Ωμ∙ m = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (Ωμ m))

  ----------------------------------------------------------------------
  -- From k-loops to sphere maps

  -- naturality of S^k-maps ≅ Ω^k under post-composition (library `Ω^→≈post∘∙`)
  nat : (m : ℕ) {B : Pointed ℓ} (h : B →∙ G) (F : S₊∙ (suc m) →∙ B)
    → SphereMap→Ω (suc m) (h ∘∙ F) ≡ fst (Ω^→ (suc m) h) (SphereMap→Ω (suc m) F)
  nat m h F =
      cong (λ F' → SphereMap→Ω (suc m) (h ∘∙ F')) (sym (Iso.leftInv (IsoSphereMapΩ (suc m)) F))
    ∙ cong (SphereMap→Ω (suc m)) (funExt⁻ (cong fst (Ω^→≈post∘∙ m h)) (SphereMap→Ω (suc m) F))
    ∙ Iso.rightInv (IsoSphereMapΩ (suc m)) (fst (Ω^→ (suc m) h) (SphereMap→Ω (suc m) F))

  -- a pair of based maps is a based map to G × G
  pair : {m : ℕ} → (S₊∙ (suc m) →∙ G) → (S₊∙ (suc m) →∙ G) → (S₊∙ (suc m) →∙ (G ×∙ G))
  pair F F' = (λ x → fst F x , fst F' x) , ΣPathP (snd F , snd F')

  -- the pointwise product of based sphere maps goes to the composite of k-loops
  pointwise : (m : ℕ) (F F' : S₊∙ (suc m) →∙ G)
    → SphereMap→Ω (suc m) (μ∙ ∘∙ pair F F')
    ≡ SphereMap→Ω (suc m) F ∙ SphereMap→Ω (suc m) F'
  pointwise m F F' =
      nat m μ∙ (pair F F')
    ∙ Ωμ m (SphereMap→Ω (suc m) (pair F F'))
    ∙ cong₂ _∙_ (sym (nat m fst∙ (pair F F')) ∙ cong (SphereMap→Ω (suc m)) (fst-pair F F'))
                (sym (nat m snd∙ (pair F F')) ∙ cong (SphereMap→Ω (suc m)) (snd-pair F F'))
    where
    fst-pair : (F F' : S₊∙ (suc m) →∙ G) → fst∙ ∘∙ pair F F' ≡ F
    fst-pair F F' = ΣPathP (refl , sym (rUnit (snd F)))
    snd-pair : (F F' : S₊∙ (suc m) →∙ G) → snd∙ ∘∙ pair F F' ≡ F'
    snd-pair F F' = ΣPathP (refl , sym (rUnit (snd F')))

  ----------------------------------------------------------------------
  -- The charge group for every k = j + 1

  -- the group structure on the charge [S^k, G]: pointwise multiplication
  _⋆_ : {j : ℕ} → ∥ (S₊ (suc j) → typ G) ∥₂ → ∥ (S₊ (suc j) → typ G) ∥₂ → ∥ (S₊ (suc j) → typ G) ∥₂
  _⋆_ = ST.rec2 squash₂ (λ f g → ∣ (λ x → μ (f x) (g x)) ∣₂)

  -- the charge identification of card 88
  χ : (j : ℕ) → Iso ∥ (S₊ (suc j) → typ G) ∥₂ (π (suc j) G)
  χ j = charge≅π G hG conn j

  -- on a based map, χ is the k-loop it traces
  χ-based : (j : ℕ) (F : S₊∙ (suc j) →∙ G) → Iso.fun (χ j) ∣ fst F ∣₂ ≡ ∣ SphereMap→Ω (suc j) F ∣₂
  χ-based j F =
    cong (Iso.fun (fst (π'Gr≅πGr j G))) (Iso.leftInv (free≅based G hG conn (S₊∙ (suc j))) ∣ F ∣₂)

  -- χ is a homomorphism: the pointwise product goes to the π_k group law
  χ-hom : (j : ℕ) (x y : ∥ (S₊ (suc j) → typ G) ∥₂)
    → Iso.fun (χ j) (_⋆_ x y) ≡ ·π j (Iso.fun (χ j) x) (Iso.fun (χ j) y)
  χ-hom j = ST.elim2 (λ _ _ → isOfHLevelPath 2 squash₂ _ _) λ f g →
    PT.rec2 (squash₂ _ _)
      (λ pf pg →
          χ-based j (μ∙ ∘∙ pair (f , sym pf) (g , sym pg))
        ∙ cong ∣_∣₂ (pointwise j (f , sym pf) (g , sym pg))
        ∙ cong₂ (·π j) (sym (χ-based j (f , sym pf))) (sym (χ-based j (g , sym pg))))
      (conn (f (pt (S₊∙ (suc j))))) (conn (g (pt (S₊∙ (suc j)))))

  -- the inverse of χ turns the π_k group law into the pointwise product
  χ⁻-hom : (j : ℕ) (a b : π (suc j) G)
    → Iso.inv (χ j) (·π j a b) ≡ _⋆_ (Iso.inv (χ j) a) (Iso.inv (χ j) b)
  χ⁻-hom j a b =
      cong (Iso.inv (χ j)) (cong₂ (·π j) (sym (Iso.rightInv (χ j) a)) (sym (Iso.rightInv (χ j) b))
                            ∙ sym (χ-hom j (Iso.inv (χ j) a) (Iso.inv (χ j) b)))
    ∙ Iso.leftInv (χ j) (_⋆_ (Iso.inv (χ j) a) (Iso.inv (χ j) b))

  -- **the charge group** [S^k, G] with the pointwise product, for every k = j + 1
  chargeGr : (j : ℕ) → Group ℓ
  chargeGr j = InducedGroupFromPres· (πGr j G) (_⋆_ {j}) (isoToEquiv (invIso (χ j))) (χ⁻-hom j)

  -- … and it is π_k(G) as a group
  chargeGr≅π : (j : ℕ) → GroupIso (chargeGr j) (πGr j G)
  chargeGr≅π j = invGroupIso (GroupEquiv→GroupIso
    (InducedGroupEquivFromPres· (πGr j G) (_⋆_ {j}) (isoToEquiv (invIso (χ j))) (χ⁻-hom j)))

  -- Φ_G is a homomorphism for the pointwise product, for every k
  module _ (E : AbGroup ℓ) (j : ℕ) (e : GroupIso (πGr j G) (AbGroup→Group E)) where

    Φ-G-hom-all : (x y : ∥ (S₊ (suc j) → typ G) ∥₂)
      → Iso.fun (Φ-G G hG conn E j e) (_⋆_ x y)
      ≡ ·π (suc j) (Iso.fun (Φ-G G hG conn E j e) x) (Iso.fun (Φ-G G hG conn E j e) y)
    Φ-G-hom-all x y =
        cong (Iso.fun (fst (compGroupIso e (πEM E (suc j))))) (χ-hom j x y)
      ∙ IsGroupHom.pres· (snd (compGroupIso e (πEM E (suc j)))) (Iso.fun (χ j) x) (Iso.fun (χ j) y)

    -- **Φ_G is a group isomorphism for every k**: [S^k, G] ≅ π_{k+1} K(E, k+1)
    Φ-G-grp : GroupIso (chargeGr j) (πGr (suc j) (EM∙ E (suc (suc j))))
    Φ-G-grp = compGroupIso (chargeGr≅π j) (compGroupIso e (πEM E (suc j)))

    -- its underlying map is Φ_G of card 88
    Φ-G-grp-fun : (x : ∥ (S₊ (suc j) → typ G) ∥₂)
      → Iso.fun (fst Φ-G-grp) x ≡ Iso.fun (Φ-G G hG conn E j e) x
    Φ-G-grp-fun x = refl

------------------------------------------------------------------------
-- The U(1) instance: [S¹, S¹] with the pointwise product is π₂(K(ℤ,2)) as a group

open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅ℤ)
open import Cubical.ZCohomology.Groups.Sn using (Sn-connected)

Φ-U1-grp : GroupIso (chargeGr (S₊∙ 1) S1-HSpace (Sn-connected 0) 0) (πGr 1 (EM∙ ℤAbGroup 2))
Φ-U1-grp = Φ-G-grp (S₊∙ 1) S1-HSpace (Sn-connected 0) ℤAbGroup 0 (πₙSⁿ≅ℤ 0)
