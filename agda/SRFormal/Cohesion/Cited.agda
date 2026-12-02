{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
{-
  Cited hypotheses (Phase E of docs/CohesivePlan.md). Each is a *type*: a result that holds in
  the model but that the synthetic theory does not prove. A development that needs one takes it
  as a parameter. Nothing is postulated.

  [My] = Myers, "Orbifolds as microlinear types in synthetic differential cohesive homotopy type
  theory", arXiv:2106.15390v2.

  ── de Rham's theorem for closed manifolds ────────────────────────────────────────────────────

  P1 uses it twice:
  • §3.1.2 (The Gauge-Fixing Lift): "On classes at a test object X it is surjective when X is a
    closed manifold, every real class having a closed representative (de~Rham's theorem), …"
  • §3.2.1 (Extraction): "Physically, this isolates the connection forms on trivial bundles."
    This reads Π_dR classes as forms modulo exact forms.
  Both hold in the model (smooth ∞-stacks, where de Rham's theorem is classical).

  Why it is a hypothesis. [My] §3.3 has, for every type X, the exact sequence
      0 → Hᵏ(X; ♭ℝ) → H^{0,k}_∇(X; ℝ) → Λ^{k+1}_cl(X) → H^{k+1}(X; ♭ℝ) → H^{1,k}_∇(X; ℝ) → ⋯
  and says (p. 39): "the surjectivity of the map Λ^{k+1}_cl(X) → H^{k+1}(X; ♭ℝ) is controlled by
  the vanishing of the map H^{k+1}(X; ♭ℝ) → H^{1,k}_∇(X; ℝ)." The vanishing is open:
      [My] Conjecture 3.3.8. "Let X be a crisp smooth manifold. Then H^{1,k}_∇(X; ℝ) vanishes
      for all k."
  and it fails for general types: [My] Prop 3.3.6, "The de Rham theorem does not hold for the
  delooping ♭Bℝ of the discrete additive …".

  So de Rham's theorem enters here in two forms, with the implication between them proved:
  • `DeRham`: P1's form. For each closed manifold X, every class in H^{k+1}(X; ♭ℝ) has a closed
    representative.
  • `Conj-3-3-8`: [My]'s form. H^{1,k}_∇(X; ℝ) vanishes for each manifold X.
  • `conj→deRham`: [My]'s exact sequence turns the second into the first.
  The groups and the exact sequence are data of a `DeRhamSetting`, the setting of [My] §3.3; the
  predicate "X is a crisp closed smooth manifold" is a field. In the model all of it is
  [My]'s construction.
-}
module SRFormal.Cohesion.Cited where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Algebra.AbGroup
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber ; _≃_ ; equivFun ; isEquiv)
open import Cubical.Algebra.CommRing.Instances.Rationals using (ℚCommRing)
open import Cubical.Data.Int using (ℤ ; pos)
open import Cubical.Algebra.Group using (Group ; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module

open import SRFormal.Cohesion.Flat
open import SRFormal.Cohesion.Axioms using (fromℤ)

-- the part of [My]'s exact sequence at H^{k+1}(X; ♭ℝ):
--   Λ^{k+1}_cl(X) --per--> H^{k+1}(X; ♭ℝ) --δ--> H^{1,k}_∇(X; ℝ)
record ExactAtH♭ : Type₁ where
  field
    Λcl H♭ H1∇ : AbGroup ℓ-zero
    per : AbGroupHom Λcl H♭
    δ : AbGroupHom H♭ H1∇
    -- exactness at H♭: the kernel of δ is the image of per
    exact : (b : fst H♭) → fst δ b ≡ AbGroupStr.0g (snd H1∇) → ∥ Σ[ a ∈ fst Λcl ] fst per a ≡ b ∥₁

  -- every real class has a closed representative
  everyClassClosed : Type
  everyClassClosed = (b : fst H♭) → ∥ Σ[ a ∈ fst Λcl ] fst per a ≡ b ∥₁

  -- H^{1,k}_∇ vanishes
  vanishes : Type
  vanishes = isContr (fst H1∇)

  -- [My] p. 39: vanishing of H^{1,k}_∇ gives surjectivity
  vanishes→everyClassClosed : vanishes → everyClassClosed
  vanishes→everyClassClosed c b = exact b (isContr→isProp c _ _)

-- the setting of [My] §3.3
record DeRhamSetting : Type₂ where
  field
    -- "X is a crisp closed smooth manifold"
    ClosedManifold : Type → Type₁
    -- the exact sequence at H^{k+1}(X; ♭ℝ), for each X and k
    seq : (X : Type) (k : ℕ) → ExactAtH♭

  -- P1 §3.1.2: de Rham's theorem for closed manifolds
  DeRham : Type₁
  DeRham = (X : Type) → ClosedManifold X → (k : ℕ) → ExactAtH♭.everyClassClosed (seq X k)

  -- [My] Conj 3.3.8, restricted to closed manifolds
  Conj-3-3-8 : Type₁
  Conj-3-3-8 = (X : Type) → ClosedManifold X → (k : ℕ) → ExactAtH♭.vanishes (seq X k)

  conj→deRham : Conj-3-3-8 → DeRham
  conj→deRham c X m k = ExactAtH♭.vanishes→everyClassClosed (seq X k) (c X m k)

-- [My] §3.3, the identification of P1's gauge-fixing lift with the de Rham map: at a test object
-- X, the classes of maps into the hexagon's corner ♭_dR (the infinitesimal remainder g) are the
-- closed forms Λ^{k+1}_cl(X), those into Π♭_dR = ʃg are H^{k+1}(X; ♭ℝ), and the projection
-- σg : g → ʃg induces [My]'s map `per` on classes. In the model this is [My]'s construction of
-- the sequence of §3.3 from the hexagon of Thm 2.4.2.
record GaugeFixingLink (g ʃg : Type) (σg : g → ʃg) (X : Type) (E : ExactAtH♭) : Type₁ where
  open ExactAtH♭ E
  field
    toΛ : ∥ (X → g) ∥₂ → fst Λcl
    toΛ-surj : (a : fst Λcl) → ∥ Σ[ c ∈ ∥ (X → g) ∥₂ ] toΛ c ≡ a ∥₁
    toH : ∥ (X → ʃg) ∥₂ ≃ fst H♭
    comm : (c : ∥ (X → g) ∥₂) → equivFun toH (ST.map (σg ∘_) c) ≡ fst per (toΛ c)

------------------------------------------------------------------------
-- Layer 2: the shape of a closed manifold is its homotopy type (Stage 26 review, decision 2)
{-
  Cited: "the shape of a closed manifold is its homotopy type". In the model (smooth ∞-groupoids,
  Sh_∞(CartSp) or P1's 𝓔_dSt) the shape ʃ = Π of a manifold M is the homotopy type of its
  underlying topological space: Schreiber, *Differential cohomology in a cohesive ∞-topos*,
  arXiv:1310.7930, §4.4 (Prop 4.4.6, Π of a paracompact manifold is its singular ∞-groupoid);
  Shulman, arXiv:1509.07584, §8–9 (real cohesion: ʃ is R-localization, and on topological spaces
  presented by the model it is the homotopy type). Stated for a predicate "M is a crisp closed
  manifold" and a homotopy type assigned to it, with the spheres Sⁿ ⊂ Rⁿ⁺¹ as the instance P1–P3 use.

  It implies results that are open in plain HoTT, which hold in the model: for instance, a crisp
  group structure on the unit 3-sphere (SU(2)) with delooping BSU(2) would make ʃBSU(2) a delooping
  of ʃSU(2) ≃ S³ ([My] Lemma 2.4.1), and the delooping of S³ is open in plain HoTT (survey §5.B).

  Second instance (Step 10a (a), card 176): SO(3). The unit quaternions modulo ±1 are SO(3)
  (SU(2) → SO(3) is the double cover; e.g. Bröcker–tom Dieck, *Representations of Compact Lie
  Groups*, I (6.18)), and SO(3) is diffeomorphic to ℝP³ = S³/±1, a closed 3-manifold. Its homotopy
  type is real projective 3-space, which agda/cubical defines as `RP 3` (Buchholtz–Rijke, "The
  real projective spaces in homotopy type theory", LICS 2017: RP n with its double cover, whose
  total space is Sⁿ). In the model, ʃ of the crisp quotient is the homotopy type of ℝP³ by the
  same citation as above.
-}
module _ (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)
  open import Cubical.Data.Vec using (Vec ; [] ; _∷_)
  open import Cubical.HITs.Sn using (S₊)
  open import Cubical.Data.Sum using (_⊎_)
  open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
  open import Cubical.HITs.SetQuotients using (_/_)
  open import Cubical.HITs.RPn using (RP)
  open import Cubical.Data.NatMinusOne using (ℕ→ℕ₋₁)

  sumSq : {n : ℕ} → Vec (fst R) n → fst R
  sumSq [] = 0r
  sumSq (x ∷ v) = x · x + sumSq v

  -- the unit n-sphere in Rⁿ⁺¹
  Sph : ℕ → Type
  Sph n = Σ[ x ∈ Vec (fst R) (suc n) ] sumSq x ≡ 1r

  -- SO(3) as a manifold: the unit 3-sphere with antipodal points identified (Step 10a (a); card 176)
  vneg : {n : ℕ} → Vec (fst R) n → Vec (fst R) n
  vneg [] = []
  vneg (x ∷ v) = (- x) ∷ vneg v

  _∼±_ : Sph 3 → Sph 3 → Type
  p ∼± q = ∥ (fst p ≡ fst q) ⊎ (fst p ≡ vneg (fst q)) ∥₁

  RPSph3 : Type
  RPSph3 = Sph 3 / _∼±_

  record ClosedManifoldShape (ʃ : Type → Type) : Type₂ where
    field
      ClosedManifold : Type → Type₁
      homotopyType : (M : Type) → ClosedManifold M → Type
      shape : (M : Type) (m : ClosedManifold M) → ʃ M ≃ homotopyType M m
      -- the instance: the unit spheres are closed manifolds with the homotopy type of Sⁿ
      sphere : (n : ℕ) → ClosedManifold (Sph n)
      sphere-type : (n : ℕ) → homotopyType (Sph n) (sphere n) ≡ S₊ n
      -- the instance SO(3) ≅ ℝP³ (Step 10a (a); card 176): the unit quaternions modulo ±1 form a
      -- closed manifold whose homotopy type is real projective 3-space (agda/cubical's `RP 3`)
      so3 : ClosedManifold RPSph3
      so3-type : homotopyType RPSph3 so3 ≡ RP (ℕ→ℕ₋₁ 3)

------------------------------------------------------------------------
-- Injectivity of ℚ among crisp discrete abelian groups (review of Steps 1–9, decision 1)
{-
  Baer's theorem for ℚ: ℚ is divisible, hence an injective abelian group, so every homomorphism
  B → ℚ from a subgroup B ⊆ E extends to E. Baer, "Abelian groups that are direct summands of every
  containing abelian group", Bull. AMS 46 (1940); its proof uses Zorn's lemma. Here it is a module
  parameter, scoped to crisp discrete (♭-modal) abelian groups. In the model these are ordinary
  (discrete) abelian groups of the classical metatheory, where choice holds, so the parameter holds.

  It is used only for the divisibility step of P2 Main Theorem (iii) (card 172): a homomorphism
  φ : ♭ℝ → ℚ with φ(1) = 1 (extending ℤ ↪ ℚ along ℤ ↪ ♭ℝ). No choice-free version exists: such a φ
  is necessarily non-constructive (ℝ as a ℚ-vector space has no definable ℚ-linear functional with
  φ(1) = 1 without choice).
-}
ℚAb : AbGroup ℓ-zero
ℚAb = CommRing→AbGroup ℚCommRing

QInjective : Type₁
QInjective = (@♭ B E : AbGroup ℓ-zero) → isEquiv (ε {A = fst B}) → isEquiv (ε {A = fst E})
  → (@♭ i : AbGroupHom B E) → ((b b' : fst B) → fst i b ≡ fst i b' → b ≡ b')
  → (f : AbGroupHom B ℚAb)
  → ∥ Σ[ g ∈ AbGroupHom E ℚAb ] ((b : fst B) → fst g (fst i b) ≡ fst f b) ∥₁

------------------------------------------------------------------------
-- Form classifiers ([My] Assumption 1, third item)
{-
  [My] §3.1, Assumption 1, verbatim:

    "• (Form classifiers): We now come to the assumption which has a special differential
     geometric character. We will assume the existence of a contractible and infinitesimal
     resolution of U(1)
                       0 → ♭U(1) → U(1) −d→ Λ¹ −d→ Λ² −d→ ···                     (3.1.1)
     given by the differential k-form classifiers Λᵏ. That is:
       – The Λᵏ are crisp R-vector spaces.
       – The maps d :: Λᵏ → Λᵏ⁺¹ are crisply ♭R-linear (not R-linear!), and the sequence
         Eq. (3.1.1) is crisply long exact.
       – The Λᵏ are infinitesimal: ♭Λᵏ = ∗. Therefore the closed k-form classifiers
         Λᵏ_cl :≡ ker(d : Λᵏ → Λᵏ⁺¹) are also infinitesimal.
     Externally, the form classifier Λᵏ will be the sheaf of k-forms. We will not assume
     anything in particular to make these Λᵏ actually classify forms (but see ??); we will only
     assume what we need to construct ordinary differential cohomology. To say that Λᵏ is an
     R-vector space means externally that the sheaf of k-forms is a C∞-module, and the existence
     of this long exact sequence is essentially de Rham's theorem for Rⁿ."

  Why it is a hypothesis. [My] Rem 3.1.2: "For reasons of space, we will not justify this
  assumption in this paper. In forthcoming work, we will show how one can construct the form
  classifiers and their long exact sequence … from the axioms of synthetic diffential geometry
  with tiny infinitesimals and a principle of constancy." Our axioms have neither tiny
  infinitesimals nor the principle of constancy (docs/CohesivePlan.md §7).

  The model. The ∞-Cahiers topos SynthDiff∞Grpd ([My] p. 28, after Schreiber dcct Def 4.5.7,
  Rem 4.5.6). There Λᵏ is the sheaf of k-forms, a module over C∞ = R; d is the de Rham
  differential, linear over the locally constant functions ♭R; (3.1.1) is exact by the Poincaré
  lemma on (infinitesimally extended) Euclidean spaces and by d log on U(1)-valued functions;
  and ♭Λᵏ = Λᵏ(pt) = 0 for k ≥ 1.

  How it enters. As the other axioms mentioning ♭: the data (Λᵏ, d) form the record `FormData`,
  which mentions no ♭; the conditions that mention ♭ are the type `FormResolution D`, defined
  for a crisp D. A development that uses form classifiers takes `(@♭ D : FormData)` and
  `(@♭ res : FormResolution D)` as crisp module parameters. Nothing is postulated.

  Deviations, stated on the card (109):
  • U(1) is the quotient group R/ℤ of card 107. [My] takes the unit complex numbers
    {z : C | z z̄ = 1}; in the model the two agree by exp(2πi −).
  • Indexing: `Λ n` is Λⁿ⁺¹ (Λ¹, Λ², …); `d₀ : U(1) → Λ¹`, `d n : Λⁿ⁺¹ → Λⁿ⁺²`.
  • "Contractible" (ʃΛᵏ = ∗) is not assumed: it follows from the R-vector-space structure
    ([My] Lemma 3.1.5), proved in `SRFormal.Cohesion.Forms`.
-}

module FormClassifiers
  (@♭ Rring : CommRing ℓ-zero)
  (@♭ char0 : (n : ℤ) → fromℤ Rring n ≡ CommRingStr.0r (snd Rring) → n ≡ pos 0)
  where

  open import SRFormal.Cohesion.U1Group Rring char0 using (U1)

  private
    R : Type
    R = fst Rring
    U : Type
    U = fst U1
    0U : U
    0U = GroupStr.1g (snd U1)

  Vect : Type₁
  Vect = LeftModule (CommRing→Ring Rring) ℓ-zero

  -- the data of the resolution: the R-vector spaces Λᵏ and the differentials
  record FormData : Type₁ where
    field
      Λ : ℕ → Vect                                     -- Λ n = Λⁿ⁺¹
      d₀ : GroupHom U1 (LeftModule→Group (Λ 0))        -- d : U(1) → Λ¹
      d : (n : ℕ) → GroupHom (LeftModule→Group (Λ n)) (LeftModule→Group (Λ (suc n)))

  module _ (D : FormData) where
    open FormData D

    -- the underlying types and the zero forms
    L : ℕ → Type
    L n = fst (Λ n)

    0L : (n : ℕ) → L n
    0L n = LeftModuleStr.0m (snd (Λ n))

    dfun : (n : ℕ) → L n → L (suc n)
    dfun n = fst (d n)

    d₀fun : U → L 0
    d₀fun = fst d₀

  -- the conditions that mention ♭, for a crisp D
  module _ (@♭ D : FormData) where
    open FormData D

    private
      _⋆_ : {n : ℕ} → R → L D n → L D n
      _⋆_ {n} = LeftModuleStr._⋆_ (snd (Λ n))

    -- d is crisply ♭R-linear (not R-linear)
    ♭R-linear : Type
    ♭R-linear = (@♭ n : ℕ) (c : ♭ R) (ω : L D n) → dfun D n (ε c ⋆ ω) ≡ ε c ⋆ dfun D n ω

    -- (3.1.1) is long exact:  0 → ♭U(1) → U(1) → Λ¹ → Λ² → ⋯
    LongExact : Type
    LongExact =
      -- at ♭U(1): the counit is injective
        ((a b : ♭ U) → ε a ≡ ε b → a ≡ b)
      -- at U(1): ker d₀ = im (−)♭
      × ((a : ♭ U) → d₀fun D (ε a) ≡ 0L D 0)
      × ((u : U) → d₀fun D u ≡ 0L D 0 → ∥ fiber ε u ∥₁)
      -- at Λ¹: ker d = im d₀
      × ((u : U) → dfun D 0 (d₀fun D u) ≡ 0L D 1)
      × ((ω : L D 0) → dfun D 0 ω ≡ 0L D 1 → ∥ fiber (d₀fun D) ω ∥₁)
      -- at Λⁿ⁺²: ker d = im d
      × ((n : ℕ) (ω : L D n) → dfun D (suc n) (dfun D n ω) ≡ 0L D (suc (suc n)))
      × ((n : ℕ) (ω : L D (suc n)) → dfun D (suc n) ω ≡ 0L D (suc (suc n)) → ∥ fiber (dfun D n) ω ∥₁)

    -- the Λᵏ are infinitesimal: ♭Λᵏ = ∗
    Infinitesimal : Type
    Infinitesimal = (@♭ n : ℕ) → isContr (♭ (L D n))

    -- **[My] Assumption 1, form classifiers**: (3.1.1) is a crisp, infinitesimal resolution
    FormResolution : Type
    FormResolution = ♭R-linear × LongExact × Infinitesimal

{-
  ── Atiyah 1957: the infinitesimal automorphisms of a principal bundle (Stage 25, (8b)) ─────────

  M. F. Atiyah, "Complex analytic connections in fibre bundles", Trans. Amer. Math. Soc. 85 (1957)
  181–207. The classical description: an infinitesimal automorphism of a principal G-bundle P → X
  is a G-invariant vector field on P, i.e. a section of the Atiyah algebroid TP/G; over a
  trivializing patch U_i × G, for G = U(1) in the fibre coordinate θ, it is v + f_i ∂_θ with v a
  vector field on U_i and f_i ∈ C^∞(U_i, 𝔲(1)).

  P1 uses it in Thm 5.1 (thm:lie-diff-BV) and its Rem "Relation to the classical Atiyah sequence":
  "The identification of infinitesimal bundle automorphisms with the Atiyah Lie algebroid is due to
  Atiyah's original construction \cite{Atiyah1957}". In §5.2 it is the parameterization "an
  infinitesimal automorphism is parameterized by a pair (v, f_i)".

  Where it enters. Not in this Agda layer: it is used by the Lean card 147
  (`SRFormal/Atiyah/Patching.lean`), where it is the *definition* of a local representative,
  `lift v f = v + f ∂_θ`. The patching computation f_i − f_j = i_v d ln g_ij is then proved
  (`compatible_iff`, `thm51_local`). Because the identification of 𝔏𝔦𝔢(Aut 𝒪) with such pairs is
  cited, P1 Thm 5.1's row is a cited-dependent row and is not counted (PaperMap). Nothing is
  postulated here: the statement concerns smooth manifolds, and is recorded only.

  Since Step 5 (card 169) the local description is *proved* in the chart model of card 147
  (`SRFormal/Atiyah/Invariant.lean`, `isInfAut_iff`, `thm51`): the U(1)-invariant vector fields on
  a chart are exactly the v + f ∂_θ. Atiyah 1957 is no longer an input of P1 Thm 5.1's row; this
  note is kept as the record of the classical statement.
-}
