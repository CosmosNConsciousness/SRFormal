/-
# Spectral Realization on classes (P1 §3.3)

The setting is abelian groups at a fixed test object `X`:
`Be = π₀Being(X)`, `Bc = π₀Becoming(X)`, `F` (curvature corner `♭_dR Ê`), `P` (`Π♭_dR Ê`),
`L` (left corner), `D` (`Π_dR Ê`), with homomorphisms `θ : Be → F`, `A : Be → Bc`, `q : F → P`,
`ch : Bc → P`, `j : L → Be`, `d : D → F`. The hypotheses (`Hexagon`) are exactly those the proofs
use:

* exactness of `L →j Be →(θ, A) F ⊕ Bc →(q − ch) P` (the right fracture square and the left
  corner), recorded as `exact_left`, `square`, `exact_right`;
* `ker q = im d` (the top outer sequence, eq. fibq).

A gauge-fixing section (`Section`) is a function `h : P → F` with `q ∘ h = id` and `h 0 = 0`,
not necessarily additive.
-/
import Mathlib

namespace SRFormal.Classes

variable {Be Bc F P L D : Type*} [AddCommGroup Be] [AddCommGroup Bc] [AddCommGroup F]
  [AddCommGroup P] [AddCommGroup L] [AddCommGroup D]

/-- The class-level data of the hexagon at a test object, with the exactness it gives. -/
structure Hexagon (Be Bc F P L D : Type*) [AddCommGroup Be] [AddCommGroup Bc] [AddCommGroup F]
    [AddCommGroup P] [AddCommGroup L] [AddCommGroup D] where
  θ : Be →+ F
  A : Be →+ Bc
  q : F →+ P
  ch : Bc →+ P
  j : L →+ Be
  d : D →+ F
  /-- Exactness at `Be`: `im j = ker (θ, A)`. -/
  exact_left : ∀ O, (θ O = 0 ∧ A O = 0) ↔ O ∈ j.range
  /-- The square commutes: `(q − ch) ∘ (θ, A) = 0`. -/
  square : ∀ O, q (θ O) = ch (A O)
  /-- Exactness at `F ⊕ Bc`: `ker (q − ch) ⊆ im (θ, A)`. -/
  exact_right : ∀ f b, q f = ch b → ∃ O, θ O = f ∧ A O = b
  /-- The top outer sequence: `ker q = im d`. -/
  ker_q : ∀ f, q f = 0 ↔ f ∈ d.range

namespace Hexagon

variable (H : Hexagon Be Bc F P L D)

/-- A gauge-fixing section `h : P → F` with `q ∘ h = id` and `h 0 = 0`. -/
structure Section where
  h : P → F
  qh : ∀ x, H.q (h x) = x
  h0 : h 0 = 0

/-! ### Definitions (P1 Def "The Realization maps") -/

/-- The flat holonomy `J := im j`. -/
def J : AddSubgroup Be := H.j.range

variable {H} (σ : H.Section)

/-- `O` is gauge-fixed over `p`: `A O = p` and `θ O = h(ch p)`. -/
def GaugeFixedOver (p : Bc) (O : Be) : Prop := H.A O = p ∧ H.θ O = σ.h (H.ch p)

/-- A Synthesis map: `S p` gauge-fixed over `p` for every `p`, and `S 0 = 0`. -/
structure SynthesisMap where
  S : Bc → Be
  gf : ∀ p, GaugeFixedOver σ p (S p)
  S0 : S 0 = 0

/-- Analysis is `A`. -/
def Analysis : Be →+ Bc := H.A

/-! ### Theorem "Analysis retracts Synthesis" (thm:unit) -/

theorem mem_J_iff (O : Be) : O ∈ H.J ↔ H.θ O = 0 ∧ H.A O = 0 := (H.exact_left O).symm

variable (H) in
/-- **(i)** `J = ker θ ∩ ker A`. -/
theorem J_eq : H.J = H.θ.ker ⊓ H.A.ker := by
  ext O; rw [mem_J_iff]; simp [AddSubgroup.mem_inf]

/-- **(i)** The classes gauge-fixed over `p` form one coset of `J`. -/
theorem gaugeFixed_coset (p : Bc) :
    ∃ O₀, GaugeFixedOver σ p O₀ ∧ ∀ O, GaugeFixedOver σ p O ↔ O - O₀ ∈ H.J := by
  obtain ⟨O₀, h1, h2⟩ := H.exact_right (σ.h (H.ch p)) p (σ.qh _)
  refine ⟨O₀, ⟨h2, h1⟩, fun O => ?_⟩
  rw [mem_J_iff, map_sub, map_sub, h1, h2, sub_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

theorem gaugeFixed_zero : GaugeFixedOver σ 0 (0 : Be) := by
  simp [GaugeFixedOver, σ.h0]

/-- **(i)** Synthesis maps exist. -/
theorem synthesis_exists : Nonempty (SynthesisMap σ) := by
  classical
  refine ⟨⟨fun p => if p = 0 then 0 else (gaugeFixed_coset σ p).choose, fun p => ?_, by simp⟩⟩
  by_cases hp : p = 0
  · subst hp; simpa using gaugeFixed_zero σ
  · simpa [hp] using (gaugeFixed_coset σ p).choose_spec.1

/-- **(i)** Two Synthesis maps differ by a map into `J` vanishing at `0`. -/
theorem synthesis_diff (S S' : SynthesisMap σ) :
    (∀ p, S.S p - S'.S p ∈ H.J) ∧ S.S 0 - S'.S 0 = 0 := by
  refine ⟨fun p => ?_, by rw [S.S0, S'.S0, sub_zero]⟩
  obtain ⟨O₀, -, hO⟩ := gaugeFixed_coset σ p
  have h1 := (hO _).mp (S.gf p)
  have h2 := (hO _).mp (S'.gf p)
  have : S.S p - S'.S p = (S.S p - O₀) - (S'.S p - O₀) := by abel
  rw [this]; exact H.J.sub_mem h1 h2

/-- **(i)** When both are additive, the difference is a homomorphism `Bc → J`. -/
def synthesisDiffHom (S S' : Bc →+ Be) (hS : ∀ p, GaugeFixedOver σ p (S p))
    (hS' : ∀ p, GaugeFixedOver σ p (S' p)) : Bc →+ H.J :=
  AddMonoidHom.codRestrict (S - S') H.J fun p => by
    obtain ⟨O₀, -, hO⟩ := gaugeFixed_coset σ p
    have : (S - S') p = (S p - O₀) - (S' p - O₀) := by simp
    rw [this]; exact H.J.sub_mem ((hO _).mp (hS p)) ((hO _).mp (hS' p))

/-- **(ii)** `A ∘ S_h = id`. -/
theorem A_S (S : SynthesisMap σ) (p : Bc) : H.A (S.S p) = p := (S.gf p).1

/-! ### Additive Synthesis maps -/

/-- With `h` additive, the classes gauge-fixed over some `p` form a subgroup `G`. -/
def gfSubgroup (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) : AddSubgroup Be where
  carrier := {O | H.θ O = σ.h (H.ch (H.A O))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_add, map_add, map_add, hadd, ha, hb]
  zero_mem' := by simp [σ.h0]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    have h0 := hadd (H.ch (H.A a)) (-H.ch (H.A a))
    rw [add_neg_cancel, σ.h0] at h0
    rw [map_neg, map_neg, map_neg, ha]
    linear_combination (norm := abel_nf) h0

theorem J_le_gfSubgroup (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) :
    H.J ≤ gfSubgroup σ hadd := by
  intro O hO
  obtain ⟨h1, h2⟩ := (mem_J_iff O).mp hO
  show H.θ O = σ.h (H.ch (H.A O))
  rw [h1, h2, map_zero, σ.h0]

/-- **(i)** When `h` is additive and `J` is divisible, additive Synthesis maps exist (the paper's
splitting argument: a divisible group is an injective `ℤ`-module, so
`0 → J → G → Bc → 0` splits). -/
theorem additive_synthesis_exists (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y)
    [DivisibleBy H.J ℤ] : ∃ S : Bc →+ Be, (∀ p, GaugeFixedOver σ p (S p)) := by
  classical
  set G := gfSubgroup σ hadd
  have hJG := J_le_gfSubgroup σ hadd
  let incl : H.J →+ G := AddSubgroup.inclusion hJG
  have hincl : Function.Injective incl := AddSubgroup.inclusion_injective hJG
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible H.J).extension_property_addMonoidHom incl hincl
    (AddMonoidHom.id _)
  have hr' : ∀ x : H.J, r (incl x) = x := fun x => congrArg (fun f => f x) hr
  -- `A` restricted to `ker r` is a bijection onto `Bc`
  let φ : r.ker →+ Bc := H.A.comp (G.subtype.comp r.ker.subtype)
  have hφinj : Function.Injective φ := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, hxr⟩ hx
    have hAx : H.A (x : Be) = 0 := hx
    have hθx : H.θ (x : Be) = 0 := by rw [x.2, hAx, map_zero, σ.h0]
    have hxJ : (x : Be) ∈ H.J := (mem_J_iff _).mpr ⟨hθx, hAx⟩
    have : x = incl ⟨x, hxJ⟩ := rfl
    have hx0 : r x = 0 := hxr
    rw [this, hr'] at hx0
    have : (x : Be) = 0 := congrArg Subtype.val hx0
    exact (AddSubgroup.mk_eq_zero _).mpr (Subtype.ext this)
  have hφsurj : Function.Surjective φ := by
    intro p
    obtain ⟨O, hθ, hA⟩ := H.exact_right (σ.h (H.ch p)) p (σ.qh _)
    have hOG : O ∈ G := by show H.θ O = σ.h (H.ch (H.A O)); rw [hA, hθ]
    let g : G := ⟨O, hOG⟩
    refine ⟨⟨g - incl (r g), ?_⟩, ?_⟩
    · show r (g - incl (r g)) = 0
      rw [map_sub, hr', sub_self]
    · show H.A ((g : Be) - ((r g : H.J) : Be)) = p
      have hj := (mem_J_iff _).mp (r g).2
      rw [map_sub, hj.2, sub_zero]; exact hA
  let e := AddEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  refine ⟨G.subtype.comp (r.ker.subtype.comp e.symm.toAddMonoidHom), fun p => ?_⟩
  set y : G := r.ker.subtype (e.symm p)
  have hA : H.A (y : Be) = p := e.apply_symm_apply p
  have hmem : H.θ (y : Be) = σ.h (H.ch (H.A y)) := y.2
  show H.A (y : Be) = p ∧ H.θ (y : Be) = σ.h (H.ch p)
  exact ⟨hA, by rw [hmem, hA]⟩

/-! ### Theorem "The residual" (thm:counit) -/

/-- The residual `ε_O = θ O − h(ch(A O))`. -/
def residual (O : Be) : F := H.θ O - σ.h (H.ch (H.A O))

/-- `ε_O = θ(O − S_h A O)`. -/
theorem residual_eq (S : SynthesisMap σ) (O : Be) :
    residual σ O = H.θ (O - S.S (H.A O)) := by
  rw [residual, map_sub, (S.gf _).2]

/-- `ε_O ∈ ker q = im d`. -/
theorem residual_mem (O : Be) : H.q (residual σ O) = 0 ∧ residual σ O ∈ H.d.range := by
  have h : H.q (residual σ O) = 0 := by
    rw [residual, map_sub, σ.qh, H.square, sub_self]
  exact ⟨h, (H.ker_q _).mp h⟩

/-- `ε` determines the deviation `O − S_h A O` up to `J`. -/
theorem residual_determines (S : SynthesisMap σ) (O O' : Be) (h : residual σ O = residual σ O') :
    (O - S.S (H.A O)) - (O' - S.S (H.A O')) ∈ H.J := by
  rw [mem_J_iff]
  refine ⟨?_, by simp only [map_sub, A_S σ S, sub_self]⟩
  rw [map_sub, ← residual_eq σ S, ← residual_eq σ S, h, sub_self]

/-- `ε_O = 0` iff `O − S_h A O ∈ J`. -/
theorem residual_eq_zero_iff (S : SynthesisMap σ) (O : Be) :
    residual σ O = 0 ↔ O - S.S (H.A O) ∈ H.J := by
  rw [mem_J_iff, residual_eq σ S]
  simp only [map_sub, A_S σ S, sub_self, and_true]

/-! ### Theorem "Split idempotent and the gauge-fixed sector" (thm:coreflection) -/

/-- The gauge-fixed classes `{O | ε_O = 0}`. -/
def GF : Set Be := {O | residual σ O = 0}

/-- `S_h A` is idempotent. -/
theorem SA_idem (S : SynthesisMap σ) (O : Be) : S.S (H.A (S.S (H.A O))) = S.S (H.A O) := by
  rw [A_S σ S]

/-- `im(S_h A) = im S_h`. -/
theorem SA_range (S : SynthesisMap σ) : Set.range (fun O => S.S (H.A O)) = Set.range S.S := by
  ext O; constructor
  · rintro ⟨O', rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨S.S p, by simp only [A_S σ S]⟩

/-- **(1)** `gauge-fixed = im S_h + J`. -/
theorem GF_eq (S : SynthesisMap σ) (O : Be) :
    O ∈ GF σ ↔ ∃ p, ∃ j ∈ H.J, O = S.S p + j := by
  constructor
  · intro h
    exact ⟨H.A O, O - S.S (H.A O), (residual_eq_zero_iff σ S O).mp h, by abel⟩
  · rintro ⟨p, j, hj, rfl⟩
    obtain ⟨hθ, hA⟩ := (mem_J_iff j).mp hj
    show residual σ _ = 0
    rw [residual, map_add, map_add, hθ, hA, add_zero, add_zero, A_S σ S, (S.gf p).2, sub_self]

theorem J_subset_GF : (H.J : Set Be) ⊆ GF σ := by
  intro O hO
  obtain ⟨h1, h2⟩ := (mem_J_iff O).mp hO
  show residual σ O = 0
  rw [residual, h1, h2, map_zero, σ.h0, sub_self]

/-- **(1)** With `h` additive, `ε` is a homomorphism and the gauge-fixed classes form the
subgroup `ker ε`. -/
def residualHom (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) : Be →+ F where
  toFun := residual σ
  map_zero' := by simp [residual, σ.h0]
  map_add' a b := by simp only [residual, map_add, hadd]; abel

/-- **(1)** The sum is direct: every gauge-fixed class is uniquely `S_h(p) + j` with `j ∈ J`
(`gauge-fixed = S_h(Bc) ⊕ J`). -/
theorem GF_direct (S : SynthesisMap σ) :
    (∀ p, S.S p ∈ H.J → p = 0) ∧
      ∀ O ∈ GF σ, ∃! pj : Bc × H.J, O = S.S pj.1 + pj.2 := by
  have hdir : ∀ p, S.S p ∈ H.J → p = 0 := fun p hp => by
    rw [← A_S σ S p]; exact ((mem_J_iff _).mp hp).2
  refine ⟨hdir, fun O hO => ?_⟩
  obtain ⟨p, j, hj, rfl⟩ := (GF_eq σ S _).mp hO
  refine ⟨(p, ⟨j, hj⟩), rfl, ?_⟩
  rintro ⟨p', ⟨j', hj'⟩⟩ h
  have hp : p' = p := by
    have := congrArg H.A h
    rw [map_add, map_add, A_S σ S, A_S σ S, ((mem_J_iff _).mp hj).2, ((mem_J_iff _).mp hj').2] at this
    simpa using this.symm
  subst hp
  have : j' = j := by
    have := h.symm; exact (add_left_cancel this)
  subst this; rfl

/-- **(2)** `A` maps the gauge-fixed classes onto `Bc`, with fibres the cosets of `J`. -/
theorem GF_fibres (S : SynthesisMap σ) :
    (∀ p, ∃ O ∈ GF σ, H.A O = p) ∧
      ∀ O ∈ GF σ, ∀ O' ∈ GF σ, (H.A O = H.A O' ↔ O - O' ∈ H.J) := by
  refine ⟨fun p => ⟨S.S p, (GF_eq σ S _).mpr ⟨p, 0, H.J.zero_mem, by simp⟩, A_S σ S p⟩, ?_⟩
  intro O hO O' hO'
  constructor
  · intro hA
    have h1 := (residual_eq_zero_iff σ S O).mp hO
    have h2 := (residual_eq_zero_iff σ S O').mp hO'
    have : O - O' = (O - S.S (H.A O)) - (O' - S.S (H.A O')) := by rw [hA]; abel
    rw [this]; exact H.J.sub_mem h1 h2
  · intro h
    have := ((mem_J_iff _).mp h).2
    rwa [map_sub, sub_eq_zero] at this

/-- **(2)** With `h` additive, `gauge-fixed / J ≅ Bc` by `A`. -/
noncomputable def gfQuotientEquiv (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) :
    (residualHom σ hadd).ker ⧸ (H.J.addSubgroupOf (residualHom σ hadd).ker) ≃+ Bc := by
  classical
  let Aker : (residualHom σ hadd).ker →+ Bc := H.A.comp (residualHom σ hadd).ker.subtype
  have hsurj : Function.Surjective Aker := by
    intro p
    obtain ⟨S⟩ := synthesis_exists σ
    have hmem : S.S p ∈ GF σ := (GF_eq σ S _).mpr ⟨p, 0, H.J.zero_mem, by simp⟩
    exact ⟨⟨S.S p, hmem⟩, A_S σ S p⟩
  have hker : Aker.ker = H.J.addSubgroupOf (residualHom σ hadd).ker := by
    ext ⟨O, hO⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h
      have hO' : residual σ O = 0 := hO
      have hθ : H.θ O = 0 := by
        have hA : H.A O = 0 := h
        rw [residual, hA, map_zero, σ.h0, sub_zero] at hO'; exact hO'
      exact (mem_J_iff O).mpr ⟨hθ, h⟩
    · intro h; exact ((mem_J_iff O).mp h).2
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Aker hsurj)

/-- The relation `O − O' ∈ J` on the gauge-fixed classes (no additivity of `h`). -/
def gfSetoid : Setoid (GF σ) where
  r O O' := (O : Be) - O' ∈ H.J
  iseqv :=
    { refl := fun O => by simp [H.J.zero_mem]
      symm := fun {O O'} h => by rw [← neg_sub]; exact H.J.neg_mem h
      trans := fun {O O' O''} h₁ h₂ => by
        have := H.J.add_mem h₁ h₂; rwa [sub_add_sub_cancel] at this }

/-- **(2)** For every section `h`, `gauge-fixed / J ≅ Bc` by `A`, as a bijection of sets. -/
noncomputable def gfQuotientEquivSet : Quotient (gfSetoid σ) ≃ Bc :=
  Equiv.ofBijective
    (Quotient.lift (fun O : GF σ => H.A O) fun O O' (h : (O : Be) - O' ∈ H.J) => by
      have := ((mem_J_iff _).mp h).2
      rwa [map_sub, sub_eq_zero] at this)
    ⟨by
      obtain ⟨S⟩ := synthesis_exists σ
      intro x y
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      intro hxy
      exact Quotient.sound (((GF_fibres σ S).2 _ (Subtype.prop _) _ (Subtype.prop _)).mp hxy),
    by
      obtain ⟨S⟩ := synthesis_exists σ
      intro p
      obtain ⟨O, hO, hOp⟩ := (GF_fibres σ S).1 p
      exact ⟨Quotient.mk _ ⟨O, hO⟩, hOp⟩⟩

theorem gfQuotientEquivSet_mk (O : GF σ) :
    gfQuotientEquivSet σ (Quotient.mk _ O) = H.A O :=
  rfl

/-- **(3)** `S_h` and `A` are mutually inverse bijections between `Bc` and the gauge-fixed
classes iff `J = 0`. -/
theorem mutually_inverse_iff (S : SynthesisMap σ) :
    (∀ O ∈ GF σ, S.S (H.A O) = O) ↔ H.J = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro j hj
    have := h j (J_subset_GF σ hj)
    rw [((mem_J_iff j).mp hj).2, S.S0] at this
    exact (AddSubgroup.mem_bot).mpr this.symm
  · intro hJ O hO
    have := (residual_eq_zero_iff σ S O).mp hO
    rw [hJ, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this.symm

/-! ### The total space and split idempotent -/

/-- `Be = ker A ⊕ S_h(Bc)` when `S_h` is additive. -/
theorem total_split (S : Bc →+ Be) (hS : ∀ p, GaugeFixedOver σ p (S p)) :
    IsCompl H.A.ker S.range := by
  constructor
  · rw [AddSubgroup.disjoint_def]
    rintro O hA ⟨p, rfl⟩
    have : p = 0 := by rw [← (hS p).1]; exact hA
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro O _
    have : O = (O - S (H.A O)) + S (H.A O) := by abel
    rw [this]
    refine AddSubgroup.add_mem_sup ?_ ⟨_, rfl⟩
    show H.A (O - S (H.A O)) = 0
    rw [map_sub, (hS _).1, sub_self]

/-- The extension `0 → J → ker A →θ ker q → 0`. -/
theorem kerA_extension :
    H.J ≤ H.A.ker ∧ (∀ O, H.A O = 0 → H.q (H.θ O) = 0) ∧
      (∀ O, H.A O = 0 → (H.θ O = 0 ↔ O ∈ H.J)) ∧
      (∀ f, H.q f = 0 → ∃ O, H.A O = 0 ∧ H.θ O = f) := by
  refine ⟨fun O hO => ((mem_J_iff O).mp hO).2, fun O hA => ?_, fun O hA => ?_, fun f hf => ?_⟩
  · rw [H.square, hA, map_zero]
  · rw [mem_J_iff]; exact ⟨fun h => ⟨h, hA⟩, fun h => h.1⟩
  · obtain ⟨O, h1, h2⟩ := H.exact_right f 0 (by rw [hf, map_zero])
    exact ⟨O, h2, h1⟩

/-! ### The additivity defect (P1 §3.3.6) -/

/-- `Def_h(x, y) = h(x + y) − h(x) − h(y)`. -/
def addDefect (x y : P) : F := σ.h (x + y) - σ.h x - σ.h y

/-- **P1 Lem "Landing"**: `Def_h(x, y) ∈ ker q = im d`. -/
theorem addDefect_mem (x y : P) :
    H.q (addDefect σ x y) = 0 ∧ addDefect σ x y ∈ H.d.range := by
  have h : H.q (addDefect σ x y) = 0 := by
    simp only [addDefect, map_sub, σ.qh]; abel
  exact ⟨h, (H.ker_q _).mp h⟩

/-- **P1 Thm "Additivity in the stable sector"**: if `h` is additive then `Def_h ≡ 0`, `ε` is a
homomorphism, the sum of gauge-fixed classes is gauge-fixed, and the gauge-fixed classes are
`ker ε`, a subgroup. Additive Synthesis maps exist when moreover `J` is divisible. -/
theorem delta_vanishes (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) :
    (∀ x y, addDefect σ x y = 0) ∧ (∀ O O', residual σ (O + O') = residual σ O + residual σ O') ∧
      (∀ O ∈ GF σ, ∀ O' ∈ GF σ, O + O' ∈ GF σ) ∧ GF σ = ((residualHom σ hadd).ker : Set Be) := by
  refine ⟨fun x y => by simp [addDefect, hadd], fun O O' => (residualHom σ hadd).map_add O O',
    fun O hO O' hO' => ?_, rfl⟩
  show residual σ (O + O') = 0
  rw [show residual σ (O + O') = residualHom σ hadd (O + O') from rfl, map_add]
  change residual σ O + residual σ O' = 0
  rw [show residual σ O = 0 from hO, show residual σ O' = 0 from hO', add_zero]

/-! ### The choice of section (P1 Rem "The choice of section, and the flat holonomy") -/

variable (H)

/-- `h + g` is a section for every `g : P → ker q` vanishing at `0`. -/
def Section.add (σ : H.Section) (g : P → H.q.ker) (hg : g 0 = 0) : H.Section where
  h x := σ.h x + g x
  qh x := by rw [map_add, σ.qh, (g x).2, add_zero]
  h0 := by rw [σ.h0, hg]; simp

/-- **The sections form a torsor** over the maps `P → ker q` vanishing at `0`: the difference of
two sections is such a map, and adding it recovers the second section. -/
theorem section_torsor (σ σ' : H.Section) :
    ∃ g : P → H.q.ker, g 0 = 0 ∧ ∀ x, σ'.h x = σ.h x + g x := by
  refine ⟨fun x => ⟨σ'.h x - σ.h x, by
    show H.q (σ'.h x - σ.h x) = 0; rw [map_sub, σ.qh, σ'.qh, sub_self]⟩, ?_, fun x => ?_⟩
  · apply Subtype.ext; simp [σ.h0, σ'.h0]
  · simp

theorem section_torsor_free (σ : H.Section) (g g' : P → H.q.ker)
    (h : ∀ x, σ.h x + g x = σ.h x + g' x) : g = g' :=
  funext fun x => Subtype.ext (add_left_cancel (h x))

/-- The additive sections form a torsor over `Hom(P, ker q)`. -/
theorem additive_section_torsor (h h' : P →+ F) (hq : ∀ x, H.q (h x) = x)
    (hq' : ∀ x, H.q (h' x) = x) : ∃ g : P →+ H.q.ker, ∀ x, h' x = h x + g x := by
  refine ⟨AddMonoidHom.codRestrict (h' - h) H.q.ker fun x => by
    show H.q ((h' - h) x) = 0; simp [hq, hq'], fun x => ?_⟩
  simp

end Hexagon

end SRFormal.Classes
