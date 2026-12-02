/-
Step 5 (card 169): Lie differentiation of the automorphisms of a trivial U(1)-bundle, on a chart.

P1 Thm 5.1 (thm:lie-diff-BV): "𝔏𝔦𝔢(Aut(𝒪)) ≃ 𝒜 is canonically isomorphic to the Čech presentation
L_{g_ij} of the Atiyah Lie algebroid"; P1 Rem "Relation to the classical Atiyah sequence": "The
identification of infinitesimal bundle automorphisms with the Atiyah Lie algebroid is due to Atiyah's
original construction". P1 §5.2: "an infinitesimal automorphism is parameterized by a pair (v, f_i)".

Card 147 took Atiyah's local description `v + f ∂_θ` as the *definition* of an infinitesimal automorphism
(cited). Here it is a theorem in the chart model of card 147. An infinitesimal automorphism of the
trivial bundle U × U(1) is a vector field on it that is invariant under the U(1)-action, whose generator
is ∂_θ: a derivation of the chart's functions commuting with ∂_θ (`IsInfAut`). Proved:
* `dθ_eq_zero_iff`: the θ-free functions are exactly the base functions (characteristic 0);
* **`isInfAut_iff`**: D is an infinitesimal automorphism iff D = v + f ∂_θ for a vector field v on the base
  and a base function f, and the pair is unique (`lift_injective`) — Atiyah's description, on a chart;
* **`thm51`**: families of infinitesimal automorphisms, one per chart, that respect the gluing are exactly
  the elements of L_{g_ij} (with card 147's `compatible_iff`).
-/
import SRFormal.Atiyah.Patching

namespace SRFormal.Atiyah.Patching

open MvPolynomial

variable {n : ℕ}

variable (n) in
/-- the generator of the U(1)-action on a chart, `∂_θ` -/
noncomputable def dθ : Derivation ℚ (OC n) (OC n) := pderiv (Sum.inr ())

/-- **𝔏𝔦𝔢(Aut 𝒪) on a chart**: U(1)-invariant vector fields, i.e. derivations commuting with `∂_θ` -/
def IsInfAut (D : Derivation ℚ (OC n) (OC n)) : Prop := ∀ p, D (dθ n p) = dθ n (D p)

/-- θ-free functions are base functions -/
theorem dθ_eq_zero_iff (p : OC n) : dθ n p = 0 ↔ ∃ q, emb q = p := by
  constructor
  · intro h
    have hv : ∀ i ∈ p.vars, i ∈ Set.range (Sum.inl : Fin n → Fin n ⊕ Unit) := by
      intro i hi
      rcases i with μ | u
      · exact ⟨μ, rfl⟩
      · exfalso
        obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support _).1 hi
        have hpos : d (Sum.inr u) ≠ 0 := Finsupp.mem_support_iff.1 hdi
        set m := d - Finsupp.single (Sum.inr u) 1 with hm
        have hmd : m + Finsupp.single (Sum.inr u) 1 = d := by
          ext j
          by_cases hj : j = Sum.inr u
          · subst hj; simp [hm]; omega
          · simp [hm, Ne.symm hj]
        have hc := congrArg (fun q : OC n => q.coeff m) h
        simp only [dθ, coeff_pderiv, hmd, AddMonoidAlgebra.coeff_zero] at hc
        have : (u : Unit) = () := rfl
        subst this
        have hne : ((m (Sum.inr ()) : ℚ) + 1) ≠ 0 := by positivity
        exact (mem_support_iff.1 hd) ((mul_eq_zero.1 hc).resolve_right hne)
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p Sum.inl Sum.inl_injective hv
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    simp only [dθ, emb]
    exact pderiv_eq_zero_of_notMem_vars (by
      intro hmem
      obtain ⟨μ, -, hμ⟩ := (vars_rename _ _ hmem |> Finset.mem_image.1)
      exact Sum.inl_ne_inr hμ)

theorem dθ_emb (q : RB n) : dθ n (emb q) = 0 := (dθ_eq_zero_iff _).2 ⟨q, rfl⟩

theorem dθ_θc : dθ n θc = 1 := by simp [dθ, θc, pderiv_X]

/-- the lifts `v + f ∂_θ` are infinitesimal automorphisms -/
theorem lift_isInfAut (v : Derivation ℚ (RB n) (RB n)) (f : RB n) : IsInfAut (lift v f) := by
  -- the commutator [lift v f, ∂_θ] is a derivation vanishing on the generators
  have key : ⁅lift v f, dθ n⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    rintro (μ | u)
    · have h0 : dθ n (X (Sum.inl μ)) = 0 := by simp [dθ, pderiv_X]
      rw [Derivation.commutator_apply, lift_X_inl, h0, map_zero, dθ_emb, sub_zero]; rfl
    · rw [Derivation.commutator_apply]
      have h1 : dθ n (X (Sum.inr u)) = 1 := by simp [dθ, pderiv_X]
      have h2 : lift v f (X (Sum.inr u)) = emb f := by simp [lift, mkDerivation_X]
      rw [h1, h2, Derivation.map_one_eq_zero, dθ_emb, sub_zero]; rfl
  intro p
  have := congrArg (fun E : Derivation ℚ (OC n) (OC n) => E p) key
  simp only [Derivation.commutator_apply] at this
  exact (sub_eq_zero.1 this)

/-- **Atiyah's description on a chart**: the infinitesimal automorphisms are exactly the `v + f ∂_θ` -/
theorem isInfAut_iff (D : Derivation ℚ (OC n) (OC n)) :
    IsInfAut D ↔ ∃ v f, D = lift v f := by
  constructor
  · intro hD
    -- D sends base functions to θ-free functions, and θ to a θ-free function
    have hfree : ∀ q : RB n, ∃ q', emb q' = D (emb q) := fun q => (dθ_eq_zero_iff _).1 (by
      rw [← hD, dθ_emb, map_zero])
    have hθ : ∃ f, emb f = D θc := (dθ_eq_zero_iff _).1 (by
      rw [← hD, dθ_θc, Derivation.map_one_eq_zero])
    choose g hg using hfree
    obtain ⟨f, hf⟩ := hθ
    -- the base vector field v = emb⁻¹ ∘ D ∘ emb
    let v : Derivation ℚ (RB n) (RB n) :=
      { toFun := g
        map_add' := fun a b => emb_injective (by simp [hg])
        map_smul' := fun c a => emb_injective (by simp [hg])
        map_one_eq_zero' := emb_injective (by simp [hg, Derivation.map_one_eq_zero])
        leibniz' := fun a b => emb_injective (by simp [hg, Derivation.leibniz]) }
    refine ⟨v, f, MvPolynomial.derivation_ext ?_⟩
    rintro (μ | u)
    · rw [lift_X_inl]
      show D (X (Sum.inl μ)) = emb (g (X μ))
      rw [hg]; simp [emb]
    · have : lift v f (X (Sum.inr u)) = emb f := by simp [lift, mkDerivation_X]
      rw [this, hf]; rfl
  · rintro ⟨v, f, rfl⟩
    exact lift_isInfAut v f

/-- the pair `(v, f)` of an infinitesimal automorphism is unique -/
theorem lift_injective {v v' : Derivation ℚ (RB n) (RB n)} {f f' : RB n}
    (h : lift v f = lift v' f') : v = v' ∧ f = f' := by
  refine ⟨MvPolynomial.derivation_ext fun μ => emb_injective ?_, emb_injective ?_⟩
  · have := congrArg (fun E : Derivation ℚ (OC n) (OC n) => E (X (Sum.inl μ))) h
    simpa [lift_X_inl] using this
  · have := congrArg (fun E : Derivation ℚ (OC n) (OC n) => E (X (Sum.inr ()))) h
    simpa [lift, mkDerivation_X] using this

variable {ι : Type*}

/-- a family of infinitesimal automorphisms, one per chart, respects the gluing `θ_i = θ_j + λ_ij` -/
def RespectsGluing (lam : ι → ι → RB n) (D : ι → Derivation ℚ (OC n) (OC n)) : Prop :=
  ∀ i j p, D j (glue (lam i j) p) = glue (lam i j) (D i p)

/-- **P1 Thm 5.1, on the chart model**: the infinitesimal automorphisms of the glued bundle — families of
U(1)-invariant vector fields on the charts that respect the gluing — are exactly the elements of the
Čech presentation `L_{g_ij}`, through `(v, {f_i}) ↦ {v + f_i ∂_θ}` -/
theorem thm51 [Nonempty ι] (lam : ι → ι → RB n) (D : ι → Derivation ℚ (OC n) (OC n)) :
    ((∀ i, IsInfAut (D i)) ∧ RespectsGluing lam D) ↔ ∃ a ∈ Lg lam, ∀ i, D i = lift a.1 (a.2 i) := by
  constructor
  · rintro ⟨hD, hg⟩
    choose v f hvf using fun i => (isInfAut_iff (D i)).1 (hD i)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    -- the base vector fields agree: the gluing fixes base functions
    have hv : ∀ i, v i = v i₀ := fun i => MvPolynomial.derivation_ext fun μ => emb_injective (by
      have h1 := hg i₀ i (emb (X μ))
      rw [glue_emb, hvf i, hvf i₀, lift_emb, lift_emb, glue_emb] at h1
      exact h1)
    have hD' : ∀ i, D i = lift (v i₀) (f i) := fun i => (hvf i).trans (by rw [hv i])
    refine ⟨(v i₀, f), fun i j => ?_, hD'⟩
    rw [← compatible_iff]
    intro p
    have h2 := hg i j p
    rw [hD' i, hD' j] at h2
    exact h2
  · rintro ⟨a, ha, hD⟩
    refine ⟨fun i => by rw [hD]; exact lift_isInfAut _ _, fun i j p => ?_⟩
    rw [hD, hD]
    exact (compatible_iff a.1 (a.2 i) (a.2 j) (lam i j)).2 (ha i j) p

end SRFormal.Atiyah.Patching
