/-
Stage 25, (8a) (cards 144–146): P1 Cors "Emergence of the BRST Operator", "Emergence of the Ghost
Field" and "The Russian Formula", on a coordinate patch with polynomial coefficients.

The algebroid. On a patch `U` with coordinates `x^μ` (μ < n), the isotropy of the local Atiyah algebroid
(`Atiyah/Local.lean`) is abelian (`br_iso`), and an isotropy section `(0, f)` moves a connection by
`δ_f b = −df` (`lieDeriv_iso`). We take a finite family of isotropy sections with polynomial coefficients,
the gauge modes `φ k`, and polynomial connections `b_μ = Σ_j b_{μ j} ψ_j` in field modes `ψ j` with
`∂_μ φ_k = Σ_j A μ k j ψ_j`. The CE complex is the super algebra of Stage 21 (card 137):
* even: the base coordinates `x^μ` and the connection coefficients `b_{μ j}`;
* odd: `dx^μ`, dual to the base directions, and the ghosts `c_k`, dual to the isotropy directions.
Its differential `d̂` is the Chevalley–Eilenberg differential of the algebroid `TU × (connections ⋊
isotropy)`: on a function it is the anchor, `d̂F = Σ dx^μ ∂_μ F + Σ c_k ρ_k F`, with `ρ_k` the motion of
the connection under `(0, φ_k)`, and on the odd generators it is minus the structure functions, which
vanish (coordinate frame; abelian isotropy).

Proved here:
* (BRST) `d̂ = d + s` with `d` de Rham and `s` the CE differential along the isotropy; `d̂² = 0`,
  `d² = 0`, `s² = 0`, `ds + sd = 0`.
* (ghost) `ϖ = Σ c_k φ_k` is the Maurer–Cartan form of the isotropy: `ι_f ϖ = f`. It is the isotropy
  component of `ω̂ = b − ϖ`, and the ghost number (isotropy degree) is raised by one by `s`, kept by `d`.
* (Russian) **`s b = dϖ` and `s ϖ = 0` are computed from `d̂`**, hence `(d + s)(b − ϖ) = db`, and the
  curvature `d̂ ω̂` (the bracket term vanishes) is horizontal: it has no ghost component.
-/
import SRFormal.Super.Functions
import SRFormal.Atiyah.Local
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation

set_option linter.unusedSectionVars false

namespace SRFormal.Atiyah

open SRFormal.Super MvPolynomial TensorProduct

/-! ### Generic lemmas -/

section Generic

variable {I P : Type*} [CommRing P] [Algebra ℚ P] [Fintype I] [DecidableEq I]

theorem zero_isSDer (s : ℚ) : IsSDer s (0 : 𝒪 I P →ₗ[ℚ] 𝒪 I P) :=
  ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- the square of an odd vector field `Σ θ_{e k} ∂_{u k}` with commuting `u k` vanishes -/
theorem vf_sq_zero {K' : Type*} [Fintype K'] (e : K' → I) (u : K' → P →ₗ[ℚ] P)
    (hu : ∀ k, IsDerP (u k)) (hc : ∀ k l p, u k (u l p) = u l (u k p)) :
    vf (fun k => θ I P (e k)) u 0 ∘ₗ vf (fun k => θ I P (e k)) u 0 = 0 := by
  have hF : IsOddDer (vf (fun k => θ I P (e k)) u 0) :=
    vf_odd hu (fun _ => θ_mem _) (fun _ => Submodule.zero_mem _)
  have hθ : ∀ i, vf (fun k => θ I P (e k)) u 0 (θ I P i) = 0 := fun i => by
    rw [vf_θ _ hu]; rfl
  refine SDer_ext hF.sq.toIsSDer (zero_isSDer 1) Set.univ (Algebra.adjoin_univ ℚ _)
    (fun i => ?_) (fun t _ => ?_)
  · rw [LinearMap.comp_apply, hθ, map_zero, LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, LinearMap.zero_apply, vf_scal, map_sum]
    have step : ∀ k, vf (fun k => θ I P (e k)) u 0 (θ I P (e k) * scal (I := I) (u k t)) =
        -∑ l, θ I P (e k) * (θ I P (e l) * scal (I := I) (u l (u k t))) := fun k => by
      rw [hF.leib1 _ _ (θ_mem _), hθ, zero_mul, zero_add, vf_scal, Finset.mul_sum, neg_smul,
        one_smul]
    rw [Finset.sum_congr rfl (fun k _ => step k), Finset.sum_neg_distrib, neg_eq_zero]
    have hS : ∑ k, ∑ l, θ I P (e k) * (θ I P (e l) * scal (I := I) (u l (u k t))) =
        -∑ k, ∑ l, θ I P (e k) * (θ I P (e l) * scal (I := I) (u l (u k t))) := by
      calc ∑ k, ∑ l, θ I P (e k) * (θ I P (e l) * scal (I := I) (u l (u k t)))
          = ∑ l, ∑ k, θ I P (e k) * (θ I P (e l) * scal (I := I) (u l (u k t))) := Finset.sum_comm
        _ = ∑ l, ∑ k, -(θ I P (e l) * (θ I P (e k) * scal (I := I) (u k (u l t)))) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hc l k, ← mul_assoc, ← mul_assoc, Oodd_anticomm (θ_mem _) (θ_mem _), neg_mul]
        _ = _ := by simp only [Finset.sum_neg_distrib]
    have h2 : (2 : ℚ) • ∑ k, ∑ l, θ I P (e k) * (θ I P (e l) * scal (I := I) (u l (u k t))) = 0 := by
      rw [two_smul]; nth_rw 1 [hS]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- the commutator of an even and an odd superderivation is an odd superderivation -/
theorem comm_isSDer {N F : 𝒪 I P →ₗ[ℚ] 𝒪 I P} (hN : IsEvenDer N) (hF : IsOddDer F) :
    IsSDer (-1) (N ∘ₗ F - F ∘ₗ N) := by
  refine ⟨fun x y hx => ?_, fun x y hx => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [hF.leib0 x y hx, map_add, hN.leib, hN.leib, hN.leib x y, map_add,
      hF.leib0 _ _ (hN.pres0 x hx), hF.leib0 x _ hx]
    simp only [sub_mul, mul_sub]; abel
  · have e1 : N (F (x * y)) = N (F x) * y + F x * N y - (N x * F y + x * N (F y)) := by
      rw [hF.leib1 x y hx, neg_smul, one_smul, ← sub_eq_add_neg, map_sub, hN.leib, hN.leib]
    have e2 : F (N (x * y)) = F (N x) * y - N x * F y + (F x * N y - x * F (N y)) := by
      rw [hN.leib, map_add, hF.leib1 _ _ (hN.pres1 x hx), hF.leib1 x _ hx]
      simp only [neg_smul, one_smul, sub_eq_add_neg]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, e1, e2, neg_smul, one_smul, sub_mul,
      mul_sub]
    abel

end Generic

/-- two derivations of a polynomial ring that send every variable to a constant commute -/
theorem deriv_comm_of_const {σ : Type*} (D E : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (hD : ∀ v, ∃ c, D (X v) = C c) (hE : ∀ v, ∃ c, E (X v) = C c) (p : MvPolynomial σ ℚ) :
    D (E p) = E (D p) := by
  have h : ⁅D, E⁆ = 0 := derivation_ext fun v => by
    obtain ⟨c, hc⟩ := hD v; obtain ⟨c', hc'⟩ := hE v
    simp [Derivation.commutator_apply, hc, hc']
  have := congrArg (fun T : Derivation ℚ _ _ => T p) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

theorem pderiv_X_const {σ : Type*} [DecidableEq σ] (i : σ) :
    ∀ v, ∃ c : ℚ, pderiv i (X v : MvPolynomial σ ℚ) = C c := fun v => by
  by_cases h : v = i
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [pderiv_X, Pi.single_apply, h]⟩

/-! ### The model -/

/-- gauge modes `φ k` (isotropy sections with polynomial coefficients) and field modes `ψ j`, with
`∂_μ φ_k = Σ_j A μ k j ψ_j` -/
structure Modes (n : ℕ) (K J : Type) [Fintype K] [Fintype J] where
  φ : K → MvPolynomial (Fin n) ℚ
  ψ : J → MvPolynomial (Fin n) ℚ
  A : Fin n → K → J → ℚ
  hA : ∀ μ k, pderiv μ (φ k) = ∑ j, A μ k j • ψ j

variable {n : ℕ} {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

variable (n K J) in
/-- even coordinates: `x^μ` and the connection coefficients `b_{μ j}` -/
abbrev PE := MvPolynomial (Fin n ⊕ (Fin n × J)) ℚ

variable (n K J) in
/-- the CE algebra: odd coordinates `dx^μ` and the ghosts `c_k` -/
abbrev OA := 𝒪 (Fin n ⊕ K) (PE n J)

variable (M : Modes n K J)

/-- functions on the patch, inside the even coordinates -/
noncomputable def emb : MvPolynomial (Fin n) ℚ →ₐ[ℚ] PE n J := rename Sum.inl

/-- the motion of the connection coefficients under the isotropy section `(0, φ k)`:
`ρ_k x^ν = 0`, `ρ_k b_{μ j} = −A μ k j` (from `δ_f b = −df`, `lieDeriv_iso`) -/
noncomputable def ρD (k : K) : Derivation ℚ (PE n J) (PE n J) :=
  mkDerivation ℚ (Sum.elim (fun _ => 0) (fun q => C (-M.A q.1 k q.2)))

/-- the base derivatives `∂_μ` -/
noncomputable def dX (μ : Fin n) : PE n J →ₗ[ℚ] PE n J := (pderiv (Sum.inl μ)).toLinearMap

/-- `dx^μ` and the ghosts `c_k` -/
noncomputable abbrev dxθ (μ : Fin n) : OA n K J := θ _ _ (Sum.inl μ)
noncomputable abbrev gh (k : K) : OA n K J := θ _ _ (Sum.inr k)

/-- the anchor components of the CE differential: `∂_μ` on the base, `ρ_k` along the isotropy -/
noncomputable def anch : Fin n ⊕ K → PE n J →ₗ[ℚ] PE n J := Sum.elim dX (fun k => (ρD M k).toLinearMap)

/-- **the CE differential of the algebroid**: `d̂ F = Σ_i θ_i (anchor i) F` on functions, and zero on
the odd generators (the structure functions vanish) -/
noncomputable def dhat : OA n K J →ₗ[ℚ] OA n K J := vf (fun i => θ _ _ i) (anch M) 0

/-- the de Rham differential `d = Σ dx^μ ∂_μ` -/
noncomputable def dR : OA n K J →ₗ[ℚ] OA n K J := vf (fun μ => dxθ μ) dX 0

/-- the CE differential along the isotropy, `s = Σ c_k ρ_k` -/
noncomputable def sB : OA n K J →ₗ[ℚ] OA n K J := vf (fun k => gh k) (fun k => (ρD M k).toLinearMap) 0

/-! ### Derivation lemmas -/

theorem ρD_X_inl (k : K) (ν : Fin n) : ρD M k (X (Sum.inl ν)) = 0 := by
  simp [ρD, mkDerivation_X]

theorem ρD_X_inr (k : K) (μ : Fin n) (j : J) : ρD M k (X (Sum.inr (μ, j))) = C (-M.A μ k j) := by
  simp [ρD, mkDerivation_X]

theorem ρD_const (k : K) : ∀ v, ∃ c, ρD M k (X v) = C c := fun v => by
  rcases v with ν | ⟨μ, j⟩
  · exact ⟨0, by simp [ρD_X_inl]⟩
  · exact ⟨_, ρD_X_inr M k μ j⟩

/-- the isotropy does not move the base -/
theorem ρD_emb (k : K) (p : MvPolynomial (Fin n) ℚ) : ρD M k (emb p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [emb]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i h =>
    rw [map_mul, Derivation.leibniz, h, emb, rename_X, ρD_X_inl]; simp

theorem isDerP_of (D : Derivation ℚ (PE n J) (PE n J)) : IsDerP (D.toLinearMap) :=
  ⟨fun p q => by simp [Derivation.leibniz]; ring⟩

theorem dX_der (μ : Fin n) : IsDerP (dX (J := J) μ) := by unfold dX; exact isDerP_of _

theorem ρ_der (k : K) : IsDerP (ρD M k).toLinearMap := isDerP_of _

theorem anch_der : ∀ i, IsDerP (anch M i) := by
  rintro (μ | k)
  · exact dX_der μ
  · exact ρ_der M k

theorem anch_comm : ∀ (i i' : Fin n ⊕ K) p, anch M i (anch M i' p) = anch M i' (anch M i p) := by
  rintro (_ | k) (_ | k') p
  · exact pderiv_comm _ _ p
  · exact deriv_comm_of_const _ _ (pderiv_X_const _) (ρD_const M k') p
  · exact deriv_comm_of_const _ _ (ρD_const M k) (pderiv_X_const _) p
  · exact deriv_comm_of_const _ _ (ρD_const M k) (ρD_const M k') p

/-! ### Card 144: the BRST operator, `d̂ = d + s` -/

/-- **P1 Cor BRST: `d̂ = d + s`** — the CE differential splits along base and isotropy directions -/
theorem dhat_eq : dhat M = dR (K := K) (J := J) + sB M := by
  ext x
  simp [dhat, dR, sB, vf_apply, Fintype.sum_sum_type, anch, dxθ, gh, add_add_add_comm]

theorem dhat_odd : IsOddDer (dhat M) :=
  vf_odd (anch_der M) (fun _ => θ_mem _) (fun _ => Submodule.zero_mem _)

theorem dR_odd : IsOddDer (dR (n := n) (K := K) (J := J)) :=
  vf_odd dX_der (fun _ => θ_mem _) (fun _ => Submodule.zero_mem _)

theorem sB_odd : IsOddDer (sB M) :=
  vf_odd (fun _ => isDerP_of _) (fun _ => θ_mem _) (fun _ => Submodule.zero_mem _)

/-- `d̂² = 0`: the algebroid differential is a differential -/
theorem dhat_sq : dhat M ∘ₗ dhat M = 0 :=
  vf_sq_zero (fun i => i) (anch M) (anch_der M) (anch_comm M)

/-- `d² = 0` -/
theorem dR_sq : dR (n := n) (K := K) (J := J) ∘ₗ dR = 0 :=
  vf_sq_zero (fun μ => Sum.inl μ) dX dX_der (fun _ _ p => pderiv_comm _ _ p)

/-- `s² = 0`: the BRST operator is nilpotent -/
theorem sB_sq : sB M ∘ₗ sB M = 0 :=
  vf_sq_zero (fun k => Sum.inr k) (fun k => (ρD M k).toLinearMap) (fun _ => isDerP_of _)
    (fun k k' p => deriv_comm_of_const _ _ (ρD_const M k) (ρD_const M k') p)

/-- `ds + sd = 0` -/
theorem dR_sB_anticomm : dR ∘ₗ sB M + sB M ∘ₗ dR = 0 := by
  have h := dhat_sq M
  rw [dhat_eq, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp, dR_sq, sB_sq] at h
  rw [← h]; abel

/-! ### The fields -/

/-- the connection component `b_μ(x) = Σ_j b_{μ j} ψ_j(x)` -/
noncomputable def bμ (μ : Fin n) : PE n J := ∑ j, X (Sum.inr (μ, j)) * emb (M.ψ j)

/-- the connection 1-form `b = Σ dx^μ b_μ` -/
noncomputable def bF : OA n K J := ∑ μ, dxθ μ * scal (bμ M μ)

/-- **the ghost field** `ϖ = Σ_k c_k φ_k(x)` -/
noncomputable def ϖ : OA n K J := ∑ k, gh k * scal (emb (M.φ k))

/-- the algebroid connection form `ω̂ = b − ϖ` -/
noncomputable def ωh : OA n K J := bF M - ϖ M

/-! ### Computing `s` and `d` on the fields -/

theorem ρD_bμ (k : K) (μ : Fin n) : ρD M k (bμ M μ) = -emb (pderiv μ (M.φ k)) := by
  rw [bμ, map_sum, M.hA, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, ρD_emb, ρD_X_inr, smul_zero, zero_add, map_smul, smul_eq_mul,
    MvPolynomial.smul_eq_C_mul, map_neg, mul_neg, mul_comm]

theorem ρ_apply (k : K) (p : PE n J) : (ρD M k).toLinearMap p = ρD M k p := rfl

theorem dX_emb (μ : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    dX μ (emb (J := J) p) = emb (pderiv μ p) :=
  pderiv_rename Sum.inl_injective μ p

theorem scal_neg (p : PE n J) : scal (I := Fin n ⊕ K) (-p) = -scal p := tmul_neg _ _

theorem dR_θ (i : Fin n ⊕ K) : dR (θ (Fin n ⊕ K) (PE n J) i) = 0 := by
  rw [dR, vf_θ _ dX_der]; rfl

theorem sB_θ (i : Fin n ⊕ K) : sB M (θ (Fin n ⊕ K) (PE n J) i) = 0 := by
  rw [sB, vf_θ _ (ρ_der M)]; rfl

/-- the normal form of `dϖ` and `s b` -/
noncomputable def NF : OA n K J :=
  ∑ μ, ∑ k, dxθ μ * (gh k * scal (emb (pderiv μ (M.φ k))))

theorem sB_bF : sB M (bF M) = NF M := by
  rw [bF, map_sum, NF]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [(sB_odd M).leib1 _ _ (θ_mem _), sB_θ, zero_mul, zero_add, sB, vf_scal, neg_smul,
    one_smul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ρ_apply, ρD_bμ, scal_neg, mul_neg, neg_neg]

theorem dR_ϖ : dR (ϖ M) = NF M := by
  rw [ϖ, map_sum, NF, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dR_odd.leib1 _ _ (θ_mem _), dR_θ, zero_mul, zero_add, dR, vf_scal, neg_smul, one_smul,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [dX_emb, dxθ]
  rw [← mul_assoc, ← mul_assoc, Oodd_anticomm (θ_mem _) (θ_mem _), neg_mul, neg_neg]

/-! ### Card 146: the BRST laws and the Russian formula -/

/-- **`s b = dϖ`**, computed from the CE differential -/
theorem s_b : sB M (bF M) = dR (ϖ M) := by rw [sB_bF, dR_ϖ]

/-- **`s ϖ = 0`**, computed from the CE differential (abelian isotropy, `br_iso`) -/
theorem s_ϖ : sB M (ϖ M) = 0 := by
  rw [ϖ, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(sB_odd M).leib1 _ _ (θ_mem _), sB_θ, zero_mul, zero_add, sB, vf_scal]
  simp [ρ_apply, ρD_emb, scal]

/-- **P1 Cor Russian: `(d + s)(b − ϖ) = db`** -/
theorem russian : (dR (n := n) (K := K) (J := J) + sB M) (bF M - ϖ M) = dR (bF M) := by
  rw [LinearMap.add_apply, map_sub, map_sub, s_b, s_ϖ]; abel

/-- the same through `d̂` -/
theorem russian_dhat : dhat M (ωh M) = dR (bF M) := by rw [dhat_eq, ωh, russian]

theorem dθ_inr_dxθ (k : K) (μ : Fin n) : dθ (PE n J) (Sum.inr k) (dxθ (K := K) μ) = 0 := by
  simp [dxθ, dθ_θ]

/-- the curvature `Ω = d̂ ω̂ + ½[ω̂, ω̂]` (the bracket term vanishes: `br_iso`) -/
noncomputable def Ω : OA n K J := dhat M (ωh M)

/-- **horizontality**: the curvature has no ghost component -/
theorem Ω_horizontal (k : K) : dθ (PE n J) (Sum.inr k) (Ω M) = 0 := by
  rw [Ω, russian_dhat, bF, map_sum, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [dR_odd.leib1 _ _ (θ_mem _), dR_θ, zero_mul, zero_add, map_smul, dR, vf_scal, Finset.mul_sum,
    map_sum]
  refine (smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun ν _ => ?_)))
  rw [dθ_mul_odd _ (θ_mem _), dθ_mul_odd _ (θ_mem _), dθ_scal]
  simp [dθ_θ]

/-! ### Card 145: the ghost field is the Maurer–Cartan form of the isotropy -/

/-- the contraction with an isotropy section `f = Σ f_k φ_k` -/
noncomputable def ιf (f : K → ℚ) : OA n K J →ₗ[ℚ] OA n K J := ∑ k, f k • dθ (PE n J) (Sum.inr k)

theorem dθ_inr_gh_scal (l k : K) (p : PE n J) :
    dθ (PE n J) (Sum.inr l) (gh k * scal p) = if l = k then scal p else 0 := by
  rw [dθ_mul_odd _ (θ_mem _), dθ_scal, mul_zero, sub_zero, dθ_θ]
  simp only [Sum.inr.injEq]
  split_ifs <;> simp

theorem dθ_inr_bF (l : K) : dθ (PE n J) (Sum.inr l) (bF M) = 0 := by
  rw [bF, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [dθ_mul_odd _ (θ_mem _), dθ_scal, mul_zero, sub_zero, dθ_inr_dxθ, zero_mul]

/-- **`ϖ` is the Maurer–Cartan form `e^a ⊗ e_a`**: it returns every isotropy section -/
theorem ϖ_MC (f : K → ℚ) : ιf f (ϖ M) = scal (emb (∑ k, f k • M.φ k)) := by
  rw [ιf, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ϖ, map_sum, dθ_inr_gh_scal, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [map_sum, map_smul, scal, tmul_sum, tmul_smul]

/-- the isotropy component of `ω̂ = b − ϖ` is `−ϖ`: `ι_f ω̂ = −f` -/
theorem ωh_iso (f : K → ℚ) : ιf f (ωh M) = -scal (emb (∑ k, f k • M.φ k)) := by
  rw [ωh, map_sub, ← ϖ_MC]
  simp [ιf, dθ_inr_bF]

theorem dθ_inl_ϖ (μ : Fin n) : dθ (PE n J) (Sum.inl μ) (ϖ M) = 0 := by
  rw [ϖ, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [dθ_mul_odd _ (θ_mem _), dθ_scal, mul_zero, sub_zero, dθ_θ]; simp

/-- its base component is the connection: `ι_{∂_μ} ω̂ = b_μ` -/
theorem ωh_base (μ : Fin n) : dθ (PE n J) (Sum.inl μ) (ωh M) = scal (bμ M μ) := by
  rw [ωh, map_sub, dθ_inl_ϖ, sub_zero, bF, map_sum]
  simp only [dθ_mul_odd _ (θ_mem _), dθ_scal, mul_zero, sub_zero, dxθ, dθ_θ, Sum.inl.injEq,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- the ghost number: the degree in the isotropy generators, `N = Σ c_k ∂/∂c_k` -/
noncomputable def Ngh : OA n K J →ₗ[ℚ] OA n K J :=
  vf (K := Empty) Empty.elim Empty.elim (Sum.elim (fun _ => 0) (fun k => gh k))

theorem Ngh_even : IsEvenDer (Ngh (n := n) (K := K) (J := J)) :=
  vf_even (fun e => e.elim) (fun e => e.elim) (by
    rintro (μ | k)
    · exact Submodule.zero_mem _
    · exact θ_mem _)

theorem Ngh_θ (i : Fin n ⊕ K) :
    Ngh (θ (Fin n ⊕ K) (PE n J) i) = Sum.elim (fun _ => 0) (fun k => gh k) i := by
  rw [Ngh, vf_θ _ (fun e => e.elim)]

theorem Ngh_scal (p : PE n J) : Ngh (scal (I := Fin n ⊕ K) p) = 0 := by
  rw [Ngh, vf_scal]; simp

/-- **`s` raises the ghost number by one**: `[N, s] = s` -/
theorem Ngh_sB : Ngh ∘ₗ sB M - sB M ∘ₗ Ngh = sB M := by
  refine SDer_ext (comm_isSDer Ngh_even (sB_odd M)) (sB_odd M).toIsSDer Set.univ
    (Algebra.adjoin_univ ℚ _) (fun i => ?_) (fun t _ => ?_)
  · rcases i with μ | k
    · simp [sB_θ, Ngh_θ]
    · simp [sB_θ, Ngh_θ, gh]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Ngh_scal, map_zero, sub_zero]
    rw [sB, vf_scal, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Ngh_even.leib, Ngh_scal, mul_zero, add_zero, Ngh_θ]; rfl

/-- **`d` keeps the ghost number**: `[N, d] = 0` -/
theorem Ngh_dR : Ngh ∘ₗ dR - dR ∘ₗ Ngh = (0 : OA n K J →ₗ[ℚ] OA n K J) := by
  refine SDer_ext (comm_isSDer Ngh_even dR_odd) (zero_isSDer (-1)) Set.univ
    (Algebra.adjoin_univ ℚ _) (fun i => ?_) (fun t _ => ?_)
  · rcases i with μ | k
    · simp [dR_θ, Ngh_θ]
    · simp [dR_θ, Ngh_θ, gh]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Ngh_scal, map_zero, sub_zero,
      LinearMap.zero_apply]
    rw [dR, vf_scal, map_sum]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [Ngh_even.leib, Ngh_scal, mul_zero, add_zero, Ngh_θ]; simp

/-- `ϖ` has ghost number one, `b` ghost number zero -/
theorem Ngh_ϖ : Ngh (ϖ M) = ϖ M := by
  rw [ϖ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ngh_even.leib, Ngh_scal, mul_zero, add_zero, Ngh_θ]; rfl

theorem Ngh_bF : Ngh (bF M) = 0 := by
  rw [bF, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [Ngh_even.leib, Ngh_scal, mul_zero, add_zero, Ngh_θ]; simp

/-! ### Non-vacuity -/

/-- the augmentation `𝒪 → P` (Grassmann degree 0) -/
noncomputable def augP : OA n K J →ₗ[ℚ] PE n J :=
  TensorProduct.lift ((LinearMap.lsmul ℚ (PE n J)).compl₁₂
    (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := Fin n ⊕ K → ℚ)).toLinearMap LinearMap.id)

theorem augP_scal (p : PE n J) : augP (scal (I := Fin n ⊕ K) p) = p := by
  simp [augP, scal]

theorem scal_injective : Function.Injective (scal (I := Fin n ⊕ K) (P := PE n J)) :=
  fun p q h => by rw [← augP_scal (K := K) p, h, augP_scal]

theorem emb_injective : Function.Injective (emb (n := n) (J := J)) :=
  rename_injective _ Sum.inl_injective

theorem dθ_inl_dxθ_gh (μ x : Fin n) (k' : K) (q : PE n J) :
    dθ (PE n J) (Sum.inl μ) (dxθ (K := K) x * (gh k' * scal q)) =
      if μ = x then gh k' * scal q else 0 := by
  rw [dθ_mul_odd _ (θ_mem _), dθ_mul_odd _ (θ_mem _), dθ_scal, dθ_θ, dθ_θ]
  simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, sub_zero]
  split_ifs <;> simp

/-- extracting the `dx^μ c_k` coefficient of `dϖ = s b` -/
theorem NF_coeff (μ : Fin n) (k : K) :
    dθ (PE n J) (Sum.inr k) (dθ (PE n J) (Sum.inl μ) (NF M)) = scal (emb (pderiv μ (M.φ k))) := by
  rw [NF, map_sum]
  simp only [map_sum, dθ_inl_dxθ_gh]
  rw [Finset.sum_eq_single μ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp [dθ_inr_gh_scal]

theorem dθ_inl_dxθ_dxθ (μ ν a c : Fin n) (q : PE n J) :
    dθ (PE n J) (Sum.inl ν) (dθ (PE n J) (Sum.inl μ) (dxθ (K := K) a * (dxθ c * scal q))) =
      (if μ = a then if ν = c then scal q else 0 else 0) -
        (if μ = c then if ν = a then scal q else 0 else 0) := by
  rw [dθ_mul_odd _ (θ_mem _), dθ_mul_odd _ (θ_mem _), dθ_scal, dθ_θ, dθ_θ]
  simp only [Sum.inl.injEq, mul_zero, sub_zero]
  split_ifs <;> subst_vars <;> simp [dθ_mul_odd _ (θ_mem _), dθ_scal, dθ_θ] <;> simp_all

/-- **the curvature `F = db` in components**: `F_{μν} = ∂_μ b_ν − ∂_ν b_μ` -/
theorem db_coeff (μ ν : Fin n) :
    dθ (PE n J) (Sum.inl ν) (dθ (PE n J) (Sum.inl μ) (dR (bF M))) =
      scal (dX μ (bμ M ν) - dX ν (bμ M μ)) := by
  have e : dR (bF M) = -∑ a, ∑ c, dxθ (K := K) a * (dxθ c * scal (dX c (bμ M a))) := by
    rw [bF, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dR_odd.leib1 _ _ (θ_mem _), dR_θ, zero_mul, zero_add, dR, vf_scal, Finset.mul_sum,
      neg_smul, one_smul]
  rw [e, map_neg, map_neg]
  simp only [map_sum, dθ_inl_dxθ_dxθ, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', scal, tmul_sub]

/-- **`s b = dϖ` is not `0 = 0`**: it is non-zero as soon as one gauge mode is not constant (in the
CE complex of the Atiyah algebroid of a fixed bundle with a fixed connection both sides vanish) -/
theorem s_b_ne_zero {μ : Fin n} {k : K} (h : pderiv μ (M.φ k) ≠ 0) : sB M (bF M) ≠ 0 := by
  intro h0
  have := NF_coeff M μ k
  rw [← sB_bF, h0, map_zero, map_zero] at this
  exact h (emb_injective (scal_injective (by rw [← this, map_zero]; simp [scal])))

/-- **P1's ghost sign is needed**: with `ω̂ = b + ϖ` the Russian formula fails -/
theorem russian_wrong_sign {μ : Fin n} {k : K} (h : pderiv μ (M.φ k) ≠ 0) :
    dhat M (bF M + ϖ M) ≠ dR (bF M) := by
  intro h0
  rw [dhat_eq, LinearMap.add_apply, map_add, map_add, s_b, s_ϖ, add_zero, add_assoc] at h0
  have h1 : (2 : ℚ) • dR (ϖ M) = 0 := by rw [two_smul]; simpa using h0
  exact s_b_ne_zero M h (by rw [s_b]; exact (smul_eq_zero.mp h1).resolve_left two_ne_zero)

/-! ### Every finite family of polynomial gauge parameters gives a model -/

/-- field modes the derivatives of the gauge modes -/
noncomputable def derivModes (φ : K → MvPolynomial (Fin n) ℚ) : Modes n K (K × Fin n) where
  φ := φ
  ψ q := pderiv q.2 (φ q.1)
  A μ k q := if q = (k, μ) then 1 else 0
  hA μ k := by simp [ite_smul, Finset.sum_ite_eq']

end SRFormal.Atiyah

namespace SRFormal.Atiyah

open MvPolynomial

/-- the instance on a 2-dimensional patch with the single gauge mode `x⁰ x¹` -/
noncomputable def M₂ : Modes 2 Unit (Unit × Fin 2) := derivModes (fun _ => X 0 * X 1)

theorem M₂_nonconst : pderiv 0 (M₂.φ ()) ≠ 0 := by
  simp [M₂, derivModes, pderiv_X, Pi.single_apply, X_ne_zero]

theorem M₂_s_b_ne_zero : sB M₂ (bF M₂) ≠ 0 := s_b_ne_zero M₂ M₂_nonconst

/-- **the Russian formula is not `0 = 0` either**: the curvature `F = db` of the general polynomial
connection is non-zero (`F₀₁ = b_{1,(x⁰)} − b_{0,(x¹)}`) -/
theorem M₂_F_ne_zero : dR (bF M₂) ≠ 0 := by
  intro h
  have := db_coeff M₂ 0 1
  rw [h, map_zero, map_zero] at this
  have h2 := congrArg (fun x => eval (fun v => Sum.elim (fun _ => (0 : ℚ))
    (fun q => if q = (1, ((), 1)) then 1 else 0) v) (augP (K := Unit) x)) this
  simp [augP_scal, bμ, dX, M₂, derivModes, emb, pderiv_X, Pi.single_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two] at h2

theorem M₂_wrong_sign : dhat M₂ (bF M₂ + ϖ M₂) ≠ dR (bF M₂) := russian_wrong_sign M₂ M₂_nonconst

end SRFormal.Atiyah
