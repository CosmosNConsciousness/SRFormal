/-
# Explicit Synthesis maps (P1 Thm 3.3(i), finitely generated case)

P1 Thm thm:unit (i): "Hence Synthesis maps exist, additive ones when `h` is additive, which holds
constructively when `π₀Becoming_ω(X)` is free and in general by the injectivity of the divisible
group `J(X)`".

Here `Bc = π₀Becoming(X)` is finitely generated, given as a finite direct sum of cyclic groups
`Bc ≃+ Π i, ZMod (n i)` (`n i = 0`: a copy of `ℤ`), and `J` is a quotient of a real vector space,
`π : V →+ J` surjective. No injectivity (Baer) is used:

* `split_of_generators`: lifts `O i` of the generators with `n i • O i ∈ J` are corrected by an
  explicit `n i`-th root in `J`, `π ((n i)⁻¹ • v i)` with `π (v i) = n i • O i`, so that
  `n i • O' i = 0`; then `ZMod.lift` extends them additively.
* `additive_synthesis_exists_fin`: **additive Synthesis maps** when `h` is additive (the lifts are
  gauge-fixed; `n i • O i` is gauge-fixed over `0`, so it lies in `J`).
* `explicitSynthesis`: **the non-additive Synthesis map made explicit**: an additive lift `S₀` of
  `A`, corrected in curvature by a Hodge section `K` of `d` through the hexagon's diagonal
  `a : D → Be`: `S p = S₀ p + a (K (h (ch p) − θ (S₀ p)))`. No choice per coset.
* `additiveLift_exists_fin`: the additive lift `S₀`, from the generators: `O i − a (K (θ (O i)))`
  has `n i`-th multiple in `J`; divide as above.
* `*_fg`: the same for `[AddGroup.FG Bc]`, through the structure theorem.

The choices made are of finitely many lifts (generators and their multiples), never one per coset.
-/
import SRFormal.Classes.Basic
import SRFormal.Classes.U1

namespace SRFormal.Classes.Hexagon

open SRFormal.U1

variable {Be Bc F P L D : Type*} [AddCommGroup Be] [AddCommGroup Bc] [AddCommGroup F]
  [AddCommGroup P] [AddCommGroup L] [AddCommGroup D] {H : Hexagon Be Bc F P L D}

/-! ### Division in `J` -/

/-- **Explicit division in `J`**: if `J` is a quotient of a real vector space by `π`, then
`π (n⁻¹ • v)` is an `n`-th root of `π v`. -/
theorem div_J {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V →+ H.J) {n : ℕ} (hn : n ≠ 0)
    (v : V) : n • π ((n : ℝ)⁻¹ • v) = π v := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]

/-- `n • Pi.single i 1 = 0` in `Π j, ZMod (n j)`. -/
theorem nsmul_single_eq_zero {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (i : ι) :
    (n i • (Pi.single i (1 : ZMod (n i)) : (j : ι) → ZMod (n j))) = 0 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-! ### The splitting on the generators -/

/-- **The splitting on the generators.** Lifts `O i ∈ G` of the generators of
`Bc ≃+ Π i, ZMod (n i)` with `n i • O i ∈ J` give an additive `S : Bc →+ Be` into `G` with
`A ∘ S = id`, by explicit division in `J`. -/
theorem split_of_generators {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (e : Bc ≃+ ((i : ι) → ZMod (n i))) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (π : V →+ H.J) (hπ : Function.Surjective π) (G : AddSubgroup Be) (hJG : H.J ≤ G)
    (O : ι → Be) (hOG : ∀ i, O i ∈ G) (hOA : ∀ i, H.A (O i) = e.symm (Pi.single i 1))
    (hOJ : ∀ i, n i • O i ∈ H.J) :
    ∃ S : Bc →+ Be, (∀ p, S p ∈ G) ∧ ∀ p, H.A (S p) = p := by
  classical
  -- `v i` lifts `n i • O i` to `V`
  choose v hv using fun i => hπ ⟨n i • O i, hOJ i⟩
  -- the correction `c i`, an explicit `n i`-th root of `n i • O i` in `J`
  set c : ι → Be := fun i => ((π ((n i : ℝ)⁻¹ • v i) : H.J) : Be) with hc
  have hcJ : ∀ i, c i ∈ H.J := fun i => (π _).2
  have hcA : ∀ i, H.A (c i) = 0 := fun i => ((mem_J_iff _).mp (hcJ i)).2
  have hnc : ∀ i, n i ≠ 0 → n i • c i = n i • O i := fun i hn => by
    have h := congrArg Subtype.val (div_J π hn (v i))
    rw [hv i] at h
    simpa [hc] using h
  let O' : ι → G := fun i => ⟨O i - c i, G.sub_mem (hOG i) (hJG (hcJ i))⟩
  have hO' : ∀ i, (n i : ℤ) • O' i = 0 := by
    intro i
    apply Subtype.ext
    show (n i : ℤ) • (O i - c i) = 0
    rw [natCast_zsmul, nsmul_sub]
    by_cases hn : n i = 0
    · simp [hn]
    · rw [hnc i hn, sub_self]
  let ψ : ∀ i, ZMod (n i) →+ G := fun i =>
    ZMod.lift (n i) ⟨zmultiplesHom G (O' i), by simpa using hO' i⟩
  have hψ1 : ∀ i, ψ i 1 = O' i := fun i => by
    have : (1 : ZMod (n i)) = ((1 : ℤ) : ZMod (n i)) := by simp
    rw [this]
    exact (ZMod.lift_coe (n i) ⟨zmultiplesHom G (O' i), by simpa using hO' i⟩ 1).trans
      (by simp)
  let SG : ((i : ι) → ZMod (n i)) →+ G :=
    ∑ i, (ψ i).comp (Pi.evalAddMonoidHom (fun i => ZMod (n i)) i)
  have hSG : ∀ i, SG (Pi.single i 1) = O' i := fun i => by
    simp only [SG, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, Pi.evalAddMonoidHom_apply]
    rw [Finset.sum_eq_single i]
    · simp [hψ1]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have key : H.A.comp (G.subtype.comp SG) = e.symm.toAddMonoidHom := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have hs : (Pi.single i ((k : ZMod (n i))) : (j : ι) → ZMod (n j))
        = k • (Pi.single i (1 : ZMod (n i)) : (j : ι) → ZMod (n j)) := by
      rw [← Pi.single_smul]; simp
    rw [hs, map_zsmul, map_zsmul]
    congr 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype, hSG,
      AddEquiv.coe_toAddMonoidHom]
    show H.A (O i - c i) = _
    rw [map_sub, hcA, sub_zero, hOA]
  refine ⟨G.subtype.comp (SG.comp e.toAddMonoidHom), fun p => (SG (e p)).2, fun p => ?_⟩
  have := DFunLike.congr_fun key (e p)
  simpa using this

variable (σ : H.Section)

/-- **P1 Thm 3.3(i), finitely generated case, by explicit division.** When `h` is additive,
`π₀Becoming(X) ≃+ Π i, ZMod (n i)` and `J` is a quotient of a real vector space, additive
Synthesis maps exist. -/
theorem additive_synthesis_exists_fin (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (e : Bc ≃+ ((i : ι) → ZMod (n i)))
    {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V →+ H.J) (hπ : Function.Surjective π) :
    ∃ S : Bc →+ Be, ∀ p, GaugeFixedOver σ p (S p) := by
  classical
  choose O hO using fun i => gaugeFixed_coset σ (e.symm (Pi.single i 1))
  have hOA : ∀ i, H.A (O i) = e.symm (Pi.single i 1) := fun i => (hO i).1.1
  have hOG : ∀ i, O i ∈ gfSubgroup σ hadd := fun i => by
    show H.θ (O i) = σ.h (H.ch (H.A (O i)))
    rw [(hO i).1.2, hOA]
  have hOJ : ∀ i, n i • O i ∈ H.J := by
    intro i
    have hA : H.A (n i • O i) = 0 := by
      rw [map_nsmul, hOA, ← map_nsmul, nsmul_single_eq_zero, map_zero]
    have hθ : H.θ (n i • O i) = σ.h (H.ch (H.A (n i • O i))) :=
      (gfSubgroup σ hadd).nsmul_mem (hOG i) (n i)
    rw [hA, map_zero, σ.h0] at hθ
    exact (mem_J_iff _).mpr ⟨hθ, hA⟩
  obtain ⟨S, hSG, hSA⟩ := split_of_generators n e π hπ (gfSubgroup σ hadd)
    (J_le_gfSubgroup σ hadd) O hOG hOA hOJ
  refine ⟨S, fun p => ⟨hSA p, ?_⟩⟩
  have : H.θ (S p) = σ.h (H.ch (H.A (S p))) := hSG p
  rw [this, hSA p]

/-! ### The explicit non-additive Synthesis map -/

variable (H) in
/-- The hexagon's diagonal `a : D → Be` (`Π_dR Ê → Ê`, topologically trivial classes):
`θ ∘ a = d` and `A ∘ a = 0`. -/
structure Diagonal where
  a : D →+ Be
  θa : ∀ x, H.θ (a x) = H.d x
  Aa : ∀ x, H.A (a x) = 0

variable (H) in
/-- A Hodge section of `d` from the metric data: `K : F →+ D` with `d (K f) = f` on `ker q = im d`
(for forms, `K = d* G`). -/
structure HodgeSection where
  K : F →+ D
  dK : ∀ f, H.q f = 0 → H.d (K f) = f

/-- **The explicit Synthesis map**: an additive lift `S₀` of `A`, corrected in curvature,
`S p = S₀ p + a (K (h (ch p) − θ (S₀ p)))`. -/
def explicitSynthesis (Δ : Diagonal H) (Kh : HodgeSection H) (S₀ : Bc →+ Be)
    (hS₀ : ∀ p, H.A (S₀ p) = p) : SynthesisMap σ where
  S p := S₀ p + Δ.a (Kh.K (σ.h (H.ch p) - H.θ (S₀ p)))
  gf p := by
    refine ⟨by rw [map_add, Δ.Aa, add_zero, hS₀], ?_⟩
    have hq : H.q (σ.h (H.ch p) - H.θ (S₀ p)) = 0 := by
      rw [map_sub, σ.qh, H.square, hS₀, sub_self]
    rw [map_add, Δ.θa, Kh.dK _ hq, add_sub_cancel]
  S0 := by simp [σ.h0]

theorem explicitSynthesis_apply (Δ : Diagonal H) (Kh : HodgeSection H) (S₀ : Bc →+ Be)
    (hS₀ : ∀ p, H.A (S₀ p) = p) (p : Bc) :
    (explicitSynthesis σ Δ Kh S₀ hS₀).S p = S₀ p + Δ.a (Kh.K (σ.h (H.ch p) - H.θ (S₀ p))) :=
  rfl

/-- When `h` is additive, the explicit Synthesis map is additive. -/
theorem explicitSynthesis_add (Δ : Diagonal H) (Kh : HodgeSection H) (S₀ : Bc →+ Be)
    (hS₀ : ∀ p, H.A (S₀ p) = p) (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y) (p p' : Bc) :
    (explicitSynthesis σ Δ Kh S₀ hS₀).S (p + p') =
      (explicitSynthesis σ Δ Kh S₀ hS₀).S p + (explicitSynthesis σ Δ Kh S₀ hS₀).S p' := by
  simp only [explicitSynthesis_apply, map_add, map_sub, hadd]
  abel

include σ in
/-- **The additive lift on the generators**, corrected in curvature: `O i − a (K (θ (O i)))` has
`n i`-th multiple in `J`; divide in `J`. -/
theorem additiveLift_exists_fin (Δ : Diagonal H) (Kh : HodgeSection H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (e : Bc ≃+ ((i : ι) → ZMod (n i)))
    {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V →+ H.J) (hπ : Function.Surjective π) :
    ∃ S₀ : Bc →+ Be, ∀ p, H.A (S₀ p) = p := by
  classical
  choose O hO using fun i => gaugeFixed_coset σ (e.symm (Pi.single i 1))
  have hOA : ∀ i, H.A (O i) = e.symm (Pi.single i 1) := fun i => (hO i).1.1
  set P' : ι → Be := fun i => O i - Δ.a (Kh.K (H.θ (O i))) with hP'
  have hPA : ∀ i, H.A (P' i) = e.symm (Pi.single i 1) := fun i => by
    rw [hP', map_sub, Δ.Aa, sub_zero, hOA]
  have hPJ : ∀ i, n i • P' i ∈ H.J := by
    intro i
    have hA : H.A (n i • P' i) = 0 := by
      rw [map_nsmul, hPA, ← map_nsmul, nsmul_single_eq_zero, map_zero]
    have hq : H.q (H.θ (n i • O i)) = 0 := by
      rw [H.square, map_nsmul, hOA, ← map_nsmul, nsmul_single_eq_zero, map_zero, map_zero]
    have hθ : H.θ (n i • P' i) = 0 := by
      rw [hP', nsmul_sub, map_sub, ← map_nsmul, ← map_nsmul, ← map_nsmul, Δ.θa, Kh.dK _ hq,
        sub_self]
    exact (mem_J_iff _).mpr ⟨hθ, hA⟩
  obtain ⟨S, -, hSA⟩ := split_of_generators n e π hπ ⊤ le_top P' (fun _ => trivial) hPA hPJ
  exact ⟨S, hSA⟩

/-- **Synthesis maps exist, explicitly**: the curvature-corrected additive lift. -/
theorem explicitSynthesis_exists_fin (Δ : Diagonal H) (Kh : HodgeSection H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (e : Bc ≃+ ((i : ι) → ZMod (n i)))
    {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V →+ H.J) (hπ : Function.Surjective π) :
    ∃ (S₀ : Bc →+ Be) (hS₀ : ∀ p, H.A (S₀ p) = p),
      ∀ p, (explicitSynthesis σ Δ Kh S₀ hS₀).S p = S₀ p + Δ.a (Kh.K (σ.h (H.ch p) - H.θ (S₀ p))) :=
  let ⟨S₀, hS₀⟩ := additiveLift_exists_fin σ Δ Kh n e π hπ
  ⟨S₀, hS₀, fun _ => rfl⟩

/-! ### Finitely generated `π₀Becoming(X)` -/

/-- A finitely generated abelian group is a finite direct sum of cyclic groups (the structure
theorem). -/
theorem exists_zmod_pi_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (n : ι → ℕ),
      Nonempty (G ≃+ ((i : ι) → ZMod (n i))) := by
  classical
  obtain ⟨r, κ, _, p, -, k, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let n : Fin r ⊕ κ → ℕ := Sum.elim (fun _ => 0) (fun b => p b ^ k b)
  let e₁ : (Fin r →₀ ℤ) ≃+ ((a : Fin r) → ZMod (n (Sum.inl a))) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  let e₂ : (DirectSum κ fun b => ZMod (p b ^ k b)) ≃+ ((b : κ) → ZMod (n (Sum.inr b))) :=
    (DirectSum.linearEquivFunOnFintype ℤ κ fun b => ZMod (p b ^ k b)).toAddEquiv
  let e₃ : (((a : Fin r) → ZMod (n (Sum.inl a))) × ((b : κ) → ZMod (n (Sum.inr b))))
      ≃+ ((s : Fin r ⊕ κ) → ZMod (n s)) :=
    { (Equiv.sumPiEquivProdPi fun s => ZMod (n s)).symm with
      map_add' := fun x y => by funext s; cases s <;> rfl }
  exact ⟨Fin r ⊕ κ, inferInstance, inferInstance, n,
    ⟨f.trans ((AddEquiv.prodCongr e₁ e₂).trans e₃)⟩⟩

/-- **P1 Thm 3.3(i) for finitely generated `π₀Becoming(X)`**: additive Synthesis maps exist when
`h` is additive, by explicit division in `J`. -/
theorem additive_synthesis_exists_fg [AddGroup.FG Bc]
    (hadd : ∀ x y, σ.h (x + y) = σ.h x + σ.h y)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V →+ H.J) (hπ : Function.Surjective π) :
    ∃ S : Bc →+ Be, ∀ p, GaugeFixedOver σ p (S p) := by
  classical
  obtain ⟨ι, _, _, n, ⟨e⟩⟩ := exists_zmod_pi_of_fg Bc
  exact additive_synthesis_exists_fin σ hadd n e π hπ

/-- The explicit Synthesis map for finitely generated `π₀Becoming(X)`. -/
theorem explicitSynthesis_exists_fg [AddGroup.FG Bc] (Δ : Diagonal H) (Kh : HodgeSection H)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (π : V →+ H.J) (hπ : Function.Surjective π) :
    ∃ (S₀ : Bc →+ Be) (hS₀ : ∀ p, H.A (S₀ p) = p),
      ∀ p, (explicitSynthesis σ Δ Kh S₀ hS₀).S p = S₀ p + Δ.a (Kh.K (σ.h (H.ch p) - H.θ (S₀ p))) := by
  classical
  obtain ⟨ι, _, _, n, ⟨e⟩⟩ := exists_zmod_pi_of_fg Bc
  exact explicitSynthesis_exists_fin σ Δ Kh n e π hπ

/-- `J = im j` is a quotient of `L`; when `L` is a real vector space, `j` presents `J`. -/
theorem J_quotient_of_L [Module ℝ L] : Function.Surjective H.j.rangeRestrict :=
  AddMonoidHom.rangeRestrict_surjective _

end SRFormal.Classes.Hexagon

namespace SRFormal.Classes

open SRFormal.U1 Hexagon

/-! ### Non-vacuity: a hexagon with torsion `π₀Becoming` -/

variable (N : ℕ) [NeZero N] (m : ℕ)

/-- A class-level hexagon with `π₀Becoming = ZMod m`: `Be = U(1) × ZMod m`, `L = ℝ`, `j = Hol`
into the first factor, `A` the projection to the second, curvature corners `0`. -/
noncomputable def torsionHexagon :
    Hexagon (Additive Circle × ZMod m) (ZMod m) PUnit PUnit ℝ PUnit where
  θ := 0
  A := AddMonoidHom.snd _ _
  q := 0
  ch := 0
  j := AddMonoidHom.inl _ _ |>.comp (holHom N)
  d := 0
  exact_left O := by
    simp only [AddMonoidHom.zero_apply, true_and, AddMonoidHom.coe_snd, AddMonoidHom.mem_range,
      AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.inl_apply]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := holHom_surjective (N := N) O.1
      exact ⟨x, Prod.ext hx h.symm⟩
    · rintro ⟨x, rfl⟩; rfl
  square _ := rfl
  exact_right _ b _ := ⟨(0, b), Subsingleton.elim _ _, rfl⟩
  ker_q f := by simp

/-- The section `h = 0`, additive. -/
def torsionSection : (torsionHexagon N m).Section := ⟨0, fun _ => Subsingleton.elim _ _, rfl⟩

/-- The theorem applies: additive Synthesis maps exist on the torsion hexagon, by division in `J`. -/
theorem torsion_additive_synthesis :
    ∃ S : ZMod m →+ Additive Circle × ZMod m,
      ∀ p, GaugeFixedOver (torsionSection N m) p (S p) :=
  additive_synthesis_exists_fin (torsionSection N m) (fun _ _ => by simp [torsionSection])
    (fun _ : Fin 1 => m) (AddEquiv.piUnique fun _ : Fin 1 => ZMod m).symm
    (torsionHexagon N m).j.rangeRestrict (AddMonoidHom.rangeRestrict_surjective _)

end SRFormal.Classes
