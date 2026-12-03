/-
Step 10a (c) (card 182): P2 Rem "Concatenation is the source of the algebra structure"
(rem:concat-is-product): "… so concatenation supplies exactly the structure maps that the
disjointness indexing requires, and F is a factorization algebra in the sense of
Definition def:FA", in degree 0; with it P2 Prop "Local-to-Global Axiom" (prop:CFA-ltg) for
every causal cover.

On the causal interval site, with values in k-modules (cards 173, 181):
* `quasiIso_ε_of_elementwise`: the augmentation of an augmented simplicial module is a
  quasi-isomorphism when it is onto, its kernel consists of boundaries, and every positive-degree
  cycle is a boundary.
* `cone`, `coneAug`: for a member `U_j`, the summand `t` of the Čech object goes to the summand
  `(j, t)`, through the inverse of the unary map `F(U_j ∩ ⋂ U_t) → F(⋂ U_t)` where it is bijective.
* `homotopy_of_good`, `homotopy_of_good_zero`: `d ∘ cone + cone ∘ d = id` on chains whose
  summands (and their faces) have bijective such maps.
* **`PreFA.isFactorization_of_isLocallyConstant`**: every locally constant prefactorization
  algebra satisfies the local-to-global axiom for every causal (Weiss) cover. Given a cycle, the
  Weiss condition gives one member `U_j` containing a point of every nonempty intersection in its
  (finite) support; local constancy makes the cone a contraction there. No nerve theorem is used.
* **`discrete_isFactorization`**: card 65's discrete model `F(I) = k[G]` is a factorization
  algebra in the sense of P2 Def FA (degree 0).
-/
import SRFormal.CFA.Factorization

universe u

namespace SRFormal.CFA

open CategoryTheory Opposite Simplicial

/-- An elementwise criterion: the augmentation of an augmented simplicial module is a
quasi-isomorphism when it is surjective, its kernel consists of boundaries, and every cycle in
positive degree is a boundary. -/
theorem quasiIso_ε_of_elementwise {k : Type u} [CommRing k]
    (X : SimplicialObject.Augmented (ModuleCat.{u} k))
    (h0 : Function.Surjective (X.hom.app (op ⦋0⦌)).hom)
    (h1 : ∀ z, (X.hom.app (op ⦋0⦌)).hom z = 0 →
      ∃ w, ((AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d 1 0).hom w = z)
    (hn : ∀ (n : ℕ) z, ((AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d (n + 1) n).hom z = 0 →
      ∃ w, ((AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d (n + 2) (n + 1)).hom w = z) :
    QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app X) := by
  rw [quasiIso_iff]
  intro i
  cases i with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff,
      ShortComplex.quasiIso_iff_of_zeros' _ (by simp) (by simp; rfl) (by simp; rfl)]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact h1 x (by simp at hx; exact hx)
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨x, hx⟩ := h0 y
      exact ⟨x, by simp; exact hx⟩
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ n),
      HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact hn n x hx

variable {α : Type*} [LinearOrder α] [DenselyOrdered α]
variable {k : Type u} [CommRing k] (P : PreFA k α) {ι : Type u} [DecidableEq ι] (U : ι → CI α)

/-! ### Bijectivity of the unary maps -/

theorem ι_bijective_of_le_le {A B : CI α} (h : A ≤ B) (h' : B ≤ A) :
    Function.Bijective (P.ι A B h) :=
  Function.bijective_iff_has_inverse.mpr ⟨P.ι B A h',
    fun x => by rw [P.ι_comp _ _ _ _ _ (CI.le_refl' _), P.ι_refl],
    fun y => by rw [P.ι_comp _ _ _ _ _ (CI.le_refl' _), P.ι_refl]⟩

/-- For a locally constant `P`, the unary map `F(A) → F(B)` is bijective unless `A` is empty and
`B` is not. -/
theorem unary_bijective (hlc : P.IsLocallyConstant) {A B : CI α} (h : A ≤ B)
    (hne : B.toSet.Nonempty → A.toSet.Nonempty) : Function.Bijective (P.ι A B h) := by
  cases A with
  | empty =>
    have hB : B.toSet = ∅ := by
      by_contra hB
      obtain ⟨x, hx⟩ := hne (Set.nonempty_iff_ne_empty.mpr hB)
      simp [CI.toSet] at hx
    exact ι_bijective_of_le_le P h ((CI.le_def _ _).mpr (by rw [hB]; exact Set.empty_subset _))
  | ioo a b hab =>
    cases B with
    | empty =>
      obtain ⟨x, hx⟩ := CI.toSet_nonempty hab
      exact absurd ((CI.le_def _ _).mp h hx) (by simp [CI.toSet])
    | ioo c d hcd => exact hlc hab hcd h

/-! ### The cone on a member `U_j` -/

omit [DenselyOrdered α] [DecidableEq ι] in
theorem iInter_cons_le (j : ι) {n : ℕ} (t : Fin (n + 1) → ι) :
    CI.iInter (U ∘ (Fin.cons j t : Fin (n + 2) → ι)) ≤ CI.iInter (U ∘ t) := by
  rw [CI.le_def, CI.toSet_iInter, CI.toSet_iInter]
  refine Set.subset_iInter fun l => ?_
  refine subset_trans (Set.iInter_subset _ l.succ) ?_
  simp

omit [DenselyOrdered α] [DecidableEq ι] in
theorem mem_iInter_cons (j : ι) {n : ℕ} (t : Fin (n + 1) → ι) {x : α} (hj : x ∈ (U j).toSet)
    (ht : x ∈ (CI.iInter (U ∘ t)).toSet) :
    x ∈ (CI.iInter (U ∘ (Fin.cons j t : Fin (n + 2) → ι))).toSet := by
  rw [CI.toSet_iInter] at ht ⊢
  refine Set.mem_iInter.mpr fun m => ?_
  refine Fin.cases ?_ (fun l => ?_) m
  · simpa using hj
  · simpa using Set.mem_iInter.mp ht l

open Classical in
/-- The cone value `F(⋂ U_t) → F(U_j ∩ ⋂ U_t)`: the inverse of the unary map where that is
bijective, else `0`. -/
noncomputable def coneVal (j : ι) {n : ℕ} (t : Fin (n + 1) → ι) :
    P.F (CI.iInter (U ∘ t)) →ₗ[k] P.F (CI.iInter (U ∘ (Fin.cons j t : Fin (n + 2) → ι))) :=
  if hb : Function.Bijective (P.ι _ _ (iInter_cons_le U j t)) then
    (LinearEquiv.ofBijective _ hb).symm.toLinearMap
  else 0

omit [DecidableEq ι] in
theorem ι_coneVal (j : ι) {n : ℕ} (t : Fin (n + 1) → ι)
    (hb : Function.Bijective (P.ι _ _ (iInter_cons_le U j t))) (x : P.F (CI.iInter (U ∘ t))) :
    P.ι _ _ (iInter_cons_le U j t) (coneVal P U j t x) = x := by
  simp only [coneVal, hb, ↓reduceDIte]
  exact (LinearEquiv.ofBijective _ hb).apply_symm_apply x

/-- The cone `X_n → X_{n+1}`: the summand `t` goes to the summand `(j, t)`. -/
noncomputable def cone (j : ι) (n : ℕ) : cechObj P U n →ₗ[k] cechObj P U (n + 1) :=
  DFinsupp.lsum ℕ fun t => (DFinsupp.lsingle (Fin.cons j t : Fin (n + 2) → ι)).comp (coneVal P U j t)

theorem cone_single (j : ι) {n : ℕ} (t : Fin (n + 1) → ι) (x : P.F (CI.iInter (U ∘ t))) :
    cone P U j n (DFinsupp.single t x) =
      DFinsupp.single (Fin.cons j t : Fin (n + 2) → ι) (coneVal P U j t x) := by
  simp [cone]

omit [DenselyOrdered α] [DecidableEq ι] in
theorem iInter_const_le (J : CI α) (hU : ∀ i, U i ≤ J) (j : ι) :
    CI.iInter (U ∘ fun _ : Fin 1 => j) ≤ J :=
  CI.le_trans' (CI.iInter_le _ 0) (hU j)

open Classical in
/-- The cone in degree `−1`: `F(J) → F(U_j)`, the inverse of the unary map where bijective. -/
noncomputable def coneAug (J : CI α) (hU : ∀ i, U i ≤ J) (j : ι) : P.F J →ₗ[k] cechObj P U 0 :=
  (DFinsupp.lsingle (fun _ : Fin 1 => j)).comp
    (if hb : Function.Bijective (P.ι _ _ (iInter_const_le U J hU j)) then
      (LinearEquiv.ofBijective _ hb).symm.toLinearMap
    else 0)

theorem coneAug_apply (J : CI α) (hU : ∀ i, U i ≤ J) (j : ι)
    (hb : Function.Bijective (P.ι _ _ (iInter_const_le U J hU j))) (y : P.F J) :
    coneAug P U J hU j y = DFinsupp.single (fun _ : Fin 1 => j)
      ((LinearEquiv.ofBijective _ hb).symm y) := by
  simp only [coneAug, hb, ↓reduceDIte, LinearMap.comp_apply, DFinsupp.lsingle_apply]
  rfl

/-- Singles at equal indices agree if their values agree after an injective unary map. -/
theorem single_eq_of_ι {n : ℕ} {a b : Fin (n + 1) → ι} (h : a = b) {C : CI α}
    (ha : CI.iInter (U ∘ a) ≤ C) (hb : CI.iInter (U ∘ b) ≤ C)
    (hinj : Function.Injective (P.ι _ _ ha)) (v : P.F (CI.iInter (U ∘ a)))
    (w : P.F (CI.iInter (U ∘ b))) (hvw : P.ι _ _ ha v = P.ι _ _ hb w) :
    (DFinsupp.single a v : cechObj P U n) = DFinsupp.single b w := by
  subst h
  exact congrArg _ (hinj hvw)

/-! ### The homotopy identities -/

omit [DecidableEq ι] in
theorem ι_ι {A B C : CI α} (h₁ : A ≤ B) (h₂ : B ≤ C) (x : P.F A) :
    P.ι B C h₂ (P.ι A B h₁ x) = P.ι A C (CI.le_trans' h₁ h₂) x :=
  P.ι_comp _ _ _ _ _ _ x

/-- The alternating face differential `Σ (−1)^i δ_i : X_{n+1} → X_n`. -/
noncomputable def dd (n : ℕ) : cechObj P U (n + 1) →ₗ[k] cechObj P U n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cechMap P U (SimplexCategory.δ i).toOrderHom

theorem cech_d (J : CI α) (hU : ∀ i, U i ≤ J) (n : ℕ) (z : cechObj P U (n + 1)) :
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj (cech P U J hU).left).d (n + 1) n).hom z =
      dd P U n z := by
  have h : ((AlgebraicTopology.AlternatingFaceMapComplex.obj (cech P U J hU).left).d (n + 1) n).hom =
      dd P U n := by
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    simp only [dd, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  exact LinearMap.congr_fun h z

/-- `t` is good for `j`: the unary map `F(U_j ∩ ⋂ U_t) → F(⋂ U_t)` is bijective. -/
def Good (j : ι) {n : ℕ} (t : Fin (n + 1) → ι) : Prop :=
  Function.Bijective (P.ι _ _ (iInter_cons_le U j t))

theorem face_zero (j : ι) {n : ℕ} (t : Fin (n + 1) → ι) (ht : Good P U j t)
    (x : P.F (CI.iInter (U ∘ t))) :
    cechMap P U (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom
      (DFinsupp.single (Fin.cons j t : Fin (n + 2) → ι) (coneVal P U j t x)) = DFinsupp.single t x := by
  have e : t = (Fin.cons j t : Fin (n + 2) → ι) ∘ (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom := by
    funext l; simp [SimplexCategory.δ]
  rw [cechMap_single]
  symm
  refine single_eq_of_ι P U e (CI.le_refl' _) (by rw [← e]; exact CI.le_refl' _)
    (ι_bijective_of_le_le P (CI.le_refl' _) (CI.le_refl' _)).1 _ _ ?_
  rw [P.ι_refl]
  exact ((P.ι_comp _ _ _ _ _ (iInter_cons_le U j t) _).trans (ι_coneVal P U j t ht x)).symm

theorem face_succ (j : ι) {n : ℕ} (t : Fin (n + 2) → ι) (m : Fin (n + 2)) (ht : Good P U j t)
    (htm : Good P U j (t ∘ (SimplexCategory.δ m).toOrderHom)) (x : P.F (CI.iInter (U ∘ t))) :
    cechMap P U (SimplexCategory.δ m.succ).toOrderHom
        (DFinsupp.single (Fin.cons j t : Fin (n + 3) → ι) (coneVal P U j t x)) =
      cone P U j n (cechMap P U (SimplexCategory.δ m).toOrderHom (DFinsupp.single t x)) := by
  have e : (Fin.cons j (t ∘ (SimplexCategory.δ m).toOrderHom) : Fin (n + 2) → ι) =
      (Fin.cons j t : Fin (n + 3) → ι) ∘ (SimplexCategory.δ m.succ).toOrderHom := by
    funext l; refine Fin.cases ?_ (fun l => ?_) l <;> simp [SimplexCategory.δ]
  rw [cechMap_single, cechMap_single, cone_single]
  symm
  refine single_eq_of_ι P U e (iInter_cons_le U j _) (by rw [← e]; exact iInter_cons_le U j _)
    htm.1 _ _ ?_
  rw [ι_coneVal P U j _ htm]
  have hC : CI.iInter (U ∘ t) ≤ CI.iInter (U ∘ t ∘ (SimplexCategory.δ m).toOrderHom) :=
    CI.iInter_le_comp (U ∘ t) _
  refine Eq.symm ((P.ι_comp _ _ _ _ _ (CI.le_trans' (iInter_cons_le U j t) hC) _).trans ?_)
  rw [← P.ι_comp _ (CI.iInter (U ∘ t)) _ (iInter_cons_le U j t) hC, ι_coneVal P U j t ht]
  rfl

theorem homotopy_single (j : ι) {n : ℕ} (t : Fin (n + 2) → ι) (ht : Good P U j t)
    (hface : ∀ m, Good P U j (t ∘ (SimplexCategory.δ m).toOrderHom)) (x : P.F (CI.iInter (U ∘ t))) :
    dd P U (n + 1) (cone P U j (n + 1) (DFinsupp.single t x)) +
      cone P U j n (dd P U n (DFinsupp.single t x)) = DFinsupp.single t x := by
  simp only [dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ (n := n + 2), cone_single, face_zero P U j t ht]
  simp only [face_succ P U j t _ ht (hface _), Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, Fin.val_zero, pow_zero, one_smul]
  abel

theorem homotopy_zero (J : CI α) (hU : ∀ i, U i ≤ J) (j : ι)
    (hbJ : Function.Bijective (P.ι _ _ (iInter_const_le U J hU j))) (t : Fin 1 → ι)
    (ht : Good P U j t) (x : P.F (CI.iInter (U ∘ t))) :
    dd P U 0 (cone P U j 0 (DFinsupp.single t x)) +
      coneAug P U J hU j (cechAug P U J hU 0 (DFinsupp.single t x)) = DFinsupp.single t x := by
  simp only [dd, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fin.sum_univ_two, cone_single, face_zero P U j t ht, coneAug_apply P U J hU j hbJ,
    cechAug_single]
  have e : (fun _ : Fin 1 => j) =
      (Fin.cons j t : Fin 2 → ι) ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom := by
    funext l
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) l 0
    simp [SimplexCategory.δ]
  have h1 : cechMap P U (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (DFinsupp.single (Fin.cons j t : Fin 2 → ι) (coneVal P U j t x)) =
      DFinsupp.single (fun _ : Fin 1 => j) ((LinearEquiv.ofBijective _ hbJ).symm
        (P.ι _ _ (CI.le_trans' (CI.iInter_le (U ∘ t) 0) (hU (t 0))) x)) := by
    rw [cechMap_single]
    symm
    refine single_eq_of_ι P U e (iInter_const_le U J hU j) (by rw [← e]; exact iInter_const_le U J hU j)
      hbJ.1 _ _ ?_
    refine ((LinearEquiv.ofBijective _ hbJ).apply_symm_apply _).trans ?_
    have hC : CI.iInter (U ∘ t) ≤ J := CI.le_trans' (CI.iInter_le (U ∘ t) 0) (hU (t 0))
    refine Eq.symm ((P.ι_comp _ _ _ _ _ (CI.le_trans' (iInter_cons_le U j t) hC) _).trans ?_)
    rw [← P.ι_comp _ (CI.iInter (U ∘ t)) _ (iInter_cons_le U j t) hC, ι_coneVal P U j t ht]
  rw [h1]
  simp

open Classical in
theorem homotopy_of_good (j : ι) (n : ℕ) (z : cechObj P U (n + 1))
    (hz : ∀ t ∈ z.support, Good P U j t ∧ ∀ m, Good P U j (t ∘ (SimplexCategory.δ m).toOrderHom)) :
    dd P U (n + 1) (cone P U j (n + 1) z) + cone P U j n (dd P U n z) = z := by
  have key := fun t (ht : t ∈ z.support) =>
    homotopy_single P U j t (hz t ht).1 (hz t ht).2 (z t)
  conv_lhs => rw [← DFinsupp.sum_single (f := z)]
  simp only [DFinsupp.sum, map_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [← DFinsupp.sum_single (f := z)]
  exact Finset.sum_congr rfl key

open Classical in
theorem homotopy_of_good_zero (J : CI α) (hU : ∀ i, U i ≤ J) (j : ι)
    (hbJ : Function.Bijective (P.ι _ _ (iInter_const_le U J hU j))) (z : cechObj P U 0)
    (hz : ∀ t ∈ z.support, Good P U j t) :
    dd P U 0 (cone P U j 0 z) + coneAug P U J hU j (cechAug P U J hU 0 z) = z := by
  have key := fun t (ht : t ∈ z.support) => homotopy_zero P U J hU j hbJ t (hz t ht) (z t)
  conv_lhs => rw [← DFinsupp.sum_single (f := z)]
  simp only [DFinsupp.sum, map_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [← DFinsupp.sum_single (f := z)]
  exact Finset.sum_congr rfl key

/-! ### Choosing the member: the Weiss condition -/

open Classical in
/-- A point of `⋂ U_s`, if there is one. -/
noncomputable def pt {n : ℕ} (s : Fin (n + 1) → ι) : Finset α :=
  if h : (CI.iInter (U ∘ s)).toSet.Nonempty then {h.some} else ∅

open Classical in
/-- A point of `J`, if there is one. -/
noncomputable def ptJ (J : CI α) : Finset α :=
  if h : J.toSet.Nonempty then {h.some} else ∅

omit [DenselyOrdered α] [DecidableEq ι] in
theorem pt_subset (J : CI α) (hU : ∀ i, U i ≤ J) {n : ℕ} (s : Fin (n + 1) → ι) :
    (↑(pt U s) : Set α) ⊆ J.toSet := by
  unfold pt
  split_ifs with h
  · simpa using (CI.le_def _ _).mp (CI.le_trans' (CI.iInter_le _ 0) (hU (s 0))) h.some_mem
  · simp

omit [DenselyOrdered α] in
theorem ptJ_subset (J : CI α) : (↑(ptJ J) : Set α) ⊆ J.toSet := by
  unfold ptJ
  split_ifs with h
  · simpa using h.some_mem
  · simp

omit [DecidableEq ι] in
theorem good_of_pt (hlc : P.IsLocallyConstant) (j : ι) {n : ℕ} (s : Fin (n + 1) → ι)
    (hj : (↑(pt U s) : Set α) ⊆ (U j).toSet) : Good P U j s :=
  unary_bijective P hlc _ fun hne =>
    ⟨hne.some, mem_iInter_cons U j s (hj (by simp [pt, hne])) hne.some_mem⟩

omit [DecidableEq ι] in
theorem bij_of_ptJ (hlc : P.IsLocallyConstant) (J : CI α) (hU : ∀ i, U i ≤ J) (j : ι)
    (hj : (↑(ptJ J) : Set α) ⊆ (U j).toSet) :
    Function.Bijective (P.ι _ _ (iInter_const_le U J hU j)) :=
  unary_bijective P hlc _ fun hne => ⟨hne.some, by
    rw [CI.toSet_iInter]
    exact Set.mem_iInter.mpr fun _ => hj (by simp [ptJ, hne])⟩

/-- **P2 Def "Factorization Algebra" holds for every locally constant prefactorization algebra
on the causal interval site** (values in `k`-modules): for every causal (Weiss) cover `U` of `J`,
the canonical map from the Čech complex to `F(J)` is a quasi-isomorphism. -/
theorem PreFA.isFactorization_of_isLocallyConstant (hlc : P.IsLocallyConstant) :
    P.IsFactorization := by
  intro J ι _ U hc
  have hU : ∀ i, U i ≤ J := fun i => (CI.le_def _ _).mpr (hc.1 i)
  apply quasiIso_ε_of_elementwise
  · obtain ⟨j, hj⟩ := hc.2 (ptJ J) (ptJ_subset J)
    have hbJ := bij_of_ptJ P U hlc J hU j hj
    intro (y : P.F J)
    refine ⟨coneAug P U J hU j y, ?_⟩
    show cechAug P U J hU 0 (coneAug P U J hU j y) = y
    rw [coneAug_apply P U J hU j hbJ, cechAug_single]
    exact (LinearEquiv.ofBijective _ hbJ).apply_symm_apply y
  · intro z hz
    classical
    obtain ⟨j, hj⟩ := hc.2 (z.support.biUnion (fun t => pt U t) ∪ ptJ J) (by
      rw [Finset.coe_union, Finset.coe_biUnion]
      exact Set.union_subset (Set.iUnion₂_subset fun t _ => pt_subset U J hU t) (ptJ_subset J))
    have hbJ := bij_of_ptJ P U hlc J hU j (fun x hx => hj (by
      rw [Finset.coe_union]; exact Or.inr hx))
    refine ⟨cone P U j 0 z, ?_⟩
    rw [cech_d P U J hU 0]
    have hz' : cechAug P U J hU 0 z = 0 := hz
    have h := homotopy_of_good_zero P U J hU j hbJ z (fun t ht => good_of_pt P U hlc j t
      (fun x hx => hj (by
        rw [Finset.coe_union, Finset.coe_biUnion]
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht, hx⟩))))
    rwa [hz', map_zero, add_zero] at h
  · intro n z hz
    classical
    obtain ⟨j, hj⟩ := hc.2 (z.support.biUnion (fun t => pt U t ∪
        Finset.univ.biUnion (fun m : Fin (n + 2) => pt U (t ∘ (SimplexCategory.δ m).toOrderHom)))) (by
      rw [Finset.coe_biUnion]
      refine Set.iUnion₂_subset fun t _ => ?_
      rw [Finset.coe_union, Finset.coe_biUnion]
      exact Set.union_subset (pt_subset U J hU t)
        (Set.iUnion₂_subset fun m _ => pt_subset U J hU _))
    refine ⟨cone P U j (n + 1) z, ?_⟩
    rw [cech_d P U J hU (n + 1)]
    have hz2 : dd P U n z = 0 := (cech_d P U J hU n z).symm.trans hz
    have h := homotopy_of_good P U j n z (fun t ht => ⟨good_of_pt P U hlc j t (fun x hx => hj (by
        rw [Finset.coe_biUnion]
        exact Set.mem_iUnion₂.mpr ⟨t, ht, by rw [Finset.coe_union]; exact Or.inl hx⟩)),
      fun m => good_of_pt P U hlc j _ (fun x hx => hj (by
        rw [Finset.coe_biUnion]
        refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
        rw [Finset.coe_union, Finset.coe_biUnion]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_coe.mpr (Finset.mem_univ m), hx⟩)))⟩)
    rwa [hz2, map_zero, add_zero] at h

/-- **The discrete model is a factorization algebra** (degree 0): card 65's `F(I) = k[G]`. -/
theorem discrete_isFactorization (G : Type u) [Group G] :
    (discrete (α := α) k G).IsFactorization :=
  PreFA.isFactorization_of_isLocallyConstant _ (discrete_locallyConstant k G)

end SRFormal.CFA
