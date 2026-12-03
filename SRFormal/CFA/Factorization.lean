/-
Step 10a (c) (card 181): P2 Def "Factorization Algebra" (the local-to-global axiom for Weiss covers,
via the Čech complex), on the causal interval site, with values in k-modules as in card 173.

P2 Def FA: "A prefactorization algebra F is a factorization algebra if it is multiplicative for
disjoint unions and satisfies the local-to-global axiom: for any open cover {U_i} of V that is a
Weiss cover (meaning that for every finite set of points {p₁, …, p_n} ⊂ V, there exists some U_i
containing all of them), the canonical map from the Čech complex of F to F(V):
Č({U_i}, F) → F(V), is a quasi-isomorphism."

Here:
* `CI.iInter`: the causal intervals are closed under finite intersection.
* `cech P U J`: the augmented Čech object of a prefactorization algebra `P` (card 173) on a family
  `U` of causal intervals inside `J`. In degree `n` it is `⨁_{i : Fin (n+1) → ι} F(U_{i₀} ∩ ⋯ ∩ U_{iₙ})`,
  a simplicial `k`-module whose maps are the unary structure maps; the augmentation is
  `⨁_i F(U_{i₀}) → F(J)`. The Čech complex is Mathlib's alternating face map complex of it, and
  the canonical map is its augmentation `ε` into `F(J)` in degree 0.
* **`PreFA.IsFactorization`**: Def FA's local-to-global axiom: for every causal (Weiss) cover
  (card 64), `ε` is a quasi-isomorphism.
* **`cech_quasiIso_of_mem`**: if `J` is itself a member of the cover, `ε` is a quasi-isomorphism
  (an extra degeneracy), for every prefactorization algebra.
* **`cech_quasiIso_of_finite`**: hence the local-to-global map is a quasi-isomorphism for every
  finite causal cover (card 64: a finite causal cover has `J` as a member).
-/
import SRFormal.CFA.Prefactorization
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.DFinsupp

universe u

namespace SRFormal.CFA

open CategoryTheory Opposite

variable {α : Type*} [LinearOrder α]

/-! ### Finite intersections of causal intervals -/

namespace CI

theorem exists_inter2 (I J : CI α) : ∃ K : CI α, K.toSet = I.toSet ∩ J.toSet := by
  cases I with
  | empty => exact ⟨CI.empty, by simp [CI.toSet]⟩
  | ioo a b h =>
    cases J with
    | empty => exact ⟨CI.empty, by simp [CI.toSet]⟩
    | ioo c d h' =>
      by_cases hlt : max a c < min b d
      · exact ⟨CI.ioo _ _ hlt, by simp [CI.toSet, Set.Ioo_inter_Ioo]⟩
      · exact ⟨CI.empty, by simp [CI.toSet, Set.Ioo_inter_Ioo, Set.Ioo_eq_empty hlt]⟩

theorem exists_iInter : ∀ {n : ℕ} (V : Fin (n + 1) → CI α),
    ∃ K : CI α, K.toSet = ⋂ j, (V j).toSet
  | 0, V => ⟨V 0, by ext x; simp [Fin.forall_fin_one]⟩
  | n + 1, V => by
    obtain ⟨K, hK⟩ := exists_iInter (fun j : Fin (n + 1) => V j.succ)
    obtain ⟨K', hK'⟩ := exists_inter2 (V 0) K
    exact ⟨K', by rw [hK', hK]; ext x; simp [Fin.forall_fin_succ]⟩

/-- The intersection `V₀ ∩ ⋯ ∩ Vₙ`, a causal interval. -/
noncomputable def iInter {n : ℕ} (V : Fin (n + 1) → CI α) : CI α := (exists_iInter V).choose

theorem toSet_iInter {n : ℕ} (V : Fin (n + 1) → CI α) :
    (iInter V).toSet = ⋂ j, (V j).toSet := (exists_iInter V).choose_spec

theorem iInter_le {n : ℕ} (V : Fin (n + 1) → CI α) (j : Fin (n + 1)) : iInter V ≤ V j := by
  rw [le_def, toSet_iInter]; exact Set.iInter_subset _ j

theorem iInter_le_comp {m n : ℕ} (V : Fin (n + 1) → CI α) (f : Fin (m + 1) → Fin (n + 1)) :
    iInter V ≤ iInter (V ∘ f) := by
  rw [le_def, toSet_iInter, toSet_iInter]
  exact Set.subset_iInter fun j => Set.iInter_subset _ (f j)

end CI

/-! ### The augmented Čech object -/

variable [DenselyOrdered α]

variable {k : Type u} [CommRing k] (P : PreFA k α) {ι : Type u} [DecidableEq ι] (U : ι → CI α)

/-- Degree `n` of the Čech object: `⨁_{i : Fin (n+1) → ι} F(U_{i₀} ∩ ⋯ ∩ U_{iₙ})`. -/
abbrev cechObj (n : ℕ) : Type u := Π₀ i : Fin (n + 1) → ι, P.F (CI.iInter (U ∘ i))

/-- The map along `f : Fin (m+1) → Fin (n+1)`: the summand `i` goes to the summand `i ∘ f` by the
unary structure map. -/
noncomputable def cechMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    cechObj P U n →ₗ[k] cechObj P U m :=
  DFinsupp.lsum ℕ fun i => (DFinsupp.lsingle (i ∘ f)).comp
    (P.ι _ _ (CI.iInter_le_comp (U ∘ i) f))

theorem cechMap_single {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1) → ι)
    (s : P.F (CI.iInter (U ∘ i))) :
    cechMap P U f (DFinsupp.single i s) =
      DFinsupp.single (i ∘ f) (P.ι _ _ (CI.iInter_le_comp (U ∘ i) f) s) := by
  simp [cechMap]
  rfl

/-- Equal indices, the same source: the singles agree. -/
theorem single_ι_congr {n : ℕ} {A : CI α} {a b : Fin (n + 1) → ι} (h : a = b)
    (ha : A ≤ CI.iInter (U ∘ a)) (hb : A ≤ CI.iInter (U ∘ b)) (s : P.F A) :
    (DFinsupp.single a (P.ι _ _ ha s) : cechObj P U n) = DFinsupp.single b (P.ι _ _ hb s) := by
  subst h; rfl

theorem cechMap_id (n : ℕ) : cechMap P U (id : Fin (n + 1) → Fin (n + 1)) = LinearMap.id := by
  refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, cechMap_single, LinearMap.id_apply]
  exact congrArg _ (P.ι_refl _ _ s)

theorem cechMap_comp {l m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (g : Fin (l + 1) → Fin (m + 1)) :
    cechMap P U (f ∘ g) = (cechMap P U g).comp (cechMap P U f) := by
  refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, cechMap_single]
  exact congrArg (DFinsupp.single (i ∘ f ∘ g))
    (P.ι_comp (CI.iInter (U ∘ i)) (CI.iInter (U ∘ i ∘ f)) (CI.iInter (U ∘ i ∘ f ∘ g))
      (CI.iInter_le_comp (U ∘ i) f) (CI.iInter_le_comp (U ∘ i ∘ f) g)
      (CI.iInter_le_comp (U ∘ i) (f ∘ g)) s).symm

/-- The Čech simplicial `k`-module. -/
noncomputable def cechSimplicial : SimplicialObject (ModuleCat.{u} k) where
  obj n := ModuleCat.of k (cechObj P U n.unop.len)
  map θ := ModuleCat.ofHom (cechMap P U θ.unop.toOrderHom)
  map_id n := by
    ext1
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id]
    exact cechMap_id P U _
  map_comp θ θ' := by
    ext1
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp]
    exact cechMap_comp P U θ.unop.toOrderHom θ'.unop.toOrderHom

@[simp] theorem cechSimplicial_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    (cechSimplicial P U).map θ = ModuleCat.ofHom (cechMap P U θ.unop.toOrderHom) := rfl

/-- The augmentation `⨁_i F(⋂ U_i) → F(J)`, by the unary structure maps. -/
noncomputable def cechAug (J : CI α) (hU : ∀ i, U i ≤ J) (n : ℕ) : cechObj P U n →ₗ[k] P.F J :=
  DFinsupp.lsum ℕ fun i => P.ι _ _ (CI.le_trans' (CI.iInter_le (U ∘ i) 0) (hU (i 0)))

theorem cechAug_single (J : CI α) (hU : ∀ i, U i ≤ J) {n : ℕ} (i : Fin (n + 1) → ι)
    (s : P.F (CI.iInter (U ∘ i))) :
    cechAug P U J hU n (DFinsupp.single i s) =
      P.ι _ _ (CI.le_trans' (CI.iInter_le (U ∘ i) 0) (hU (i 0))) s := by
  simp [cechAug]

theorem cechAug_comp (J : CI α) (hU : ∀ i, U i ≤ J) {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    (cechAug P U J hU m).comp (cechMap P U f) = cechAug P U J hU n := by
  refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, cechMap_single, cechAug_single]
  exact P.ι_comp _ _ _ _ _ _ s

/-- **The augmented Čech object** of `P` on a family `U` of causal intervals inside `J`. -/
noncomputable def cech (J : CI α) (hU : ∀ i, U i ≤ J) : SimplicialObject.Augmented (ModuleCat.{u} k) where
  left := cechSimplicial P U
  right := ModuleCat.of k (P.F J)
  hom :=
    { app := fun n => ModuleCat.ofHom (cechAug P U J hU n.unop.len)
      naturality := fun n m θ => by
        ext1
        exact cechAug_comp P U J hU _ }

/-- **P2 Def "Factorization Algebra"** (the local-to-global axiom), on the causal interval site,
valued in `k`-modules: for every causal (Weiss) cover `U` of `J`, the canonical map from the Čech
complex to `F(J)` is a quasi-isomorphism. -/
def PreFA.IsFactorization (P : PreFA k α) : Prop :=
  ∀ (J : CI α) (ι : Type u) [DecidableEq ι] (U : ι → CI α)
    (hc : IsCausalCover (fun i => (U i).toSet) J.toSet),
    QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
      (cech P U J fun i => (CI.le_def _ _).mpr (hc.1 i)))

/-! ### Covers that contain `J`: an extra degeneracy -/

section ExtraDeg


/-- Two singles at equal indices, each the image of `s` under two unary structure maps. -/
theorem single_ι_ι {n : ℕ} {A B B' : CI α} {a b : Fin (n + 1) → ι} (h : a = b)
    (h₁ : A ≤ B) (h₂ : B ≤ CI.iInter (U ∘ a)) (h₁' : A ≤ B') (h₂' : B' ≤ CI.iInter (U ∘ b))
    (s : P.F A) :
    (DFinsupp.single a (P.ι _ _ h₂ (P.ι _ _ h₁ s)) : cechObj P U n) =
      DFinsupp.single b (P.ι _ _ h₂' (P.ι _ _ h₁' s)) := by
  subst h
  rw [P.ι_comp _ _ _ h₁ h₂ (CI.le_trans' h₁ h₂), P.ι_comp _ _ _ h₁' h₂' (CI.le_trans' h₁ h₂)]

theorem single_ι_ι_self {n : ℕ} {B : CI α} {a b : Fin (n + 1) → ι} (h : a = b)
    (h₁ : CI.iInter (U ∘ b) ≤ B) (h₂ : B ≤ CI.iInter (U ∘ a)) (s : P.F (CI.iInter (U ∘ b))) :
    (DFinsupp.single a (P.ι _ _ h₂ (P.ι _ _ h₁ s)) : cechObj P U n) = DFinsupp.single b s := by
  subst h
  rw [P.ι_comp _ _ _ h₁ h₂ (CI.le_refl' _), P.ι_refl]

omit [DenselyOrdered α] [DecidableEq ι] in
theorem le_iInter_const (J : CI α) (j₀ : ι) (hj₀ : J ≤ U j₀) : J ≤ CI.iInter (U ∘ fun _ : Fin 1 => j₀) := by
  rw [CI.le_def, CI.toSet_iInter]
  exact Set.subset_iInter fun _ => (CI.le_def _ _).mp hj₀

omit [DenselyOrdered α] [DecidableEq ι] in
theorem iInter_le_cons (J : CI α) (hU : ∀ i, U i ≤ J) (j₀ : ι) (hj₀ : J ≤ U j₀) {n : ℕ}
    (i : Fin (n + 1) → ι) :
    CI.iInter (U ∘ i) ≤ CI.iInter (U ∘ (Fin.cons j₀ i : Fin (n + 2) → ι)) := by
  rw [CI.le_def, CI.toSet_iInter, CI.toSet_iInter]
  refine Set.subset_iInter fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Function.comp_apply, Fin.cons_zero]
    exact subset_trans (Set.iInter_subset _ 0)
      ((CI.le_def _ _).mp (CI.le_trans' (hU (i 0)) hj₀))
  · simp only [Function.comp_apply, Fin.cons_succ]
    exact Set.iInter_subset (fun j => (U (i j)).toSet) j

/-- The section `F(J) → F(U_{j₀})` in degree 0. -/
noncomputable def cechS' (J : CI α) (j₀ : ι) (hj₀ : J ≤ U j₀) : P.F J →ₗ[k] cechObj P U 0 :=
  (DFinsupp.lsingle (fun _ : Fin 1 => j₀)).comp (P.ι _ _ (le_iInter_const U J j₀ hj₀))

/-- The extra degeneracy: the summand `i` goes to the summand `(j₀, i)`. -/
noncomputable def cechS (J : CI α) (hU : ∀ i, U i ≤ J) (j₀ : ι) (hj₀ : J ≤ U j₀) (n : ℕ) : cechObj P U n →ₗ[k] cechObj P U (n + 1) :=
  DFinsupp.lsum ℕ fun i => (DFinsupp.lsingle (Fin.cons j₀ i : Fin (n + 2) → ι)).comp
    (P.ι _ _ (iInter_le_cons U J hU j₀ hj₀ i))

theorem cechS_single (J : CI α) (hU : ∀ i, U i ≤ J) (j₀ : ι) (hj₀ : J ≤ U j₀) {n : ℕ} (i : Fin (n + 1) → ι) (s : P.F (CI.iInter (U ∘ i))) :
    cechS P U J hU j₀ hj₀ n (DFinsupp.single i s) =
      DFinsupp.single (Fin.cons j₀ i : Fin (n + 2) → ι) (P.ι _ _ (iInter_le_cons U J hU j₀ hj₀ i) s) := by
  simp [cechS]

/-- **A cover containing `J` has an extra degeneracy.** -/
noncomputable def cechExtraDegeneracy (J : CI α) (hU : ∀ i, U i ≤ J) (j₀ : ι) (hj₀ : J ≤ U j₀) :
    SimplicialObject.Augmented.ExtraDegeneracy (cech P U J hU) where
  s' := ModuleCat.ofHom (cechS' P U J j₀ hj₀)
  s n := ModuleCat.ofHom (cechS P U J hU j₀ hj₀ n)
  s'_comp_ε := by
    ext1
    refine LinearMap.ext fun (x : P.F J) => ?_
    show cechAug P U J hU 0
      (DFinsupp.single (fun _ => j₀) (P.ι _ _ (le_iInter_const U J j₀ hj₀) x)) = x
    rw [cechAug_single, P.ι_comp _ _ _ _ _ (CI.le_refl' _), P.ι_refl]
  s₀_comp_δ₁ := by
    ext1
    refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
    show cechMap P U (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        (cechS P U J hU j₀ hj₀ 0 (DFinsupp.single i s)) =
      cechS' P U J j₀ hj₀ (cechAug P U J hU 0 (DFinsupp.single i s))
    rw [cechS_single, cechMap_single, cechAug_single]
    simp only [cechS', LinearMap.comp_apply, DFinsupp.lsingle_apply]
    refine single_ι_ι P U ?_ _ _ _ _ s
    funext j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    simp [SimplexCategory.δ]
  s_comp_δ₀ n := by
    ext1
    refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
    show cechMap P U (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom
        (cechS P U J hU j₀ hj₀ n (DFinsupp.single i s)) = DFinsupp.single i s
    rw [cechS_single, cechMap_single]
    refine single_ι_ι_self P U ?_ _ _ s
    funext j
    simp [SimplexCategory.δ]
  s_comp_δ n m := by
    ext1
    refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
    show cechMap P U (SimplexCategory.δ m.succ).toOrderHom
        (cechS P U J hU j₀ hj₀ (n + 1) (DFinsupp.single i s)) =
      cechS P U J hU j₀ hj₀ n (cechMap P U (SimplexCategory.δ m).toOrderHom (DFinsupp.single i s))
    rw [cechS_single, cechMap_single, cechMap_single, cechS_single]
    refine single_ι_ι P U ?_ _ _ _ _ s
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [SimplexCategory.δ]
  s_comp_σ n m := by
    ext1
    refine DFinsupp.lhom_ext' fun i => LinearMap.ext fun s => ?_
    show cechMap P U (SimplexCategory.σ m.succ).toOrderHom
        (cechS P U J hU j₀ hj₀ n (DFinsupp.single i s)) =
      cechS P U J hU j₀ hj₀ (n + 1) (cechMap P U (SimplexCategory.σ m).toOrderHom (DFinsupp.single i s))
    rw [cechS_single, cechMap_single, cechMap_single, cechS_single]
    refine single_ι_ι P U ?_ _ _ _ _ s
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [SimplexCategory.σ]

/-- **The local-to-global map is a quasi-isomorphism for every cover that has `J` as a member**,
for every prefactorization algebra. -/
theorem cech_quasiIso_of_mem (J : CI α) (hU : ∀ i, U i ≤ J) (j₀ : ι) (hj₀ : J ≤ U j₀) :
    QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app (cech P U J hU)) :=
  HomotopyEquiv.quasiIso_hom (cechExtraDegeneracy P U J hU j₀ hj₀).homotopyEquiv

end ExtraDeg

/-- **The local-to-global axiom holds for every finite causal cover** (card 64: a finite causal
cover has `J` as a member), for every prefactorization algebra. -/
theorem cech_quasiIso_of_finite (J : CI α) [Finite ι]
    (hc : IsCausalCover (fun i => (U i).toSet) J.toSet) :
    QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
      (cech P U J fun i => (CI.le_def _ _).mpr (hc.1 i))) := by
  obtain ⟨j₀, hj₀⟩ := finite_causal_cover_mem hc
  exact cech_quasiIso_of_mem P U J _ j₀ ((CI.le_def _ _).mpr hj₀.ge)

end SRFormal.CFA
