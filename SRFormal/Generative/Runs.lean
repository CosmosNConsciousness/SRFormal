/-
# B3. Runs and their indices (P1 §2.1)

* Runs are `ℕ` as a preorder category: a run is `k ⟶ l`, i.e. `k ≤ l`.
* `entry k : List C` lists the classifiers entering at step `k` (`[]` when none enters).
* The *index* of the run `k ≤ l` is the word `entry (k+1) ++ ⋯ ++ entry l` in the free monoid
  on `C`. Composition of runs goes to concatenation of indices, strictly.
* The *length* of the run `k ≤ l` is the object `l − k` of 𝒟. Composition of runs goes to `⊗`
  in 𝒟, which is composition `f^a ≫ f^b` in `Bord^dir_1` (P3 Prop 5.3).
-/
import SRFormal.Bord.Syntax
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Order.Category.Preord

namespace SRFormal

open CategoryTheory MonoidalCategory BordDir

variable {C : Type*} (entry : ℕ → List C)

/-- The classifiers entering at steps `k+1, …, l`. -/
def word (k l : ℕ) : List C := ((List.range' (k + 1) (l - k)).map entry).flatten

@[simp] lemma word_self (k : ℕ) : word entry k k = [] := by simp [word]

lemma word_succ (k : ℕ) : word entry k (k + 1) = entry (k + 1) := by
  simp [word]

/-- Concatenation of adjacent runs. -/
lemma word_trans {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    word entry k m = word entry k l ++ word entry l m := by
  unfold word
  have h : List.range' (k + 1) (m - k) =
      List.range' (k + 1) (l - k) ++ List.range' (l + 1) (m - l) := by
    rw [show l + 1 = (k + 1) + 1 * (l - k) by omega, List.range'_append]
    congr 1; omega
  rw [h, List.map_append, List.flatten_append]

/-- The index of a run, as an element of the free monoid on `C`. -/
def runIndex {k l : ℕ} (_ : k ⟶ l) : FreeMonoid C := FreeMonoid.ofList (word entry k l)

/-- **Indices concatenate** (P1 §2.1): a run `ω₁` followed by a run `ω₂` has the concatenated
index. -/
theorem runIndex_comp {k l m : ℕ} (h₁ : k ⟶ l) (h₂ : l ⟶ m) :
    runIndex entry (h₁ ≫ h₂) = runIndex entry h₁ * runIndex entry h₂ := by
  simp only [runIndex]
  rw [word_trans entry (leOfHom h₁) (leOfHom h₂)]
  rfl

@[simp] lemma runIndex_id (k : ℕ) : runIndex entry (𝟙 k) = 1 := by
  simp [runIndex]

/-- **The index functor** `runs ⥤ SingleObj (FreeMonoid C)ᵐᵒᵖ`. Mathlib composes morphisms of
`SingleObj M` as `f ≫ g = g * f`, so the free monoid is taken with reversed multiplication:
then `index (h₁ ≫ h₂) = index h₁ ++ index h₂` in reading order. -/
def indexFunctor : ℕ ⥤ SingleObj (FreeMonoid C)ᵐᵒᵖ where
  obj _ := SingleObj.star _
  map h := MulOpposite.op (runIndex entry h)
  map_id k := by
    show MulOpposite.op (runIndex entry (𝟙 k)) = 1
    rw [runIndex_id]; rfl
  map_comp h₁ h₂ := by
    show MulOpposite.op (runIndex entry (h₁ ≫ h₂)) =
      MulOpposite.op (runIndex entry h₂) * MulOpposite.op (runIndex entry h₁)
    rw [runIndex_comp, ← MulOpposite.op_mul]

lemma indexFunctor_map {k l : ℕ} (h : k ⟶ l) :
    (indexFunctor entry).map h = MulOpposite.op (FreeMonoid.ofList (word entry k l)) := rfl

/-- The length of a run `k ≤ l`, as the object `l − k` of 𝒟. -/
def runLength {k l : ℕ} (_ : k ⟶ l) : Syntax := ⟨l - k⟩

/-- **Lengths add** under composition of runs: `length (h₁ ≫ h₂) = length h₁ ⊗ length h₂`
in 𝒟. -/
theorem runLength_comp {k l m : ℕ} (h₁ : k ⟶ l) (h₂ : l ⟶ m) :
    runLength (h₁ ≫ h₂) = runLength h₁ ⊗ runLength h₂ := by
  have := leOfHom h₁; have := leOfHom h₂
  apply Discrete.ext
  show m - k = (l - k) + (m - l)
  omega

/-- **The link to P3 Prop 5.3:** under `𝒟 ≃ End(x)`, `⊗` of 𝒟 is composition in
`Bord^dir_1`. The path of a composite run is the composite of the paths. -/
theorem runLength_comp_bord {k l m : ℕ} (h₁ : k ⟶ l) (h₂ : l ⟶ m) :
    (syntaxEquiv.functor.obj (runLength (h₁ ≫ h₂))).as.asHom =
      (syntaxEquiv.functor.obj (runLength h₁)).as.asHom ≫
        (syntaxEquiv.functor.obj (runLength h₂)).as.asHom := by
  have := leOfHom h₁; have := leOfHom h₂
  simp only [runLength, syntaxEquiv_functor_obj]
  rw [show m - k = (m - l) + (l - k) by omega, pow_add, End.mul_asHom]

end SRFormal
