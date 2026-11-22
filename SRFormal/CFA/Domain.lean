/-
# The directed causal domain (P2 §3.1, Def "Directed Causal Domain"; Lem "No spacelike separation")

Intervals live in a linear order `α`. `I ≺ J` means every point of `I` precedes every point of
`J`. The lemma holds for any two disjoint nonempty order-convex sets of a linear order, so in
particular for open intervals of `ℝ_{>0}`.

`CI α` is the causal domain: the empty interval and the open intervals `(a, b)` with `a < b`,
ordered by inclusion of the underlying sets. Over a densely ordered `α` every `(a, b)` is nonempty.
-/
import Mathlib

namespace SRFormal.CFA

variable {α : Type*} [LinearOrder α]

/-- `I ≺ J`: every point of `I` precedes every point of `J`. -/
def Precedes (I J : Set α) : Prop := ∀ x ∈ I, ∀ y ∈ J, x < y

/-- **P2 Lem "No spacelike separation"**, in the general form: two disjoint nonempty order-convex
subsets of a linear order are strictly ordered, one before the other, and never both. -/
theorem no_perp {I J : Set α} (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nonempty)
    (hJn : J.Nonempty) (hdisj : Disjoint I J) :
    (Precedes I J ∨ Precedes J I) ∧ ¬(Precedes I J ∧ Precedes J I) := by
  obtain ⟨x, hx⟩ := hIn
  obtain ⟨y, hy⟩ := hJn
  have hne : ∀ z, z ∈ I → z ∈ J → False := fun z h1 h2 =>
    Set.disjoint_left.mp hdisj h1 h2
  refine ⟨?_, fun ⟨h1, h2⟩ => lt_asymm (h1 x hx y hy) (h2 y hy x hx)⟩
  -- the key step: if `x < y` then `I ≺ J`
  have key : ∀ {I J : Set α}, I.OrdConnected → J.OrdConnected → (∀ z, z ∈ I → z ∈ J → False) →
      ∀ x ∈ I, ∀ y ∈ J, x < y → Precedes I J := by
    intro I J hI hJ hne x hx y hy hxy x' hx' y' hy'
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hcon with h | h
    · exact hne x' hx' (h ▸ hy')
    · -- `y' < x'`
      rcases le_or_gt y x' with h1 | h1
      · exact hne y (hI.out hx hx' ⟨hxy.le, h1⟩) hy
      · exact hne x' hx' (hJ.out hy' hy ⟨h.le, h1.le⟩)
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl (key hI hJ hne x hx y hy h)
  · exact absurd (h ▸ hy) (fun hy' => hne x hx hy')
  · exact Or.inr (key hJ hI (fun z h1 h2 => hne z h2 h1) y hy x hx h)

/-- **P2 Lem "No spacelike separation"** for open intervals. -/
theorem no_perp_Ioo {a₁ b₁ a₂ b₂ : α} (h₁ : (Set.Ioo a₁ b₁).Nonempty)
    (h₂ : (Set.Ioo a₂ b₂).Nonempty) (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) :
    (Precedes (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ∨ Precedes (Set.Ioo a₂ b₂) (Set.Ioo a₁ b₁)) ∧
      ¬(Precedes (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ∧ Precedes (Set.Ioo a₂ b₂) (Set.Ioo a₁ b₁)) :=
  no_perp Set.ordConnected_Ioo Set.ordConnected_Ioo h₁ h₂ hdisj

/-- The causal domain: the empty interval and the open intervals `(a, b)`, `a < b`. -/
inductive CI (α : Type*) [LinearOrder α]
  | empty : CI α
  | ioo (a b : α) (h : a < b) : CI α

namespace CI

/-- The underlying set. -/
def toSet : CI α → Set α
  | empty => ∅
  | ioo a b _ => Set.Ioo a b

/-- Inclusion of intervals. -/
instance : LE (CI α) := ⟨fun I J => I.toSet ⊆ J.toSet⟩

theorem le_def (I J : CI α) : I ≤ J ↔ I.toSet ⊆ J.toSet := Iff.rfl

theorem le_refl' (I : CI α) : I ≤ I := (le_def I I).mpr subset_rfl
theorem le_trans' {I J K : CI α} (h₁ : I ≤ J) (h₂ : J ≤ K) : I ≤ K :=
  (le_def I K).mpr (subset_trans ((le_def I J).mp h₁) ((le_def J K).mp h₂))

/-- `I ≺ J` on the causal domain. -/
def Prec (I J : CI α) : Prop := Precedes I.toSet J.toSet

theorem toSet_nonempty [DenselyOrdered α] {a b : α} (h : a < b) :
    (ioo a b h).toSet.Nonempty := Set.nonempty_Ioo.mpr h

/-- Over a dense order, nothing nonempty is contained in `∅`. -/
theorem not_ioo_le_empty [DenselyOrdered α] {a b : α} (h : a < b) : ¬ (ioo a b h ≤ empty) := by
  intro hle
  obtain ⟨x, hx⟩ := toSet_nonempty h
  exact (le_def _ _).mp hle hx

/-- **No spacelike separation on `𝓘`**: disjoint nonempty intervals are causally ordered. -/
theorem no_perp_CI [DenselyOrdered α] {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hdisj : Disjoint (ioo a₁ b₁ h₁).toSet (ioo a₂ b₂ h₂).toSet) :
    (Prec (ioo a₁ b₁ h₁) (ioo a₂ b₂ h₂) ∨ Prec (ioo a₂ b₂ h₂) (ioo a₁ b₁ h₁)) ∧
      ¬(Prec (ioo a₁ b₁ h₁) (ioo a₂ b₂ h₂) ∧ Prec (ioo a₂ b₂ h₂) (ioo a₁ b₁ h₁)) :=
  no_perp_Ioo (toSet_nonempty h₁) (toSet_nonempty h₂) hdisj

end CI

/-- A causal (Weiss) cover of `J`: every finite subset of `J` lies in a single member. -/
def IsCausalCover {ι : Type*} (U : ι → Set α) (J : Set α) : Prop :=
  (∀ i, U i ⊆ J) ∧ ∀ s : Finset α, (↑s : Set α) ⊆ J → ∃ i, (↑s : Set α) ⊆ U i

/-- P2's example: `{(0,2), (1,3)}` covers `(0,3)` but is not a causal cover, since no member
contains `{1/2, 5/2}`. -/
theorem example_not_causal_cover :
    (Set.Ioo (0 : ℝ) 2 ∪ Set.Ioo 1 3 = Set.Ioo 0 3) ∧
      ¬ IsCausalCover (fun b : Bool => if b then Set.Ioo (0 : ℝ) 2 else Set.Ioo 1 3)
        (Set.Ioo 0 3) := by
  constructor
  · ext x; simp only [Set.mem_union, Set.mem_Ioo]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      by_cases h : x < 2
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨by linarith, h2⟩
  · rintro ⟨-, h⟩
    obtain ⟨i, hi⟩ := h {1/2, 5/2} (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> constructor <;> norm_num)
    have h1 : (1/2 : ℝ) ∈ ({1/2, 5/2} : Finset ℝ) := by simp
    have h2 : (5/2 : ℝ) ∈ ({1/2, 5/2} : Finset ℝ) := by simp
    cases i
    · have := hi h1; simp at this; norm_num at this
    · have := hi h2; simp at this; norm_num at this

omit [LinearOrder α] in
/-- **Finite causal covers** (towards P2 Prop "Local-to-Global Axiom"): a finite causal cover of
`J` has `J` itself as a member. If no member were `J`, pick `xᵢ ∈ J \ Uᵢ`; the finite set `{xᵢ}`
lies in no single member. So for finite causal covers the Čech local-to-global map is the
augmentation of a cover containing the whole space, which is a homotopy equivalence. -/
theorem finite_causal_cover_mem {ι : Type*} [Finite ι] {U : ι → Set α} {J : Set α}
    (h : IsCausalCover U J) : ∃ i, U i = J := by
  by_contra hne
  push Not at hne
  have hx : ∀ i, ∃ x ∈ J, x ∉ U i := fun i => by
    by_contra hc
    push Not at hc
    exact hne i (subset_antisymm (h.1 i) hc)
  choose x hxJ hxU using hx
  obtain ⟨j, hj⟩ := h.2 (Set.finite_range x).toFinset (by
    intro y hy
    simp only [Set.Finite.coe_toFinset, Set.mem_range] at hy
    obtain ⟨i, rfl⟩ := hy
    exact hxJ i)
  exact hxU j (hj (by simp))

end SRFormal.CFA
