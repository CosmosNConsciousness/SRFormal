/-
# Precubical sets and higher-dimensional automata (P2 §4.1, Def "Higher-Dimensional Automaton";
§4.2, Def "Cubical Chain Complex", Lem "∂_□² = 0")

A precubical set has sets `X n` of `n`-cubes and face maps `∂^α_i : X (n+1) → X n`. Faces are
indexed from `0`: `face n i α` with `i : Fin (n+1)` is the paper's `∂^α_{i+1}`, and `α = true`
is the back face `∂¹`. The precubical identity `∂^α_i ∂^β_j = ∂^β_{j−1} ∂^α_i` (`i < j`) reads
`face n i α ∘ face (n+1) j.succ β = face n j β ∘ face (n+1) i.castSucc α` for `i ≤ j`.

* `oneDim`: the 1-dimensional precubical set of a directed graph (a pass graph), with no cubes
  above dimension 1; `cycle N` is `C_N`.
* `tensorOne X G`: the tensor product with a 1-dimensional precubical set. Iterating from the
  point gives `𝒢₁ ⊗ ⋯ ⊗ 𝒢_r`.
* The cubical chain complex `ℤ[X_n]` with `∂_□ = Σ_i (−1)^{i−1}(∂¹_i − ∂⁰_i)`, and `∂_□² = 0`.
-/
import Mathlib

namespace SRFormal.HDA

/-- A precubical set. -/
structure Precubical where
  X : ℕ → Type
  face : ∀ n, Fin (n + 1) → Bool → X (n + 1) → X n
  face_face : ∀ n (i j : Fin (n + 1)), i ≤ j → ∀ α β (x : X (n + 2)),
    face n i α (face (n + 1) j.succ β x) = face n j β (face (n + 1) i.castSucc α x)

/-! ### One-dimensional precubical sets (pass graphs) -/

/-- The 1-dimensional precubical set of a directed graph: vertices `V`, edges `E`, source and
target. -/
def oneDim (V E : Type) (s t : E → V) : Precubical where
  X n := match n with
    | 0 => V
    | 1 => E
    | _ + 2 => Empty
  face n := match n with
    | 0 => fun _ α e => if α then t e else s e
    | _ + 1 => fun _ _ x => Empty.elim x
  face_face n _ _ _ _ _ x := match n, x with
    | 0, x => Empty.elim x
    | _ + 1, x => Empty.elim x

theorem oneDim_no_higher (V E : Type) (s t : E → V) (n : ℕ) :
    IsEmpty ((oneDim V E s t).X (n + 2)) := ⟨fun x => Empty.elim x⟩

/-- The pass graph `C_N` as a 1-dimensional precubical set: vertices and edges `Fin N`, edge
`j : v_j → v_{j+1}`. -/
def cycle (N : ℕ) [NeZero N] : Precubical := oneDim (Fin N) (Fin N) id (· + 1)

/-- **`C_N` has no cubes above dimension one.** -/
theorem cycle_no_higher (N : ℕ) [NeZero N] (n : ℕ) : IsEmpty ((cycle N).X (n + 2)) :=
  oneDim_no_higher _ _ _ _ n

/-- The point: one vertex, nothing else. -/
def point : Precubical := oneDim Unit Empty (fun e => e.elim) (fun e => e.elim)

/-! ### The tensor product with a one-dimensional precubical set -/

section Tensor

variable (P : Precubical) (V E : Type) (s t : E → V)

/-- The cubes of `X ⊗ G`: `(X ⊗ G)_0 = X_0 × V` and `(X ⊗ G)_{n+1} = X_{n+1} × V ⊕ X_n × E`. -/
def TX : ℕ → Type
  | 0 => P.X 0 × V
  | n + 1 => P.X (n + 1) × V ⊕ P.X n × E

/-- Put an element of `X_n × V` into `(X ⊗ G)_n`. -/
def TX.vert : (n : ℕ) → P.X n × V → TX P V E n
  | 0, y => y
  | _ + 1, y => Sum.inl y

/-- The endpoint of an edge selected by `α`. -/
def endpt (α : Bool) (e : E) : V := if α then t e else s e

/-- The face maps of `X ⊗ G`. The last direction is that of `G`. -/
def TX.face (n : ℕ) (i : Fin (n + 1)) (α : Bool) : TX P V E (n + 1) → TX P V E n
  | Sum.inl (x, v) => TX.vert P V E n (P.face n i α x, v)
  | Sum.inr (x, e) =>
    if h : (i : ℕ) = n then TX.vert P V E n (x, endpt V E s t α e)
    else match n, i, x, h with
      | m + 1, i, x, h => Sum.inr (P.face m ⟨i, by omega⟩ α x, e)
      | 0, i, _, h => absurd (by omega : (i : ℕ) = 0) h

theorem TX.face_vert (n : ℕ) (i : Fin (n + 1)) (α : Bool) (y : P.X (n + 1) × V) :
    TX.face P V E s t n i α (Sum.inl y) = TX.vert P V E n (P.face n i α y.1, y.2) := rfl

theorem TX.face_vert_vert (n : ℕ) (i : Fin (n + 1)) (α : Bool) (y : P.X (n + 1) × V) :
    TX.face P V E s t n i α (TX.vert P V E (n + 1) y) =
      TX.vert P V E n (P.face n i α y.1, y.2) := rfl

theorem TX.face_last (n : ℕ) (α : Bool) (x : P.X n) (e : E) :
    TX.face P V E s t n (Fin.last n) α (Sum.inr (x, e)) = TX.vert P V E n (x, endpt V E s t α e) := by
  simp [TX.face]

theorem TX.face_lt (m : ℕ) (i : Fin (m + 2)) (hi : (i : ℕ) < m + 1) (α : Bool) (x : P.X (m + 1))
    (e : E) : TX.face P V E s t (m + 1) i α (Sum.inr (x, e)) =
      Sum.inr (P.face m ⟨i, hi⟩ α x, e) := by
  simp [TX.face, show ¬ ((i : ℕ) = m + 1) by omega]
  rfl

/-- **The tensor product `X ⊗ G`** of a precubical set with a 1-dimensional one. -/
def tensorOne : Precubical where
  X := TX P V E
  face := TX.face P V E s t
  face_face n i j hij α β y := by
    rcases y with ⟨x, v⟩ | ⟨x, e⟩
    · change TX.face P V E s t n i α (TX.vert P V E (n + 1) _) =
        TX.face P V E s t n j β (TX.vert P V E (n + 1) _)
      rw [TX.face_vert_vert, TX.face_vert_vert, P.face_face n i j hij]
    · by_cases hj : (j : ℕ) = n
      · have hjl : j.succ = Fin.last (n + 1) := by ext; simp [hj]
        have hil : (i.castSucc : ℕ) < n + 1 := by simp; omega
        rw [hjl, TX.face_last, TX.face_lt P V E s t n i.castSucc hil, TX.face_vert_vert]
        have hjl' : j = Fin.last n := by ext; simp [hj]
        subst hjl'
        rw [TX.face_last]
        rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.isLt; omega⟩
        have hj' : (j.succ : ℕ) < m + 2 := by simp only [Fin.val_succ]; omega
        have hi' : (i.castSucc : ℕ) < m + 2 := by
          have := Fin.le_def.mp hij; simp only [Fin.val_castSucc]; omega
        rw [TX.face_lt P V E s t (m + 1) j.succ hj', TX.face_lt P V E s t (m + 1) i.castSucc hi',
          TX.face_lt P V E s t m i (by have := Fin.le_def.mp hij; omega),
          TX.face_lt P V E s t m j (by omega)]
        congr 2
        have := P.face_face m ⟨i, by have := Fin.le_def.mp hij; omega⟩ ⟨j, by omega⟩
          (Fin.le_def.mpr (Fin.le_def.mp hij)) α β x
        convert this using 3 <;> exact Fin.ext (by simp)

end Tensor

/-- The product of two pass graphs: `(point ⊗ 𝒢₁) ⊗ 𝒢₂`. -/
def tensor2 (V₁ E₁ : Type) (s₁ t₁ : E₁ → V₁) (V₂ E₂ : Type) (s₂ t₂ : E₂ → V₂) : Precubical :=
  tensorOne (tensorOne point V₁ E₁ s₁ t₁) V₂ E₂ s₂ t₂

/-- **The cubes of `𝒢₁ ⊗ 𝒢₂`**: a 2-cube is a pair of passes `(e₁, e₂)`, a 1-cube a pass of one
process together with a state of the other, a 0-cube a pair of states, and there are no cubes of
dimension ≥ 3. -/
theorem tensor2_cubes (V₁ E₁ : Type) (s₁ t₁ : E₁ → V₁) (V₂ E₂ : Type) (s₂ t₂ : E₂ → V₂) :
    (tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X 0 = ((Unit × V₁) × V₂) ∧
    (tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X 1 = ((Empty × V₁ ⊕ Unit × E₁) × V₂ ⊕ (Unit × V₁) × E₂) ∧
    (tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X 2 =
      ((Empty × V₁ ⊕ Empty × E₁) × V₂ ⊕ (Empty × V₁ ⊕ Unit × E₁) × E₂) ∧
    ∀ n, IsEmpty ((tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X (n + 3)) := by
  refine ⟨rfl, rfl, rfl, fun n => ?_⟩
  refine ⟨fun x => ?_⟩
  change (TX (tensorOne point V₁ E₁ s₁ t₁) V₂ E₂ (n + 3)) at x
  rcases x with ⟨y, _⟩ | ⟨y, _⟩
  · change TX point V₁ E₁ (n + 3) at y
    rcases y with ⟨z, _⟩ | ⟨z, _⟩ <;> exact Empty.elim z
  · change TX point V₁ E₁ (n + 2) at y
    rcases n with _ | m
    · rcases y with ⟨z, _⟩ | ⟨z, _⟩ <;> exact Empty.elim z
    · rcases y with ⟨z, _⟩ | ⟨z, _⟩ <;> exact Empty.elim z

/-! ### The cubical chain complex (P2 Def "Cubical Chain Complex", Lem "∂_□² = 0") -/

namespace Precubical

variable (P : Precubical)

/-- `C_n = ℤ[X_n]`. -/
abbrev C (n : ℕ) := P.X n →₀ ℤ

/-- `∂_□ x = Σ_i (−1)^{i−1} (∂¹_i x − ∂⁰_i x)` on a generator (0-indexed: `(−1)^i`). -/
noncomputable def bdGen (n : ℕ) (x : P.X (n + 1)) : P.C n :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
    (Finsupp.single (P.face n i true x) 1 - Finsupp.single (P.face n i false x) 1)

/-- The cubical boundary `∂_□ : C_{n+1} → C_n`. -/
noncomputable def bd (n : ℕ) : P.C (n + 1) →ₗ[ℤ] P.C n := Finsupp.linearCombination ℤ (P.bdGen n)

/-- The sign `ε_α`: `+1` for the back face, `−1` for the front face. -/
def eps (α : Bool) : ℤ := if α then 1 else -1

theorem bdGen_eq (n : ℕ) (x : P.X (n + 1)) :
    P.bdGen n x = ∑ i : Fin (n + 1), ∑ α : Bool,
      ((-1 : ℤ) ^ (i : ℕ) * eps α) • Finsupp.single (P.face n i α x) 1 := by
  simp only [bdGen, Fintype.sum_bool, eps]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sub_eq_add_neg, add_comm]

/-- The double boundary of a generator as a sum over pairs (inner face `i`, outer face `k`). -/
theorem bd_bdGen (n : ℕ) (x : P.X (n + 2)) :
    P.bd n (P.bdGen (n + 1) x) = ∑ p : Fin (n + 2) × Fin (n + 1), ∑ ab : Bool × Bool,
      ((-1 : ℤ) ^ ((p.1 : ℕ) + p.2) * (eps ab.1 * eps ab.2)) •
        Finsupp.single (P.face n p.2 ab.2 (P.face (n + 1) p.1 ab.1 x)) 1 := by
  have hbd : ∀ y : P.X (n + 1), P.bd n (Finsupp.single y 1) = P.bdGen n y := fun y => by
    simp [bd, Finsupp.linearCombination_single]
  rw [bdGen_eq]
  simp only [map_sum, map_smul, hbd, bdGen_eq, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [pow_add]; ring

/-- **P2 Lem "∂_□² = 0"**. -/
theorem bd_bd (n : ℕ) : P.bd n ∘ₗ P.bd (n + 1) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [show P.bd (n + 1) (Finsupp.single x 1) = P.bdGen (n + 1) x by
    simp [bd, Finsupp.linearCombination_single]]
  rw [bd_bdGen]
  -- the sign-reversing involution on pairs
  have hlt : ∀ p : Fin (n + 2) × Fin (n + 1), ¬ p.2.castSucc < p.1 → (p.1 : ℕ) < n + 1 := by
    intro p h
    have h1 := Fin.not_lt.mp h
    have h2 := p.2.isLt
    rw [Fin.le_def, Fin.val_castSucc] at h1
    omega
  let τ : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) := fun p =>
    if h : p.2.castSucc < p.1 then (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt h))
    else (p.2.succ, p.1.castLT (hlt p h))
  let g : Fin (n + 2) × Fin (n + 1) → P.C n := fun p => ∑ ab : Bool × Bool,
      ((-1 : ℤ) ^ ((p.1 : ℕ) + p.2) * (eps ab.1 * eps ab.2)) •
        Finsupp.single (P.face n p.2 ab.2 (P.face (n + 1) p.1 ab.1 x)) 1
  change ∑ p, g p = 0
  refine Finset.sum_involution (fun p _ => τ p) (fun p _ => ?_) (fun p _ _ => ?_)
    (fun p _ => Finset.mem_univ _) (fun p _ => ?_)
  · -- `g p + g (τ p) = 0`
    obtain ⟨i, k⟩ := p
    rw [add_eq_zero_iff_eq_neg]
    by_cases h : k.castSucc < i
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), i = j.succ := ⟨i.pred (Fin.ne_zero_of_lt h), by simp⟩
      have hkj : k ≤ j := by
        have := Fin.lt_def.mp h; simp at this; exact Fin.le_def.mpr (by omega)
      have hτ : τ (j.succ, k) = (k.castSucc, j) := by simp only [τ, h, ↓reduceDIte, Fin.pred_succ]
      rw [hτ]
      simp only [g, ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun ab => ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [P.face_face n k j hkj ab.2 ab.1 x, ← neg_smul]
      congr 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show (j : ℕ) + 1 + k = (k + j) + 1 by ring, pow_succ]
      ring
    · have hik : i ≤ k.castSucc := Fin.not_lt.mp h
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), i = j.castSucc :=
        ⟨i.castLT (by have := Fin.le_def.mp hik; simp at this; omega), by simp⟩
      have hjk : j ≤ k := by have := Fin.le_def.mp hik; simp at this; exact Fin.le_def.mpr this
      have hτ : τ (j.castSucc, k) = (k.succ, j) := by
        simp only [τ, h, ↓reduceDIte, Fin.castLT_castSucc]
      rw [hτ]
      simp only [g, ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun ab => ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [← P.face_face n j k hjk ab.1 ab.2 x, ← neg_smul]
      congr 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show (k : ℕ) + 1 + j = (j + k) + 1 by ring, pow_succ]
      ring
  · -- `τ` has no fixed points
    obtain ⟨i, k⟩ := p
    simp only [τ]
    split_ifs with h
    · intro heq; have := congrArg Prod.fst heq; simp at this; rw [this] at h; exact lt_irrefl _ h
    · intro heq; have := congrArg Prod.fst heq; simp at this
      rw [← this] at h; exact h Fin.castSucc_lt_succ
  · -- `τ` is an involution
    obtain ⟨i, k⟩ := p
    by_cases h : k.castSucc < i
    · have h2 : ¬ (i.pred (Fin.ne_zero_of_lt h)).castSucc < k.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.not_lt, Fin.le_def]
        have := Fin.lt_def.mp h; simp at *; omega
      simp only [τ, h, h2, ↓reduceDIte]; simp
    · have h2 : (i.castLT (hlt (i, k) h)).castSucc < k.succ := by
        rw [Fin.lt_def]; have := Fin.not_lt.mp h; simp [Fin.le_def] at *; omega
      simp only [τ, h, h2, ↓reduceDIte]; simp

end Precubical

end SRFormal.HDA
