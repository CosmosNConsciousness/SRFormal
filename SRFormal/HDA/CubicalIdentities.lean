/-
Step 7 of 3 December (card 192): the cubical identities checked against a printed source.

Source: M. Grandis and L. Mauri, *Cubical sets and their site*, Theory Appl. Categ. 11 (2003),
relations (5) (faces and degeneracies) and (16) (connections), p. 189 and p. 192, for the maps

  δ^α_i = 2^{i−1} □ δ^α □ 2^{n−i} : 2^{n−1} → 2^n   (insert α at i),
  ε_i   = 2^{i−1} □ ε □ 2^{n−i}   : 2^n → 2^{n−1}   (delete coordinate i),
  γ^α_i = A^{i−1} ⊗ γ^α ⊗ A^{n−i} : 2^{n+1} → 2^n  (merge i, i+1; γ⁻ = ∨, γ⁺ = ∧),

composed right to left (their (17)). Ours (card 171) are `coface`, `codegen`, `coconn`, 0-based:
their δ^α_i is `coface (i−1) (α = +)`, ε_i is `codegen (i−1)`, γ^α_i is `coconn (i−1) (α = −)`.
So their "α = β" between a face δ^α and a connection γ^β reads `b = !a` for `coface _ a`,
`coconn _ b`.

* `cocubical_5_*`: every relation of (5) holds for the concrete maps.
* `cocubical_16_*`: every relation of (16) holds, except one printed case:
  **the case γ^β_j δ^α_i = δ^α_i ε_i for j = i − 1, α ≠ β is misprinted.** It fails
  (`gm16_printed_false`, at n = 2, i = 2, j = 1, α = +, β = −: (x₁, x₂) ↦ (1, x₂) on the left,
  (x₁, 1) on the right). What holds is δ^α_j ε_j for both j = i − 1 and j = i
  (`cocubical_16_face_absorb_left`, `cocubical_16_face_absorb_right`), which is the dual of
  Brown–Higgins–Sivera's ∂^α_j Γ^β_j = ∂^α_{j+1} Γ^β_j = ε_j ∂^α_j (β ≠ α).
* `precubical_identity`: the first relation of (5), dualized, is P2's precubical identity
  (eq. precubical-id) `∂^α_i ∂^β_j = ∂^β_{j−1} ∂^α_i` for i < j, in the form of
  `Precubical.face_face`; `PrecubicalSet.toPrecubical` turns every presheaf on `BoxP` into a
  `Precubical` (cards 69–71) with faces the images of the cofaces.
-/
import SRFormal.HDA.Connections
import SRFormal.HDA.Precubical

namespace SRFormal.HDA.Conn
/-- The `k`-th coordinate of a vertex, `false` out of range. -/
def at' {n : ℕ} (x : Cube n) (k : ℕ) : Bool := if h : k < n then x ⟨k, h⟩ else false
theorem at'_of_ge {n : ℕ} (x : Cube n) {k : ℕ} (h : n ≤ k) : at' x k = false := by
  simp [at', Nat.not_lt.2 h]
/-- `δ^α_i` coordinatewise (0-based), at every index. -/
theorem at'_coface {n : ℕ} (i : Fin (n + 1)) (α : Bool) (x : Cube n) (k : ℕ) :
    at' (coface i α x) k =
      if k < i then at' x k else if k = i then α else at' x (k - 1) := by
  have hi := i.isLt
  by_cases hk : k < n + 1
  · have e : at' (coface i α x) k = coface i α x ⟨k, hk⟩ := by simp [at', hk]
    rw [e]
    rcases lt_trichotomy k i with h | h | h
    · have hj : (⟨k, hk⟩ : Fin (n + 1)) < i := h
      rw [coface, Fin.insertNth_apply_below hj, eq_rec_constant]
      have hkn : k < n := by omega
      simp [at', h, hkn, Fin.castPred, Fin.castLT]
    · have hj : (⟨k, hk⟩ : Fin (n + 1)) = i := Fin.ext h
      rw [coface, hj, Fin.insertNth_apply_same]
      simp [h]
    · have hj : i < (⟨k, hk⟩ : Fin (n + 1)) := h
      rw [coface, Fin.insertNth_apply_above hj, eq_rec_constant]
      have h1 : ¬ k < i := by omega
      have h2 : ¬ k = i := by omega
      have h3 : k - 1 < n := by omega
      simp [at', h1, h2, h3, Fin.pred, Fin.subNat]
  · rw [at'_of_ge _ (show n + 1 ≤ k by omega), at'_of_ge x (show n ≤ k by omega),
      at'_of_ge x (show n ≤ k - 1 by omega)]
    split_ifs <;> first | rfl | omega
/-- `ε_i` coordinatewise (0-based), at every index. -/
theorem at'_codegen {n : ℕ} (i : Fin (n + 1)) (x : Cube (n + 1)) (k : ℕ) :
    at' (codegen i x) k = if k < i then at' x k else at' x (k + 1) := by
  have hi := i.isLt
  by_cases hk : k < n
  · have e : at' (codegen i x) k = codegen i x ⟨k, hk⟩ := by simp [at', hk]
    rw [e, codegen, Function.comp_apply]
    by_cases h : k < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega)]
      simp [at', h, show k < n + 1 by omega]
    · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega)]
      simp [at', h, show k + 1 < n + 1 by omega]
  · rw [at'_of_ge _ (show n ≤ k by omega), at'_of_ge x (show n + 1 ≤ k + 1 by omega)]
    split_ifs <;> first | rfl | omega

/-- Two vertices agree when all their coordinates do. -/
theorem cube_ext {n : ℕ} {x y : Cube n} (h : ∀ k, at' x k = at' y k) : x = y := by
  funext ⟨k, hk⟩
  have := h k
  simpa [at', hk] using this

/-- The operation of `coconn _ b`: `∨` for `b = true` (their γ⁻), `∧` otherwise (γ⁺). -/
def cop (b : Bool) (s t : Bool) : Bool := if b then (s || t) else (s && t)

/-- `γ^α_i` coordinatewise (0-based), at every index. -/
theorem at'_coconn {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Cube (n + 2)) (k : ℕ) :
    at' (coconn i b x) k =
      if k < i then at' x k else if k = i then cop b (at' x i) (at' x (i + 1)) else
        at' x (k + 1) := by
  have hi := i.isLt
  by_cases hk : k < n + 1
  · have e : at' (coconn i b x) k = coconn i b x ⟨k, hk⟩ := by simp [at', hk]
    rw [e, coconn]
    by_cases h1 : k < i
    · have : (⟨k, hk⟩ : Fin (n + 1)) < i := h1
      simp [this, h1, at', show k < n + 2 by omega]
    · have : ¬ (⟨k, hk⟩ : Fin (n + 1)) < i := h1
      by_cases h2 : k = i
      · have h3 : (⟨k, hk⟩ : Fin (n + 1)) = i := Fin.ext h2
        have a1 : at' x i = x i.castSucc := by simp [at', show (i : ℕ) < n + 2 by omega]; rfl
        have a2 : at' x (i + 1) = x i.succ := by simp [at', show (i : ℕ) + 1 < n + 2 by omega]; rfl
        simp only [this, h3, h2, a1, a2, ↓reduceIte, lt_irrefl]
        cases b <;> rfl
      · have h3 : ¬ (⟨k, hk⟩ : Fin (n + 1)) = i := fun h => h2 (congrArg Fin.val h)
        simp [this, h1, h2, h3, at', show k + 1 < n + 2 by omega]
  · rw [at'_of_ge _ (show n + 1 ≤ k by omega), at'_of_ge x (show n + 2 ≤ k + 1 by omega)]
    split_ifs <;> first | rfl | omega

theorem cop_assoc (b s t u : Bool) : cop b (cop b s t) u = cop b s (cop b t u) := by
  cases b <;> simp [cop, Bool.or_assoc, Bool.and_assoc]

/-- Normalize every coordinate, then compare indices. -/
macro "cube_tac" : tactic => `(tactic| (
  apply cube_ext; intro k
  simp only [Function.comp_apply, at'_coface, at'_codegen, at'_coconn, Fin.val_succ,
    Fin.val_castSucc]
  split_ifs <;> first | rfl | omega | (congr 1; omega) | exact cop_assoc _ _ _ _ | skip))

/-! ### Grandis–Mauri (5): faces and degeneracies (their indices are ours + 1) -/

/-- (5): `δ^β_j δ^α_i = δ^α_{i+1} δ^β_j` for `j ≤ i`. -/
theorem cocubical_5_face_face {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) (α β : Bool) (x : Cube n) :
    coface j.castSucc β (coface i α x) = coface i.succ α (coface j β x) := by
  have : (j : ℕ) ≤ i := hji
  cube_tac

/-- (5): `ε_i ε_j = ε_j ε_{i+1}` for `j ≤ i`. -/
theorem cocubical_5_degen_degen {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) (x : Cube (n + 2)) :
    codegen i (codegen j.castSucc x) = codegen j (codegen i.succ x) := by
  have : (j : ℕ) ≤ i := hji
  cube_tac

/-- (5): `ε_j δ^α_i = δ^α_{i−1} ε_j` for `j < i`. -/
theorem cocubical_5_degen_face_lt {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) (α : Bool)
    (x : Cube (n + 1)) :
    codegen j.castSucc (coface i.succ α x) = coface i α (codegen j x) := by
  have : (j : ℕ) ≤ i := hji
  cube_tac

/-- (5): `ε_i δ^α_i = 1`. -/
theorem cocubical_5_degen_face_eq {n : ℕ} (i : Fin (n + 1)) (α : Bool) (x : Cube n) :
    codegen i (coface i α x) = x := by
  cube_tac

/-- (5): `ε_j δ^α_i = δ^α_i ε_{j−1}` for `j > i`. -/
theorem cocubical_5_degen_face_gt {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) (α : Bool)
    (x : Cube (n + 1)) :
    codegen j.succ (coface i.castSucc α x) = coface i α (codegen j x) := by
  have : (i : ℕ) ≤ j := hij
  cube_tac

/-! ### Grandis–Mauri (16): connections -/

/-- (16): `γ^β_j γ^α_i = γ^α_i γ^β_{j+1}` for `j > i`. -/
theorem cocubical_16_conn_conn_gt {n : ℕ} (i j : Fin (n + 1)) (hij : i < j) (α β : Bool)
    (x : Cube (n + 3)) :
    coconn j β (coconn i.castSucc α x) = coconn i α (coconn j.succ β x) := by
  have : (i : ℕ) < j := hij
  cube_tac

/-- (16): `γ^α_i γ^α_i = γ^α_i γ^α_{i+1}` (associativity). -/
theorem cocubical_16_conn_conn_eq {n : ℕ} (i : Fin (n + 1)) (α : Bool) (x : Cube (n + 3)) :
    coconn i α (coconn i.castSucc α x) = coconn i α (coconn i.succ α x) := by
  cube_tac

/-- (16): `ε_j γ^α_i = γ^α_{i−1} ε_j` for `j < i`. -/
theorem cocubical_16_degen_conn_lt {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) (α : Bool)
    (x : Cube (n + 3)) :
    codegen j.castSucc (coconn i.succ α x) = coconn i α (codegen j.castSucc.castSucc x) := by
  have : (j : ℕ) ≤ i := hji
  cube_tac

/-- (16): `ε_i γ^α_i = ε_i ε_i`. -/
theorem cocubical_16_degen_conn_eq {n : ℕ} (i : Fin (n + 2)) (α : Bool) (x : Cube (n + 3)) :
    codegen i (coconn i α x) = codegen i (codegen i.castSucc x) := by
  cube_tac

/-- (16): `ε_j γ^α_i = γ^α_i ε_{j+1}` for `j > i`. -/
theorem cocubical_16_degen_conn_gt {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) (α : Bool)
    (x : Cube (n + 3)) :
    codegen j.succ (coconn i.castSucc α x) = coconn i α (codegen j.succ.succ x) := by
  have : (i : ℕ) ≤ j := hij
  cube_tac

/-- (16): `γ^β_j δ^α_i = δ^α_{i−1} γ^β_j` for `j < i − 1`. -/
theorem cocubical_16_conn_face_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : (j : ℕ) < i)
    (a b : Bool) (x : Cube (n + 2)) :
    coconn j.castSucc b (coface i.succ a x) = coface i a (coconn j b x) := by
  cube_tac

/-- (16): `γ^β_j δ^α_i = δ^α_i γ^β_{j−1}` for `j > i`. -/
theorem cocubical_16_conn_face_gt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : (i : ℕ) ≤ j)
    (a b : Bool) (x : Cube (n + 2)) :
    coconn j.succ b (coface i.castSucc a x) = coface i a (coconn j b x) := by
  cube_tac

/-- (16): `γ^β_j δ^α_i = 1` for `j = i`, `α = β` (unit; `b = !a` in our encoding). -/
theorem cocubical_16_face_unit_right {n : ℕ} (i : Fin (n + 1)) (a : Bool) (x : Cube (n + 1)) :
    coconn i (!a) (coface i.castSucc a x) = x := by
  cube_tac
  all_goals (cases a <;> simp [cop] <;> first | rfl | (congr 1; omega))

/-- (16): `γ^β_j δ^α_i = 1` for `j = i − 1`, `α = β` (unit). -/
theorem cocubical_16_face_unit_left {n : ℕ} (i : Fin (n + 1)) (a : Bool) (x : Cube (n + 1)) :
    coconn i (!a) (coface i.succ a x) = x := by
  cube_tac
  all_goals (cases a <;> simp [cop] <;> first | rfl | (congr 1; omega))

/-- (16): `γ^β_j δ^α_i = δ^α_i ε_i` for `j = i`, `α ≠ β` (absorbing; `b = a` here). -/
theorem cocubical_16_face_absorb_right {n : ℕ} (i : Fin (n + 1)) (a : Bool) (x : Cube (n + 1)) :
    coconn i a (coface i.castSucc a x) = coface i a (codegen i x) := by
  cube_tac
  all_goals (cases a <;> simp [cop] <;> first | rfl | (congr 1; omega))

/-- (16) **corrected**: for `j = i − 1`, `α ≠ β`, `γ^β_j δ^α_i = δ^α_j ε_j` (= `δ^α_{i−1} ε_{i−1}`),
not `δ^α_i ε_i` as printed. -/
theorem cocubical_16_face_absorb_left {n : ℕ} (i : Fin (n + 1)) (a : Bool) (x : Cube (n + 1)) :
    coconn i a (coface i.succ a x) = coface i a (codegen i x) := by
  cube_tac
  all_goals (cases a <;> simp [cop] <;> first | rfl | (congr 1; omega))

/-- **Grandis–Mauri (16) as printed fails** for `j = i − 1`, `α ≠ β`: at `n = 2`, `i = 2`, `j = 1`,
`α = +`, `β = −` and `x = (0, 0)`, `γ⁻_1 δ⁺_2 x = (1, 0)` but `δ⁺_2 ε_2 x = (0, 1)`. -/
theorem gm16_printed_false :
    coconn (0 : Fin 2) true (coface (1 : Fin 3) true ![false, false]) ≠
      coface (1 : Fin 2) true (codegen (1 : Fin 2) ![false, false]) := by
  intro h
  have := congrArg (fun y => at' y 0) h
  simp only [at'_coconn, at'_coface, at'_codegen] at this
  simp [at', cop] at this

open CategoryTheory

/-- The coface as a morphism of the precubical site. -/
def cofaceP {n : ℕ} (i : Fin (n + 1)) (α : Bool) : (⟨n⟩ : BoxP) ⟶ ⟨n + 1⟩ :=
  ⟨coface i α, Gen.face i α⟩

/-- **P2's precubical identity (eq. precubical-id) is the dual of Grandis–Mauri (5), first
line**: in `BoxP`, `δ^α_i ≫ δ^β_{j+1} = δ^β_j ≫ δ^α_i` for `i ≤ j` (0-based). -/
theorem precubical_identity {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) (α β : Bool) :
    cofaceP i α ≫ cofaceP j.succ β = cofaceP j β ≫ cofaceP i.castSucc α := by
  apply Subtype.ext
  funext x
  exact (cocubical_5_face_face j i hij β α x).symm

/-- Every presheaf on the precubical site is a `Precubical` (cards 69–71): the faces are the
images of the cofaces, and `face_face` is `precubical_identity`. -/
def PrecubicalSet.toPrecubical (X : PrecubicalSet) : SRFormal.HDA.Precubical where
  X n := X.obj (Opposite.op ⟨n⟩)
  face n i α := X.map (cofaceP i α).op
  face_face n i j hij α β x := by
    have h := congrArg (fun f => X.map f.op x) (precubical_identity i j hij α β)
    simpa [op_comp, Functor.map_comp, types_comp_apply] using h

end SRFormal.HDA.Conn
