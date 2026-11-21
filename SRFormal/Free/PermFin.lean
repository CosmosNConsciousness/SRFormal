/-
# Combinatorics of permutations of `Fin n`

This file contains the facts about permutations of `{0, …, n-1}` used to build the action of
permutations on tensor powers `X^{⊗n}` in a symmetric monoidal category.

* `ext ρ` extends a permutation of `Fin n` to `Fin (n+1)` by fixing the last point.
* `cyc j` moves the last point to position `j` and shifts `j, …, n-1` up by one.
* Every `σ : Perm (Fin (n+1))` decomposes uniquely as `σ = ext (tau σ) ; cyc (σ (last n))`.
* `sw n i` is the adjacent transposition of `i` and `i+1` in `Fin (n+1)`.
* Four identities (a)–(d) show how `cyc j` interacts with an adjacent transposition.

Composition is written diagrammatically: `σ.trans τ` means "first `σ`, then `τ`".
-/
import SRFormal.Bord.Monoidal
import Mathlib.GroupTheory.Perm.Sign

namespace SRFormal

open Equiv

namespace PermFin

variable {n : ℕ}

/-- Value of `succAbove`. -/
lemma val_succAbove (p : Fin (n + 1)) (k : Fin n) :
    (p.succAbove k).val = if k.val < p.val then k.val else k.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h₁ h₂ h₂ <;> simp_all [Fin.lt_def]

/-- Extend a permutation of `Fin n` to `Fin (n+1)` by fixing the last point.
This is the bijection of the Bord morphism `φ ▷ x`. -/
def ext (ρ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  BordDir.blockSum ρ (Equiv.refl (Fin 1))

@[simp] lemma ext_castSucc (ρ : Perm (Fin n)) (k : Fin n) :
    ext ρ (Fin.castSucc k) = Fin.castSucc (ρ k) :=
  BordDir.blockSum_castAdd ρ _ k

@[simp] lemma ext_last (ρ : Perm (Fin n)) : ext ρ (Fin.last n) = Fin.last n := by
  show BordDir.blockSum ρ (Equiv.refl (Fin 1)) (Fin.natAdd n 0) = Fin.natAdd n 0
  rw [BordDir.blockSum_natAdd]; rfl

@[simp] lemma ext_symm_castSucc (ρ : Perm (Fin n)) (k : Fin n) :
    (ext ρ).symm (Fin.castSucc k) = Fin.castSucc (ρ.symm k) := by
  rw [Equiv.symm_apply_eq]; simp

@[simp] lemma ext_symm_last (ρ : Perm (Fin n)) : (ext ρ).symm (Fin.last n) = Fin.last n := by
  rw [Equiv.symm_apply_eq]; simp

@[simp] lemma ext_refl : ext (Equiv.refl (Fin n)) = Equiv.refl _ := by
  ext k : 1
  induction k using Fin.lastCases <;> simp

lemma ext_trans (ρ ρ' : Perm (Fin n)) : ext (ρ.trans ρ') = (ext ρ).trans (ext ρ') := by
  ext k : 1
  induction k using Fin.lastCases <;> simp

/-- `cyc j` sends the last point to `j`, and `castSucc k` to `j.succAbove k`. -/
def cyc (j : Fin (n + 1)) : Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans (finSuccEquiv' j).symm

@[simp] lemma cyc_last' (j : Fin (n + 1)) : cyc j (Fin.last n) = j := by
  simp [cyc, finSuccEquivLast_last]

@[simp] lemma cyc_castSucc (j : Fin (n + 1)) (k : Fin n) :
    cyc j (Fin.castSucc k) = j.succAbove k := by
  simp [cyc, finSuccEquivLast_castSucc, finSuccEquiv'_symm_some]

@[simp] lemma cyc_last : cyc (Fin.last n) = Equiv.refl _ := by
  ext k : 1
  induction k using Fin.lastCases <;> simp

/-- The permutation `tau σ` of `Fin n` in the decomposition `σ = ext (tau σ) ; cyc (σ last)`. -/
def tau (σ : Perm (Fin (n + 1))) : Perm (Fin n) :=
  (finSuccAboveEquiv (Fin.last n)).trans
    ((σ.subtypeEquiv (p := fun a => a ≠ Fin.last n) (q := fun b => b ≠ σ (Fin.last n))
      (fun _ => σ.injective.ne_iff.symm)).trans
      (finSuccAboveEquiv (σ (Fin.last n))).symm)

lemma succAbove_tau (σ : Perm (Fin (n + 1))) (k : Fin n) :
    (σ (Fin.last n)).succAbove (tau σ k) = σ (Fin.castSucc k) := by
  let x : {y // y ≠ σ (Fin.last n)} :=
    ⟨σ (Fin.castSucc k), σ.injective.ne (Fin.castSucc_ne_last k)⟩
  have h := (finSuccAboveEquiv (σ (Fin.last n))).apply_symm_apply x
  rw [finSuccAboveEquiv_apply] at h
  have h' := congrArg Subtype.val h
  have e : tau σ k = (finSuccAboveEquiv (σ (Fin.last n))).symm x := by
    simp only [tau, Equiv.trans_apply]
    congr 1
    apply Subtype.ext
    simp [x, finSuccAboveEquiv_apply]
  rw [e]; exact h'

/-- Decomposition: `σ = ext (tau σ) ; cyc (σ last)`. -/
lemma decomp (σ : Perm (Fin (n + 1))) : σ = (ext (tau σ)).trans (cyc (σ (Fin.last n))) := by
  ext k : 1
  induction k using Fin.lastCases with
  | last => simp
  | cast k => simp [succAbove_tau]

@[simp] lemma ext_trans_cyc_last (ρ : Perm (Fin n)) (j : Fin (n + 1)) :
    ((ext ρ).trans (cyc j)) (Fin.last n) = j := by simp

@[simp] lemma tau_ext_trans_cyc (ρ : Perm (Fin n)) (j : Fin (n + 1)) :
    tau ((ext ρ).trans (cyc j)) = ρ := by
  ext k : 1
  have h := succAbove_tau ((ext ρ).trans (cyc j)) k
  simp only [Equiv.trans_apply, ext_castSucc, cyc_castSucc, ext_last, cyc_last'] at h
  exact Fin.succAbove_right_injective h

/-- The adjacent transposition of `i` and `i + 1` in `Fin (n + 1)`. -/
def sw (n : ℕ) (i : Fin n) : Perm (Fin (n + 1)) := swap i.castSucc i.succ

/-- Adjacent transpositions generate the monoid of permutations. -/
lemma mclosure_sw (n : ℕ) : Submonoid.closure (Set.range (fun i : Fin n => sw n i)) = ⊤ :=
  Perm.mclosure_swap_castSucc_succ n

lemma sw_ext_castSucc (m : ℕ) (i : Fin m) : sw (m + 1) (Fin.castSucc i) = ext (sw m i) := by
  ext k : 1
  induction k using Fin.lastCases with
  | last =>
    simp only [sw, ext_last]
    rw [swap_apply_of_ne_of_ne]
    · exact (Fin.castSucc_lt_last _).ne'
    · simp [Fin.ext_iff]; omega
  | cast k =>
    simp only [sw, ext_castSucc, swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]

/-! ### Identities (a)–(d) between `cyc` and adjacent transpositions. -/

/-- Compare two permutations of `Fin (m+1)` by values. -/
lemma perm_ext_val {m : ℕ} {σ τ : Perm (Fin m)} (h : ∀ k, (σ k).val = (τ k).val) : σ = τ := by
  ext k : 1; exact Fin.ext (h k)

lemma val_swap {m : ℕ} (a b k : Fin m) :
    (swap a b k).val = if k.val = a.val then b.val else if k.val = b.val then a.val else k.val := by
  rw [swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

lemma val_ext {m : ℕ} (ρ : Perm (Fin m)) (k : Fin (m + 1)) :
    (ext ρ k).val = if h : k.val < m then (ρ ⟨k.val, h⟩).val else k.val := by
  induction k using Fin.lastCases with
  | last => simp
  | cast k => simp

lemma val_cyc {m : ℕ} (j : Fin (m + 1)) (k : Fin (m + 1)) :
    (cyc j k).val = if k.val = m then j.val else if k.val < j.val then k.val else k.val + 1 := by
  induction k using Fin.lastCases with
  | last => simp
  | cast k => simp [val_succAbove, k.isLt.ne]

/-- (a) If `i + 1 < j`, the transposition `(i, i+1)` passes under `cyc j` unchanged. -/
lemma cyc_sw_a {m : ℕ} (i : Fin m) (j : Fin (m + 2)) (h : i.val + 1 < j.val) :
    (cyc j).trans (sw (m + 1) (Fin.castSucc i)) = (ext (sw m i)).trans (cyc j) := by
  apply perm_ext_val; intro k
  simp only [Equiv.trans_apply, sw, val_swap, val_cyc, val_ext, Fin.val_castSucc, Fin.val_succ]
  have := k.isLt; have := j.isLt; have := i.isLt
  split_ifs <;> omega

/-- (b) `cyc (castSucc i) ; (i, i+1) = cyc (succ i)`. -/
lemma cyc_sw_b {m : ℕ} (i : Fin (m + 1)) :
    (cyc (Fin.castSucc i)).trans (sw (m + 1) i) = cyc i.succ := by
  apply perm_ext_val; intro k
  simp only [Equiv.trans_apply, sw, val_swap, val_cyc, Fin.val_castSucc, Fin.val_succ]
  have := k.isLt; have := i.isLt
  split_ifs <;> omega

/-- (c) `cyc (succ i) ; (i, i+1) = cyc (castSucc i)`. -/
lemma cyc_sw_c {m : ℕ} (i : Fin (m + 1)) :
    (cyc i.succ).trans (sw (m + 1) i) = cyc (Fin.castSucc i) := by
  apply perm_ext_val; intro k
  simp only [Equiv.trans_apply, sw, val_swap, val_cyc, Fin.val_castSucc, Fin.val_succ]
  have := k.isLt; have := i.isLt
  split_ifs <;> omega

/-- (d) If `j < i + 1`, the transposition `(i+1, i+2)` passes under `cyc j`, becoming
`(i, i+1)`. -/
lemma cyc_sw_d {m : ℕ} (i : Fin m) (j : Fin (m + 2)) (h : j.val < i.val + 1) :
    (cyc j).trans (sw (m + 1) i.succ) = (ext (sw m i)).trans (cyc j) := by
  apply perm_ext_val; intro k
  simp only [Equiv.trans_apply, sw, val_swap, val_cyc, val_ext, Fin.val_castSucc, Fin.val_succ]
  have := k.isLt; have := j.isLt; have := i.isLt
  split_ifs <;> omega

end PermFin

end SRFormal
