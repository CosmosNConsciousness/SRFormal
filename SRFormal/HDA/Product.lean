/-
# The r-fold product of pass graphs (P2 §4.1, Def "Higher-Dimensional Automaton")

P2: "For concurrent processes with pass graphs 𝒢₁, …, 𝒢_r, each a precubical set of dimension
one, HDA_• is their product 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r, whose n-cubes are the n-tuples of passes of n distinct
processes together with a state of each of the others."

`tensorN r V E s t` is the product of the pass graphs `(V i, E i, s i, t i)`, `i : Fin r`, built by
`tensorOne` one graph at a time (process `0` is the last direction added). `Cubes r V E n` is the
paper's description: a choice, for each process `i`, of a state `V i` or a pass `E i`, with exactly
`n` passes. The theorem `tensorN_cubes` identifies the two for every `r` and `n`.
-/
import SRFormal.HDA.Precubical

open Finset

namespace SRFormal.HDA

/-- The number of processes taking a pass. -/
def edges {r : ℕ} {V E : Fin r → Type} (c : ∀ i, V i ⊕ E i) : ℕ := #{i | (c i).isRight}

/-- The paper's n-cubes of `𝒢₁ ⊗ ⋯ ⊗ 𝒢_r`: for each process a state or a pass, with exactly `n`
passes, that is, passes of `n` distinct processes and a state of each of the others. -/
def Cubes (r : ℕ) (V E : Fin r → Type) (n : ℕ) : Type :=
  {c : ∀ i, V i ⊕ E i // edges c = n}

theorem edges_cons {r : ℕ} {V E : Fin (r + 1) → Type} (c : ∀ i, V i ⊕ E i) :
    edges c = (if (c 0).isRight then 1 else 0) + edges (fun i => c i.succ) := by
  unfold edges
  rw [Fin.card_filter_univ_succ']

private theorem edges_cons_inl {r : ℕ} {V E : Fin (r + 1) → Type} (v : V 0)
    (c : ∀ i : Fin r, V i.succ ⊕ E i.succ) :
    edges (Fin.cons (α := fun i => V i ⊕ E i) (Sum.inl v) c) = edges c := by
  rw [edges_cons]; simp

private theorem edges_cons_inr {r : ℕ} {V E : Fin (r + 1) → Type} (e : E 0)
    (c : ∀ i : Fin r, V i.succ ⊕ E i.succ) :
    edges (Fin.cons (α := fun i => V i ⊕ E i) (Sum.inr e) c) = edges c + 1 := by
  rw [edges_cons]; simp [add_comm]

private theorem cons_head_tail {r : ℕ} {V E : Fin (r + 1) → Type} (c : ∀ i, V i ⊕ E i) :
    Fin.cons (α := fun i => V i ⊕ E i) (c 0) (fun i => c i.succ) = c := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Splitting off process `0`, no passes. -/
def cubesZero {r : ℕ} (V E : Fin (r + 1) → Type) :
    Cubes (r + 1) V E 0 ≃ Cubes r (fun i => V i.succ) (fun i => E i.succ) 0 × V 0 where
  toFun c :=
    (⟨fun i => c.1 i.succ, by have := edges_cons c.1; have := c.2; omega⟩,
     Sum.getLeft (c.1 0) (by
        have h1 := edges_cons c.1; have h2 := c.2
        cases h : c.1 0 with
        | inl v => rfl
        | inr e => rw [h] at h1; simp at h1; omega))
  invFun p := ⟨Fin.cons (α := fun i => V i ⊕ E i) (Sum.inl p.2) p.1.1, by
    rw [edges_cons_inl]; exact p.1.2⟩
  left_inv c := by
    apply Subtype.ext
    conv_rhs => rw [← cons_head_tail c.1]
    simp
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, v⟩
    simp

private def splitAux {r : ℕ} {V E : Fin (r + 1) → Type} {n : ℕ} (c : ∀ i, V i ⊕ E i)
    (hc : edges c = n + 1) : (x : V 0 ⊕ E 0) → c 0 = x →
      Cubes r (fun i => V i.succ) (fun i => E i.succ) (n + 1) × V 0 ⊕
        Cubes r (fun i => V i.succ) (fun i => E i.succ) n × E 0
  | .inl v, h => Sum.inl (⟨fun i => c i.succ, by
      have h1 := edges_cons c; rw [h] at h1; simp at h1; omega⟩, v)
  | .inr e, h => Sum.inr (⟨fun i => c i.succ, by
      have h1 := edges_cons c; rw [h] at h1; simp at h1; omega⟩, e)

private def joinAux {r : ℕ} {V E : Fin (r + 1) → Type} {n : ℕ} :
    Cubes r (fun i => V i.succ) (fun i => E i.succ) (n + 1) × V 0 ⊕
        Cubes r (fun i => V i.succ) (fun i => E i.succ) n × E 0 → Cubes (r + 1) V E (n + 1)
  | .inl p => ⟨Fin.cons (α := fun i => V i ⊕ E i) (Sum.inl p.2) p.1.1, by
      rw [edges_cons_inl]; exact p.1.2⟩
  | .inr p => ⟨Fin.cons (α := fun i => V i ⊕ E i) (Sum.inr p.2) p.1.1, by
      rw [edges_cons_inr]; exact congrArg (· + 1) p.1.2⟩

private theorem join_split {r : ℕ} {V E : Fin (r + 1) → Type} {n : ℕ} (c : ∀ i, V i ⊕ E i)
    (hc : edges c = n + 1) (x : V 0 ⊕ E 0) (h : c 0 = x) :
    joinAux (splitAux c hc x h) = ⟨c, hc⟩ := by
  apply Subtype.ext
  cases x with
  | inl v =>
    show Fin.cons (α := fun i => V i ⊕ E i) (Sum.inl v) (fun i => c i.succ) = c
    rw [← h]; exact cons_head_tail c
  | inr e =>
    show Fin.cons (α := fun i => V i ⊕ E i) (Sum.inr e) (fun i => c i.succ) = c
    rw [← h]; exact cons_head_tail c

/-- Splitting off process `0`, `n + 1` passes: process `0` is at a state (and the others take
`n + 1` passes) or takes a pass (and the others take `n`). -/
def cubesSucc {r : ℕ} (V E : Fin (r + 1) → Type) (n : ℕ) :
    Cubes (r + 1) V E (n + 1) ≃
      Cubes r (fun i => V i.succ) (fun i => E i.succ) (n + 1) × V 0 ⊕
        Cubes r (fun i => V i.succ) (fun i => E i.succ) n × E 0 where
  toFun c := splitAux c.1 c.2 (c.1 0) rfl
  invFun := joinAux
  left_inv c := join_split c.1 c.2 (c.1 0) rfl
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, v⟩ | ⟨⟨c, hc⟩, e⟩
    · rfl
    · rfl

/-- The product of `r` pass graphs `(V i, E i, s i, t i)`. -/
def tensorN : (r : ℕ) → (V E : Fin r → Type) → (s t : ∀ i, E i → V i) → Precubical
  | 0, _, _, _, _ => point
  | r + 1, V, E, s, t =>
    tensorOne (tensorN r (fun i => V i.succ) (fun i => E i.succ) (fun i => s i.succ)
      (fun i => t i.succ)) (V 0) (E 0) (s 0) (t 0)

/-- The cubes of the point: one 0-cube, nothing above. -/
def cubesNil (V E : Fin 0 → Type) : (n : ℕ) → point.X n ≃ Cubes 0 V E n
  | 0 =>
    { toFun := fun _ => ⟨fun i => i.elim0, by simp [edges]⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun c => Subtype.ext (funext fun i => i.elim0) }
  | n + 1 =>
    { toFun := fun x => by cases n <;> exact Empty.elim x
      invFun := fun c => absurd c.2 (by simp [edges])
      left_inv := fun x => by cases n <;> exact Empty.elim x
      right_inv := fun c => absurd c.2 (by simp [edges]) }

/-- **P2 Def "Higher-Dimensional Automaton", the product 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r**: for every `r` and `n`,
the `n`-cubes of the product are the choices of a pass for `n` distinct processes and a state for
each of the others. -/
def tensorN_cubes : (r : ℕ) → (V E : Fin r → Type) → (s t : ∀ i, E i → V i) → (n : ℕ) →
    (tensorN r V E s t).X n ≃ Cubes r V E n
  | 0, V, E, _, _, n => cubesNil V E n
  | r + 1, V, E, s, t, 0 =>
    (Equiv.prodCongr (tensorN_cubes r _ _ (fun i => s i.succ) (fun i => t i.succ) 0)
      (Equiv.refl _)).trans (cubesZero V E).symm
  | r + 1, V, E, s, t, n + 1 =>
    (Equiv.sumCongr
      (Equiv.prodCongr (tensorN_cubes r _ _ (fun i => s i.succ) (fun i => t i.succ) (n + 1))
        (Equiv.refl _))
      (Equiv.prodCongr (tensorN_cubes r _ _ (fun i => s i.succ) (fun i => t i.succ) n)
        (Equiv.refl _))).trans (cubesSucc V E n).symm

/-- There are no `n`-cubes for `n > r`. -/
theorem tensorN_no_higher (r : ℕ) (V E : Fin r → Type) (s t : ∀ i, E i → V i) (n : ℕ)
    (hn : r < n) : IsEmpty ((tensorN r V E s t).X n) := by
  refine ⟨fun x => ?_⟩
  have h := ((tensorN_cubes r V E s t n) x).2
  have : edges ((tensorN_cubes r V E s t n) x).1 ≤ r := by
    unfold edges
    exact (card_filter_le _ _).trans (by simp)
  omega

end SRFormal.HDA
