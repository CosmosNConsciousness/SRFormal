/-
Stage 21, M5 (card 141): BV master actions linear in the antifields.

Pairs `α ⊕ β`: on `α` (field `A`, antifield `A‡`) = (`x (inl a)`, `θ (inl a)`), on `β` (antifield `c‡`,
ghost `c`) = (`x (inr b)`, `θ (inr b)`), with P2's signs `εP`. For odd field functions `V a` and even
field functions `W b` (no antifield dependence), let
  `S = Σ_a A‡_a V_a − Σ_b c‡_b W_b`,   `𝒱 = Σ_a V_a ∂/∂A_a + Σ_b W_b ∂/∂c_b`.
Then `(S, −) = 𝒱` on field functions, and
  `(S, S) = −2 (Σ_a A‡_a 𝒱(V_a) + Σ_b c‡_b 𝒱(W_b))`,
so the master equation is exactly `𝒱² = 0` on the field generators (`𝒱 A = V`, `𝒱 c = W`): the
L∞-relations of the brackets that `V`, `W` encode (P2's `D² = 0`, dually).
-/
import SRFormal.BV.AbelianMaster

namespace SRFormal.BV

open SRFormal.Super

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {P : Type*} [CommRing P] [Algebra ℚ P] (C : EvenCoords (α ⊕ β) P)

/-- field functions: no dependence on the antifields `A‡`, `c‡` -/
def FF (F : 𝒪 (α ⊕ β) P) : Prop :=
  (∀ a, dθ P (Sum.inl a) F = 0) ∧ (∀ b, Dx C (Sum.inr b) F = 0)

/-- the master action linear in antifields -/
noncomputable def Slin (V : α → 𝒪 (α ⊕ β) P) (W : β → 𝒪 (α ⊕ β) P) : 𝒪 (α ⊕ β) P :=
  ∑ a, θ _ P (Sum.inl a) * V a - ∑ b, scal (C.x (Sum.inr b)) * W b

/-- the vector field `𝒱` on fields -/
noncomputable def fvf (V : α → 𝒪 (α ⊕ β) P) (W : β → 𝒪 (α ⊕ β) P) :
    𝒪 (α ⊕ β) P →ₗ[ℚ] 𝒪 (α ⊕ β) P :=
  vf (Sum.elim V 0) C.u (Sum.elim 0 W)

variable {C} {V : α → 𝒪 (α ⊕ β) P} {W : β → 𝒪 (α ⊕ β) P}

theorem fvf_apply (F : 𝒪 (α ⊕ β) P) :
    fvf C V W F = ∑ a, V a * Dx C (Sum.inl a) F + ∑ b, W b * dθ P (Sum.inr b) F := by
  rw [fvf, vf_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

variable (hV1 : ∀ a, V a ∈ Opar 1) (hW0 : ∀ b, W b ∈ Opar 0)
variable (hVf : ∀ a, FF C (V a)) (hWf : ∀ b, FF C (W b))

include hV1 hW0 in
theorem Slin_mem : Slin C V W ∈ Opar 0 := by
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ => ?_)
    (Submodule.sum_mem _ fun b _ => ?_)
  · have := mul_mem_Opar (θ_mem (P := P) (Sum.inl a : α ⊕ β)) (hV1 a)
    rwa [show (1 + 1 : ZMod 2) = 0 from rfl] at this
  · simpa using mul_mem_Opar (scal_mem (I := α ⊕ β) (C.x (Sum.inr b))) (hW0 b)

include hVf hWf in
theorem dθ_inl_Slin (a₀ : α) : dθ P (Sum.inl a₀) (Slin C V W) = V a₀ := by
  simp only [Slin, map_sub, map_sum, dθ_mul_odd _ (θ_mem _), dθ_mul_even _ (scal_mem _), dθ_θ,
    dθ_scal, (hVf _).1, (hWf _).1, mul_zero, sub_zero, zero_mul, add_zero, Finset.sum_const_zero,
    Sum.inl.injEq, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

include hVf hWf in
theorem Dx_inr_Slin (b₀ : β) : Dx C (Sum.inr b₀) (Slin C V W) = -W b₀ := by
  simp only [Slin, map_sub, map_sum, dx_mul (C.der _), dx_θ (C.der _), Dx_scal_x, (hVf _).2,
    (hWf _).2, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, zero_sub, Sum.inr.injEq,
    ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem dθ_inr_Slin (b₀ : β) : dθ P (Sum.inr b₀) (Slin C V W) =
    -∑ a, θ _ P (Sum.inl a) * dθ P (Sum.inr b₀) (V a) -
      ∑ b, scal (C.x (Sum.inr b)) * dθ P (Sum.inr b₀) (W b) := by
  simp only [Slin, map_sub, map_sum, dθ_mul_odd _ (θ_mem _), dθ_mul_even _ (scal_mem _), dθ_θ,
    dθ_scal, zero_mul, zero_add, reduceCtorEq, ↓reduceIte, zero_sub, Finset.sum_neg_distrib]

theorem Dx_inl_Slin (a₀ : α) : Dx C (Sum.inl a₀) (Slin C V W) =
    ∑ a, θ _ P (Sum.inl a) * Dx C (Sum.inl a₀) (V a) -
      ∑ b, scal (C.x (Sum.inr b)) * Dx C (Sum.inl a₀) (W b) := by
  simp only [Slin, map_sub, map_sum, dx_mul (C.der _), dx_θ (C.der _), Dx_scal_x, zero_mul,
    zero_add, reduceCtorEq, ↓reduceIte]

include hVf hWf in
/-- **`(S, −) = 𝒱` on field functions** -/
theorem ham_Slin_field {F : 𝒪 (α ⊕ β) P} (hF : FF C F) :
    ham C εP 1 (Slin C V W) F = fvf C V W F := by
  rw [ham_apply, fvf_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [εP, Sum.elim_inl, Sum.elim_inr, one_mul, one_smul, dθ_inl_Slin hVf hWf,
    Dx_inr_Slin hVf hWf, hF.1, hF.2, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    smul_neg, neg_neg, neg_one_smul]

include hV1 hW0 hVf hWf in
/-- **the self-bracket of a master action linear in antifields** -/
theorem selfBr_Slin : br C εP 1 (Slin C V W) (Slin C V W) =
    (-2 : ℚ) • (∑ a, θ _ P (Sum.inl a) * fvf C V W (V a) +
      ∑ b, scal (C.x (Sum.inr b)) * fvf C V W (W b)) := by
  rw [br_self C εP (Slin_mem hV1 hW0), Fintype.sum_sum_type]
  simp only [εP, Sum.elim_inl, Sum.elim_inr, one_smul, neg_one_smul, dθ_inl_Slin hVf hWf,
    Dx_inr_Slin hVf hWf, dθ_inr_Slin, Dx_inl_Slin, fvf_apply]
  -- commutation facts
  have c1 : ∀ a a', θ _ P (Sum.inl a') * Dx C (Sum.inl a) (V a') * V a =
      -(θ _ P (Sum.inl a') * (V a * Dx C (Sum.inl a) (V a'))) := fun a a' => by
    rw [mul_assoc, Oodd_anticomm (dx_mem (hV1 a')) (hV1 a), mul_neg]
  have c2 : ∀ a b', scal (C.x (Sum.inr b')) * Dx C (Sum.inl a) (W b') * V a =
      scal (C.x (Sum.inr b')) * (V a * Dx C (Sum.inl a) (W b')) := fun a b' => by
    rw [mul_assoc, Oeven_comm (dx_mem (hW0 b')) (V a)]
  have c3 : ∀ b a', W b * (θ _ P (Sum.inl a') * dθ P (Sum.inr b) (V a')) =
      θ _ P (Sum.inl a') * (W b * dθ P (Sum.inr b) (V a')) := fun b a' => by
    rw [← mul_assoc, Oeven_comm (hW0 b), mul_assoc]
  have c4 : ∀ b b', W b * (scal (C.x (Sum.inr b')) * dθ P (Sum.inr b) (W b')) =
      scal (C.x (Sum.inr b')) * (W b * dθ P (Sum.inr b) (W b')) := fun b b' => by
    rw [← mul_assoc, Oeven_comm (hW0 b), mul_assoc]
  simp only [Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub, neg_mul, mul_neg, c1, c2, c3, c4,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, neg_neg,
    sub_neg_eq_add]
  rw [Finset.sum_comm (s := Finset.univ (α := β)) (t := Finset.univ (α := α))]
  have e1 : ∑ a, ∑ a', θ _ P (Sum.inl a') * (V a * Dx C (Sum.inl a) (V a')) =
      ∑ a', ∑ a, θ _ P (Sum.inl a') * (V a * Dx C (Sum.inl a) (V a')) := Finset.sum_comm
  have e2 : ∑ a, ∑ b', scal (C.x (Sum.inr b')) * (V a * Dx C (Sum.inl a) (W b')) =
      ∑ b', ∑ a, scal (C.x (Sum.inr b')) * (V a * Dx C (Sum.inl a) (W b')) := Finset.sum_comm
  have e4 : ∑ b, ∑ b', scal (C.x (Sum.inr b')) * (W b * dθ P (Sum.inr b) (W b')) =
      ∑ b', ∑ b, scal (C.x (Sum.inr b')) * (W b * dθ P (Sum.inr b) (W b')) := Finset.sum_comm
  rw [e1, e2, e4]
  module

end SRFormal.BV
