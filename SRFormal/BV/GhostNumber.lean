/-
Step 1 (card 139, ghost-number part): the ghost-number grading on P2's odd BV model.

Card 139 proved P2 Prop "Q_BV is Hamiltonian" with parity only, "no ghost-number grading"
(PaperMap). Here: the ghost-number derivation `N` (A ↦ 0, c ↦ +1, A‡ ↦ −1, c‡ ↦ −2) is an even
superderivation, and **the BV differential raises ghost number by one**: `[N, s] = s` on all of 𝒪,
for every symmetric `M` (P2's `M = 0` included).
-/
import SRFormal.BV.AbelianMaster
import SRFormal.Atiyah.BRST

set_option linter.unusedSectionVars false

namespace SRFormal.BV

open SRFormal.Super MvPolynomial

variable {E G : Type*} [DecidableEq E] [DecidableEq G] [Fintype E] [Fintype G]

/-- the ghost-number derivation: `−2 c‡ ∂/∂c‡ − A‡ ∂/∂A‡ + c ∂/∂c` -/
noncomputable def Ngh : OB E G →ₗ[ℚ] OB E G :=
  vf (K := G) (fun g => fc' g) (fun g => (-2 : ℚ) • (pderiv (Sum.inr g)).toLinearMap)
    (Sum.elim (fun e => -fA' e) (fun g => fc g))

theorem Ngh_derP (g : G) :
    IsDerP ((-2 : ℚ) • (pderiv (Sum.inr g) : Derivation ℚ (MvPolynomial (E ⊕ G) ℚ) _).toLinearMap) :=
  ⟨fun p q => by
    change ((-2 : ℚ) • pderiv (Sum.inr g)) (p * q) = ((-2 : ℚ) • pderiv (Sum.inr g)) p * q +
      p * ((-2 : ℚ) • pderiv (Sum.inr g)) q
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring⟩

theorem Ngh_even : IsEvenDer (Ngh (E := E) (G := G)) :=
  vf_even Ngh_derP (fun _ => scal_mem _) (by
    rintro (e | g)
    · exact Submodule.neg_mem _ (fA'_mem e)
    · exact fc_mem g)

theorem Ngh_θ (i : E ⊕ G) :
    Ngh (θ (E ⊕ G) (MvPolynomial (E ⊕ G) ℚ) i) = Sum.elim (fun e => -fA' e) (fun g => fc g) i := by
  rw [Ngh, vf_θ _ Ngh_derP]

theorem Ngh_fA (e : E) : Ngh (fA (G := G) e) = 0 := by
  rw [Ngh, fA, vf_scal]; simp [pderiv_X, scal]

theorem Ngh_fc' (g : G) : Ngh (fc' (E := E) g) = (-2 : ℚ) • fc' g := by
  rw [Ngh, fc', vf_scal, Finset.sum_eq_single g
    (fun b _ hb => by simp [pderiv_X, Ne.symm hb, scal]) (by simp)]
  change fc' g * scal ((-2 : ℚ) • pderiv (Sum.inr g) (X (Sum.inr g))) = (-2 : ℚ) • fc' g
  rw [pderiv_X, Pi.single_eq_same, fc', ← scal_mul, mul_smul_comm, mul_one, scal,
    TensorProduct.tmul_smul]
  rfl

theorem Ngh_fA' (e : E) : Ngh (fA' (G := G) e) = -fA' e := by rw [fA', Ngh_θ]; rfl
theorem Ngh_fc (g : G) : Ngh (fc (E := E) g) = fc g := by rw [fc, Ngh_θ]; rfl

variable (D : Matrix E G ℚ) (M : Matrix E E ℚ)

/-- **the BV differential has ghost number one**: `[N, s] = s` -/
theorem Ngh_sBV (hM : M.IsSymm) : Ngh ∘ₗ sBV D M - sBV D M ∘ₗ Ngh = sBV D M := by
  have hs : IsOddDer (sBV D M) := ham_odd CP εP (Squad_mem D M)
  refine SDer_ext (Atiyah.comm_isSDer Ngh_even hs) hs.toIsSDer (Set.range X) adjoin_range_X
    (fun i => ?_) (fun t ht => ?_)
  · rcases i with e | g
    · change Ngh (sBV D M (fA' e)) - sBV D M (Ngh (fA' e)) = sBV D M (fA' e)
      rw [s_A' D M hM, Ngh_fA', map_neg, map_sum]
      simp [Ngh_fA, s_A' D M hM]
    · change Ngh (sBV D M (fc g)) - sBV D M (Ngh (fc g)) = sBV D M (fc g)
      rw [s_c, Ngh_fc, s_c, map_zero, sub_zero]
  · obtain ⟨v, rfl⟩ := ht
    rcases v with e | g
    · change Ngh (sBV D M (fA e)) - sBV D M (Ngh (fA e)) = sBV D M (fA e)
      rw [s_A, Ngh_fA, map_zero, sub_zero, map_sum]
      simp [Ngh_fc]
    · change Ngh (sBV D M (fc' g)) - sBV D M (Ngh (fc' g)) = sBV D M (fc' g)
      rw [s_c', Ngh_fc', map_smul, s_c', map_sum]
      simp only [map_smul, Ngh_fA', smul_neg, Finset.sum_neg_distrib]
      module

/-- at P2's `S_BV` (`M = 0`) -/
theorem Ngh_sBV_P2 : Ngh ∘ₗ sBV D 0 - sBV D 0 ∘ₗ Ngh = sBV D 0 :=
  Ngh_sBV D 0 Matrix.isSymm_zero

end SRFormal.BV
