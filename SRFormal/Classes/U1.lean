/-
# The U(1) instance at X = C_N (P1 Rem "The choice of section, and the flat holonomy")

At `X = C_N` on the `U(1)` level: `π₀Becoming(C_N) = H²(S¹; ℤ) = 0`, the curvature corners vanish,
`h = 0` and `ε ≡ 0`. The gauge-fixed sector is all of
`π₀Being(C_N) = J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ) ≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1)`.

Here `L = ℋ¹ ⊗ 𝔲(1) ≅ ℝ` (Stage 3, eq. At), `Be = U(1)` (`Additive Circle`), `j = Hol`
(`holHom N`, card 27), and the other groups are `0`. The kernel of `j` is the lattice of winding
sectors `ℤ` (the large gauge exact sequence, card 27), and `Be ≅ ℝ/(2π/N)ℤ` is
`harmonicQuotientEquiv` (card 28).
-/
import SRFormal.Classes.Basic
import SRFormal.U1.Gauge

namespace SRFormal.Classes

open SRFormal.U1

variable (N : ℕ) [NeZero N]

/-- The class-level hexagon at `X = C_N` on the `U(1)` level. -/
noncomputable def u1Hexagon : Hexagon (Additive Circle) PUnit PUnit PUnit ℝ PUnit where
  θ := 0
  A := 0
  q := 0
  ch := 0
  j := holHom N
  d := 0
  exact_left O := by
    simp only [AddMonoidHom.zero_apply, and_self, true_iff]
    exact holHom_surjective O
  square _ := rfl
  exact_right _ _ _ := ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  ker_q f := by simp

/-- The section `h = 0`. -/
def u1Section : (u1Hexagon N).Section := ⟨0, fun _ => Subsingleton.elim _ _, rfl⟩

/-- `π₀Becoming(C_N) = 0`. -/
theorem u1_Bc_trivial (p : PUnit) : p = 0 := Subsingleton.elim _ _

/-- `ε ≡ 0`. -/
theorem u1_residual_zero (O : Additive Circle) : Hexagon.residual (u1Section N) O = 0 :=
  Subsingleton.elim _ _

/-- The gauge-fixed sector is all of `π₀Being(C_N)`. -/
theorem u1_GF_univ : Hexagon.GF (u1Section N) = Set.univ :=
  Set.eq_univ_of_forall fun O => u1_residual_zero N O

/-- `π₀Being(C_N) = J(C_N)`: every class is flat holonomy. -/
theorem u1_J_top : (u1Hexagon N).J = ⊤ :=
  eq_top_iff.mpr fun O _ => holHom_surjective O

/-- `J(C_N) = (ℋ¹ ⊗ 𝔲(1))/ℤ`: the kernel of `j = Hol` is the lattice `ℤ` of winding sectors. -/
theorem u1_ker_j : (u1Hexagon N).j.ker = (sectorHom N).range :=
  (large_gauge_exact (N := N)).2.1.symm

/-- `J(C_N) ≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1)` (card 28). -/
noncomputable def u1_J_equiv : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi / N) ≃+ Additive Circle :=
  harmonicQuotientEquiv N

/-- `S_h(0)` is the trivial connection, holonomy `1`. -/
theorem u1_S_zero (S : Hexagon.SynthesisMap (u1Section N)) :
    Additive.toMul (S.S 0) = 1 := by
  rw [S.S0]; rfl

end SRFormal.Classes
