/-
Step 1 (card 152): two claims of P2 §4 remarks on the HDA.

* P2 Rem "Physical Interpretation of the Cubes": "The boundary of the square consists of two causal
  paths from its initial to its final vertex, and $\partial_\square(x)$ records their formal
  difference as chains; it is non-zero whenever the four edges are distinct." — `bdGen_two_ne_zero`
  (it suffices that one edge differs from the other three).
* P2 Rem carrier-grading: "Consequently $C^{2}(\HDA)$ is in general non-zero even though the
  curvature $\theta_{\hat{\mathbb{E}}_\omega}$ evaluated on a one-dimensional worldline vanishes" —
  `C2_nontrivial` for the product of two pass graphs, and `C2_worldline_trivial` for C_N.
-/
import SRFormal.HDA.Precubical

namespace SRFormal.HDA

open Precubical

/-- **P2 Rem (Physical Interpretation of the Cubes)**: `∂_□ x ≠ 0` for a square whose edge
`∂¹₁ x` differs from its other three edges -/
theorem bdGen_two_ne_zero (P : Precubical) (x : P.X 2)
    (h1 : P.face 1 0 true x ≠ P.face 1 0 false x) (h2 : P.face 1 0 true x ≠ P.face 1 1 true x)
    (h3 : P.face 1 0 true x ≠ P.face 1 1 false x) : P.bdGen 1 x ≠ 0 := by
  intro h
  have := congrArg (fun c : P.C 1 => c (P.face 1 0 true x)) h
  simp [bdGen, Fin.sum_univ_two, h1.symm, h2.symm, h3.symm] at this

/-- the four distinct edges form of the remark -/
theorem bdGen_two_ne_zero_of_distinct (P : Precubical) (x : P.X 2)
    (h : [P.face 1 0 true x, P.face 1 0 false x, P.face 1 1 true x, P.face 1 1 false x].Nodup) :
    P.bdGen 1 x ≠ 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact bdGen_two_ne_zero P x h.1.1 h.1.2.1 h.1.2.2

/-- the HDA of two concurrent processes, each a pass graph `C_N` -/
def twoProc (N M : ℕ) [NeZero N] [NeZero M] : Precubical :=
  tensor2 (Fin N) (Fin N) id (· + 1) (Fin M) (Fin M) id (· + 1)

/-- its square of the two first passes -/
def twoProcSq (N M : ℕ) [NeZero N] [NeZero M] : (twoProc N M).X 2 :=
  Sum.inr (Sum.inr ((), 0), 0)

/-- **P2 Rem carrier-grading**: `C²(HDA)` is non-zero for two concurrent processes … -/
theorem C2_nontrivial (N M : ℕ) [NeZero N] [NeZero M] (K : Type*) [Nontrivial K] :
    Nontrivial ((twoProc N M).X 2 → K) := by
  have : Nonempty ((twoProc N M).X 2) := ⟨twoProcSq N M⟩
  infer_instance

/-- … while on a one-dimensional worldline `C_N` every 2-cochain vanishes -/
theorem C2_worldline_trivial (N : ℕ) [NeZero N] (K : Type*) : Subsingleton ((cycle N).X 2 → K) := by
  have := cycle_no_higher N 0
  infer_instance

end SRFormal.HDA
