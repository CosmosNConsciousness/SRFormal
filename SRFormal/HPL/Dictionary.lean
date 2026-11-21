/-
# The HPL dictionary (P2 Cor "Synthesis Lift = HPL Inclusion ι_int", Cor "Analysis Projection =
HPL Projection π_int; the BV Pushforward", Thm "Spectral Realization is the Geometric HPL")

The corollaries are identifications of names. They are recorded as definitions:
`ι_int := i_δ`, `π_int := p_δ`, `K_int := K_δ`, and the classical BV pushforward of an observable
`(p_int 𝓕)(a) := 𝓕(i_δ a)`.

The mathematical content of the theorem is the iteration statement: in the filtered setting with a
linear perturbation raising degree by one, the `n`-th pass of the chain is `i^{(n)}(a)`, it
contributes at filtration degree `n + 1`, and the passes converge to `ι_int(a)`, the HPL inclusion
(`SR_is_HPL`). Its geometric reading (Synthesis and Analysis as the cohesive traversal of the
hexagon) is not formalizable here.
-/
import SRFormal.HPL.PassChain

namespace SRFormal

open LinearMap Module

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : SDR dA dB}

namespace SDR.Perturbation

variable (P : S.Perturbation)

/-- **P2 Cor "Synthesis Lift = HPL Inclusion"**: `ι_int := i_δ`. -/
def iotaInt : B →ₗ[R] A := P.iδ
/-- **P2 Cor "Analysis Projection = HPL Projection"**: `π_int := p_δ`. -/
def piInt : A →ₗ[R] B := P.pδ
/-- The perturbed homotopy `K_int := K_δ`. -/
def Kint : A →ₗ[R] A := P.Kδ

/-- **The classical BV pushforward**: `(p_int 𝓕)(a) = 𝓕(i_δ a)`, the observable evaluated on the
synthesized state. -/
def pushforward {Y : Type*} (F : A → Y) : B → Y := fun a => F (P.iotaInt a)

theorem pushforward_apply {Y : Type*} (F : A → Y) (a : B) :
    P.pushforward F a = F (P.iδ a) := rfl

/-- `(ι_int, π_int, K_int)` is an SDR between the interacting complexes. -/
def interactingSDR : SDR (dA + P.δ) P.dBδ := P.perturbed

theorem interactingSDR_data :
    P.interactingSDR.i = P.iotaInt ∧ P.interactingSDR.p = P.piInt ∧
      P.interactingSDR.K = P.Kint := ⟨rfl, rfl, rfl⟩

end SDR.Perturbation

/-! ### The mathematical content of P2 Thm "Spectral Realization is the Geometric HPL" -/

section SRisHPL

variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}

/-- **The iteration statement of P2 Thm "Spectral Realization is the Geometric HPL".** For an SDR
on `κ`-adic sequence modules whose homotopy preserves the filtration and a linear perturbation
raising it by one:
1. the `n`-th pass of the chain is the `n`-th iterate `i^{(n)}(a)` of the linear recursion;
2. the `n`-th pass contributes at filtration degree `n + 1`;
3. the passes converge to `ι_int(a) = i_δ(a)`, the HPL inclusion, which is the unique fixed point
   of `T_a`;
4. so the pushforward of an observable is its value on the limit of the passes;
5. `(ι_int, π_int, K_int)` is an SDR between the interacting complexes. -/
theorem SR_is_HPL (S : SDR dA dB) (hK : RaisesBy S.K 0) (δ : (ℕ → V) →ₗ[R] (ℕ → V))
    (hδ : RaisesBy δ 1) (sq : (dA + δ) ∘ₗ (dA + δ) = 0) :
    let P := filteredPerturbation S hK δ hδ sq
    (∀ n a, PassChain.iLin S δ n a = PassChain.O S (fun x => δ x) a n) ∧
    (∀ n a, PassChain.O S (fun x => δ x) a (n + 1) - PassChain.O S (fun x => δ x) a n ∈
      Fil R V (n + 1)) ∧
    (∀ a n, P.iotaInt a - PassChain.O S (fun x => δ x) a n ∈ Fil R V n) ∧
    (∀ a, P.iotaInt a = PassChain.Olim S (fun x => δ x) a) ∧
    (∀ {Y : Type*} (F : (ℕ → V) → Y) a, P.pushforward F a = F (PassChain.Olim S (fun x => δ x) a)) ∧
    Nonempty (SDR (dA + δ) P.dBδ) := by
  intro P
  have hR := PassChain.raises1_of_linear δ hδ
  have hfix : ∀ a, P.iotaInt a = PassChain.Olim S (fun x => δ x) a := fun a =>
    PassChain.fixed_unique a hK hR _ _
      ((PassChain.iLin_tendsto_iδ S δ hK hδ sq a).1).symm (PassChain.Olim_fixed a hK hR)
  refine ⟨fun n a => PassChain.iLin_eq_O S δ a n, fun n a => PassChain.increment a hK hR n,
    fun a n => ?_, hfix, fun F a => by rw [SDR.Perturbation.pushforward, hfix], ⟨P.perturbed⟩⟩
  rw [hfix]
  exact PassChain.tendsto a hK hR n

end SRisHPL

end SRFormal
