/-
Step 1 (card 153): P1 Rem "The scope of the adjunction" (rem:no-strict-adjunction), its first claim.

P1: "On classes at a fixed test object, Synthesis is a section of Analysis and Analysis a retraction
of Synthesis (Theorem~\ref{thm:unit}), and the two are adjoint only where the kernel of Analysis
vanishes. A counit $\mathbb{S}_h\mathbb{A}\Rightarrow\mathrm{id}$ of maps into the set
$\pi_0\Being_\omega(X)$ is an identity, so it would force $\mathbb{S}_h\mathbb{A}=\mathrm{id}$, which
fails whenever $\ker\mathbb{A}\neq0$."

In Stage 6's abstract setting (card 54): the classes π₀Being(X) are the group `Be`, viewed as a
discrete category (a set), and `A`, `S_h` are Analysis and a Synthesis map.
* `counit_is_identity`: a counit S_h A ⇒ id, componentwise a morphism in the discrete category, is
  an equality: S_h A = id.
* `SA_id_iff`: S_h A = id ↔ ker A = 0.
* **`no_counit`**: when ker A ≠ 0 there is no counit S_h A ⇒ id.
The other half of the remark (no section h is a morphism, so S_h is not natural in X) is card 112.
-/
import SRFormal.Classes.Basic
import SRFormal.Classes.U1

namespace SRFormal.Classes.Hexagon

open CategoryTheory

variable {Be Bc F P L D : Type*} [AddCommGroup Be] [AddCommGroup Bc] [AddCommGroup F]
  [AddCommGroup P] [AddCommGroup L] [AddCommGroup D] {H : Hexagon Be Bc F P L D} {σ : H.Section}

/-- a counit `S_h 𝔸 ⇒ id` of maps into the set of classes: one morphism of the discrete category
per class -/
abbrev Counit (S : SynthesisMap σ) := ∀ O : Be, (Discrete.mk (S.S (H.A O)) ⟶ Discrete.mk O)

/-- a counit of maps into a set is an identity -/
theorem counit_is_identity (S : SynthesisMap σ) (η : Counit S) : ∀ O, S.S (H.A O) = O :=
  fun O => Discrete.eq_of_hom (η O)

/-- `S_h 𝔸 = id` exactly when the kernel of Analysis vanishes -/
theorem SA_id_iff (S : SynthesisMap σ) : (∀ O, S.S (H.A O) = O) ↔ H.A.ker = ⊥ := by
  constructor
  · intro h
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun O hO => ?_
    rw [AddMonoidHom.mem_ker] at hO
    have h0 := h O
    have h00 := h 0
    rw [map_zero] at h00
    rw [hO] at h0
    rw [← h0, h00]
  · intro h O
    have hinj : Function.Injective H.A := (injective_iff_map_eq_zero H.A).mpr fun x hx =>
      (AddSubgroup.eq_bot_iff_forall _).mp h x hx
    exact hinj (A_S σ S (H.A O))

/-- **P1 Rem no-strict-adjunction**: when `ker 𝔸 ≠ 0` there is no counit `S_h 𝔸 ⇒ id` -/
theorem no_counit (S : SynthesisMap σ) (hker : H.A.ker ≠ ⊥) : IsEmpty (Counit S) :=
  ⟨fun η => hker ((SA_id_iff S).mp (counit_is_identity S η))⟩

/-- non-vacuity: at the U(1) level over C_N (card 61) ker 𝔸 is all of π₀Being = U(1) ≠ 0, so there
is no counit there -/
theorem u1_no_counit (N : ℕ) [NeZero N] (S : SynthesisMap (u1Section N)) : IsEmpty (Counit S) := by
  refine no_counit S fun h => ?_
  have hne : (Additive.ofMul (Circle.exp Real.pi) : Additive Circle) ≠ 0 := by
    intro h0
    have h1 : Circle.exp Real.pi = 1 := congrArg Additive.toMul h0
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
    norm_num at h2
  exact hne ((AddSubgroup.eq_bot_iff_forall _).mp h _ (Subsingleton.elim _ _))

end SRFormal.Classes.Hexagon
