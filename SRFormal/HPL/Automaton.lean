/-
# The pass chain as the automaton out of Bord^dir_1 (P2 Cor "Causal time is the valuation",
P3 Cor 5.6, card 5)

`T_a` is affine, not linear, so the automaton lives in the cartesian monoidal category of types
(Stage 1's freeness, Theorem 4, holds in any symmetric monoidal category). By Theorem 4 the pair
`(A⟦κ⟧, T_a)` extends to a strong symmetric monoidal functor `Z : Bord^dir_1 ⥤ Type` with
`Z(x) ≅ A⟦κ⟧` and `Z(f) = T_a`. By Theorem 5 (card 5), `Z(fⁿ) = T_aⁿ`, so the `n`-th stage of the
chain is `Z(fⁿ)` applied to `O₀`: `O_n = T_aⁿ(O₀)`.
-/
import SRFormal.HPL.PassChain
import SRFormal.Free.Theorem4

namespace SRFormal

open CategoryTheory MonoidalCategory BordDir

variable {R : Type*} [CommRing R]
variable {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {dA : (ℕ → V) →ₗ[R] (ℕ → V)} {dB : (ℕ → W) →ₗ[R] (ℕ → W)}

namespace PassChain

variable (S : SDR dA dB) (δ : (ℕ → V) → (ℕ → V)) (a : ℕ → W)

/-- The pass operator as an endomorphism in the category of types. -/
def Tmor : (ℕ → V) ⟶ (ℕ → V) := TypeCat.ofHom (T S δ a)

/-- **The automaton** `Z : Bord^dir_1 ⥤ Type`, the extension of `(A⟦κ⟧, T_a)` given by
Theorem 4. -/
noncomputable def automaton : BordDir ⥤ Type := FreeSym.Zfun (ℕ → V) (Tmor S δ a)

noncomputable instance : (automaton S δ a).Braided := FreeSym.braided _ _

/-- `Z(x) ≅ A⟦κ⟧` carries `Z(f)` to `T_a`. -/
theorem automaton_f :
    (automaton S δ a).map f ≫ (λ_ (ℕ → V)).hom = (λ_ (ℕ → V)).hom ≫ Tmor S δ a := by
  show (FreeSym.Zfun (ℕ → V) (Tmor S δ a)).map f ≫ _ = _
  rw [FreeSym.Zfun_map_f]; exact leftUnitor_naturality _

theorem End_pow_apply {X : Type} (g : X ⟶ X) (n : ℕ) (z : X) :
    (End.of g ^ n).asHom z = g^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, types_comp_apply, Function.iterate_succ_apply, ← ih]

/-- **`Z(fⁿ) = T_aⁿ`**: under `Z(x) ≅ A⟦κ⟧`, the `n`-fold step acts as `T_aⁿ`. -/
theorem automaton_f_pow (n : ℕ) (z : (automaton S δ a).obj x) :
    (λ_ (ℕ → V)).hom ((automaton S δ a).map (End.of f ^ n).asHom z) =
      (T S δ a)^[n] ((λ_ (ℕ → V)).hom z) := by
  rw [map_f_pow, End_pow_apply]
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1

/-- **`O_n = Z(fⁿ)(O₀)`**: the chain is the automaton run on the initial state. -/
theorem O_eq_automaton (n : ℕ) (z : (automaton S δ a).obj x)
    (hz : (λ_ (ℕ → V)).hom z = O S δ a 0) :
    (λ_ (ℕ → V)).hom ((automaton S δ a).map (End.of f ^ n).asHom z) = O S δ a n := by
  rw [automaton_f_pow, hz]; rfl

end PassChain

end SRFormal
