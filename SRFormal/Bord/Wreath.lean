/-
Copyright (c) 2026. All rights reserved.

# The hom-sets of `Bord^dir_1`: `End(x^{⊗n}) ≅ ℕ ≀ Sₙ` (P3 Prop bord-free, its proof)

P3 Prop "Freeness" (prop:bord-free), proof: "a general morphism is therefore a permutation of the
factors composed with a tuple of powers of f, which is exactly the description of the free
symmetric monoidal category on the stated data."

* `Wreath n := (Fin n → ℕ) × Perm (Fin n)`, the wreath product ℕ ≀ Sₙ, with the twisted
  multiplication `(a, σ) * (b, τ) = (b + a ∘ τ, σ * τ)`;
* `endWreath : End ⟨n⟩ ≃* Wreath n` and `endWreathPow : End (x^{⊗n}) ≃* Wreath n`;
* through the freeness of Stage 1 (`uniqueIso`, the comparison `Zfun x f ≅ 𝟭`): every
  endomorphism of `x^{⊗n}` is, up to the comparison isomorphism, `(f^{a₀} ⊗ ⋯ ⊗ f^{a_{n-1}}) ≫ P σ`
  for exactly one `(a, σ) ∈ ℕ ≀ Sₙ` (`end_decomp`, `end_decomp_unique`).
-/
import SRFormal.Free.Theorem4
import Mathlib.CategoryTheory.Conj

namespace SRFormal

open CategoryTheory MonoidalCategory Equiv BordDir FreeSym

/-! ## The wreath product `ℕ ≀ Sₙ` -/

/-- The wreath product `ℕ ≀ Sₙ`: a tuple of natural numbers and a permutation. -/
@[ext]
structure Wreath (n : ℕ) : Type where
  /-- the tuple of lengths -/
  len : Fin n → ℕ
  /-- the permutation -/
  perm : Perm (Fin n)

namespace Wreath

variable {n : ℕ}

/-- The twisted multiplication `(a, σ) * (b, τ) = (b + a ∘ τ, σ * τ)`: the permutation group acts
on the tuples by precomposition. -/
instance : Mul (Wreath n) := ⟨fun p q => ⟨q.len + p.len ∘ q.perm, p.perm * q.perm⟩⟩

instance : One (Wreath n) := ⟨⟨0, 1⟩⟩

@[simp] lemma mul_len (p q : Wreath n) : (p * q).len = q.len + p.len ∘ q.perm := rfl
@[simp] lemma mul_perm (p q : Wreath n) : (p * q).perm = p.perm * q.perm := rfl
@[simp] lemma one_len : (1 : Wreath n).len = 0 := rfl
@[simp] lemma one_perm : (1 : Wreath n).perm = 1 := rfl

instance : Monoid (Wreath n) where
  mul_assoc p q r := by
    ext i
    · simp only [mul_len, mul_perm, Pi.add_apply, Function.comp_apply, Perm.mul_apply]; omega
    · simp [mul_assoc]
  one_mul p := by ext i <;> simp
  mul_one p := by ext i <;> simp

/-- The tuples form a submonoid `ℕⁿ` (the "base" of the wreath product). -/
def ofLen : Multiplicative (Fin n → ℕ) →* Wreath n where
  toFun a := ⟨a.toAdd, 1⟩
  map_one' := rfl
  map_mul' a b := by ext i <;> simp [add_comm]

/-- The permutations form a submonoid `Sₙ`. -/
def ofPerm : Perm (Fin n) →* Wreath n where
  toFun σ := ⟨0, σ⟩
  map_one' := rfl
  map_mul' σ τ := by ext i <;> simp

/-- Every element is a tuple of lengths followed by a permutation. -/
lemma eq_ofLen_mul_ofPerm (p : Wreath n) :
    p = ofPerm p.perm * ofLen (Multiplicative.ofAdd p.len) := by
  ext i <;> simp [ofLen, ofPerm]

/-- The projection to `Sₙ` is a monoid homomorphism. -/
def toPerm : Wreath n →* Perm (Fin n) where
  toFun p := p.perm
  map_one' := rfl
  map_mul' _ _ := rfl

end Wreath

/-! ## `End(x^{⊗n}) ≅ ℕ ≀ Sₙ` -/

namespace BordDir

variable (n : ℕ)

/-- **P3 Prop bord-free, the hom-sets.** The endomorphism monoid of `⟨n⟩ = x^{⊗n}` is the wreath
product `ℕ ≀ Sₙ`: a morphism goes to its lengths and its bijection. -/
def endWreath : End (⟨n⟩ : BordDir) ≃* Wreath n where
  toFun φ := ⟨len φ.asHom, perm φ.asHom⟩
  invFun p := End.of (mk' p.perm p.len)
  left_inv φ := rfl
  right_inv p := rfl
  map_mul' φ ψ := by
    ext i
    · simp only [End.mul_asHom, len_comp, Wreath.mul_len, Pi.add_apply, Function.comp_apply]
    · rfl

@[simp] lemma endWreath_apply (φ : End (⟨n⟩ : BordDir)) :
    endWreath n φ = ⟨len φ.asHom, perm φ.asHom⟩ := rfl

/-- The same for the tensor power `x^{⊗n}` defined by `x^{⊗0} = 𝟙`, `x^{⊗(n+1)} = x^{⊗n} ⊗ x`. -/
def endWreathPow : End (xPow n) ≃* Wreath n :=
  (eqToIso (xPow_eq n)).conj.trans (endWreath n)

/-- At `n = 1` the wreath product is `ℕ`, and this is Theorem 1 (`endEquiv`): `f ↦ (1, id)`. -/
lemma endWreath_f : endWreath 1 (End.of f) = ⟨fun _ => 1, 1⟩ := rfl

end BordDir

/-! ## Through freeness: every endomorphism is a tuple of powers of `f` followed by a
permutation, uniquely -/

namespace FreeSym

variable (n : ℕ)

/-- The comparison isomorphism `x^{⊗n} ≅ ⟨n⟩` of Stage 1 (`psi`), for the identity functor:
the free extension `Zfun x f` of `(x, f)` is the identity functor up to this isomorphism. -/
noncomputable def cmp : T x n ≅ (⟨n⟩ : BordDir) := psi (𝟭 BordDir) n

/-- "Run each path, then permute": `(f^{a₀} ⊗ ⋯ ⊗ f^{a_{n-1}}) ≫ P σ`, built from the generators
`f` and the symmetry of `Bord^dir_1`. -/
def gen (a : Fin n → ℕ) (σ : Perm (Fin n)) : T x n ⟶ T x n := E f a ≫ P x n σ

lemma gen_eq_Zfun (a : Fin n → ℕ) (σ : Perm (Fin n)) :
    gen n a σ = (Zfun x f).map (mk' σ a : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) := by
  rw [Zfun_map, Pc_perm]; rfl

/-- Naturality of the comparison, from Stage 1's uniqueness theorem (`psi_natural`). -/
lemma Zfun_conj {A : ℕ} (φ : (⟨A⟩ : BordDir) ⟶ ⟨A⟩) :
    (Zfun x f).map φ ≫ (cmp A).hom = (cmp A).hom ≫ φ :=
  psi_natural (𝟭 BordDir) φ

/-- `gen` followed by the comparison. -/
lemma gen_cmp (a : Fin n → ℕ) (σ : Perm (Fin n)) :
    gen n a σ ≫ (cmp n).hom = (cmp n).hom ≫ mk' σ a := by
  rw [gen_eq_Zfun]; exact Zfun_conj _

/-- **Decomposition.** Every endomorphism of `x^{⊗n}` is, through the comparison isomorphism,
the tensor product of powers of `f` given by its lengths, followed by the permutation given by
its bijection. -/
theorem end_decomp (φ : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) :
    φ = (cmp n).inv ≫ gen n (len φ) (perm φ) ≫ (cmp n).hom := by
  rw [gen_cmp, mk'_perm_len]
  simp

/-- **Uniqueness of the decomposition**: the pair `(a, σ) ∈ ℕ ≀ Sₙ` is determined by the
morphism. -/
theorem end_decomp_unique (φ : (⟨n⟩ : BordDir) ⟶ ⟨n⟩) (a : Fin n → ℕ) (σ : Perm (Fin n))
    (h : φ = (cmp n).inv ≫ gen n a σ ≫ (cmp n).hom) : a = len φ ∧ σ = perm φ := by
  have h' : φ = mk' σ a := by
    rw [h, gen_cmp]; simp
  subst h'
  exact ⟨rfl, rfl⟩

/-- The decomposition is the wreath-product isomorphism: `(a, σ) ↦ (cmp)⁻¹ ≫ gen a σ ≫ cmp`. -/
theorem endWreath_symm_eq (p : Wreath n) :
    ((endWreath n).symm p).asHom = (cmp n).inv ≫ gen n p.len p.perm ≫ (cmp n).hom := by
  have := end_decomp n ((endWreath n).symm p).asHom
  exact this

end FreeSym

end SRFormal
