# Card 8 — The dagger: it exists, and every dagger fixes the causal step

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3, Corollary 5.5(iv) (`cor:no-inverse`).

**Lean file:** `SRFormal/Bord/Dagger.lean`

## Statement (plain language, as in the brief)

(a) Bord^dir_1 carries a dagger structure: an identity-on-objects, contravariant, involutive
functor. It has f† = f and σ† = σ⁻¹.
(b) Uniqueness: every dagger structure sends f to f. On End(x) this is because f† = f^k for some
k and f†† = f, which forces k·k = 1, so k = 1. The proof extends to all of Bord^dir_1.

## Lean statements

```lean
structure DaggerStructure (C) [Category C] where
  dag     : (A ⟶ B) → (B ⟶ A)
  dag_id  : dag (𝟙 A) = 𝟙 A
  dag_comp: dag (φ ≫ ψ) = dag ψ ≫ dag φ
  dag_dag : dag (dag φ) = φ

-- (a) existence: (σ, k)† = (σ⁻¹, k ∘ σ⁻¹)
def BordDir.dagger : DaggerStructure BordDir
theorem dagger_f : dagger.dag f = f
theorem dagger_perm (σ : Fin A.n ≃ Fin B.n) :     -- σ† is the inverse of σ (lengths 0)
    dagger.dag (mk' σ 0) ≫ mk' σ 0 = 𝟙 B ∧ mk' σ 0 ≫ dagger.dag (mk' σ 0) = 𝟙 A
theorem dagger_tensor (φ ψ) : dagger.dag (φ ⊗ₘ ψ) = dagger.dag φ ⊗ₘ dagger.dag ψ
theorem dagger_braiding (A B) : dagger.dag (β_ A B).hom = (β_ A B).inv

-- (b) uniqueness
theorem endDagger_f (D : End x → End x) (hmul : ∀ a b, D (a * b) = D b * D a)
    (hone : D 1 = 1) (hinv : ∀ a, D (D a) = a) : D (End.of f) = End.of f
theorem DaggerStructure.dag_f (Dg : DaggerStructure BordDir) : Dg.dag f = f
theorem DaggerStructure.dag_f_pow (Dg : DaggerStructure BordDir) (n : ℕ) :
    Dg.dag (End.of f ^ n).asHom = (End.of f ^ n).asHom
```

## Why this is the precise form of "no orientation-reversing dagger"

The paper says Bord^dir_1 is not closed under orientation reversal: reversal would send the
causal step f to "the interval traversed from its future boundary to its past boundary", and
no such morphism exists. In the combinatorial category, a morphism is only its bijection and
its lengths. So "reversing" a morphism can only mean a contravariant, involutive,
identity-on-objects operation, which is a dagger. Such operations do exist (part (a)).

The geometric content survives as a rigidity statement (part (b)). **Every** dagger on
Bord^dir_1 sends f to f, and hence each path fⁿ to itself. The only endomorphisms of x are the
paths fᵏ, all running from past to future, and an involution can only permute them trivially.
So no dagger can turn the causal step into a step running backwards. Every dagger fixes each
causal step.

## Differences from the paper

1. **Stated geometrically in the paper; the Lean states its combinatorial content.** Cor 5.5(iv)
   says that Bord^dir_1 is not closed under the orientation reversal of bordisms, which is true:
   reversal would send f to the interval traversed from future to past. The Lean states the
   combinatorial content of this: every dagger fixes f (and each fⁿ), so no dagger reverses f.
   A dagger does exist (part (a)), but it cannot reverse the causal step (part (b)).
2. **"Dagger structure" is defined in this project.** Mathlib v4.36.0 has no dagger categories.
   `DaggerStructure` is the bare notion above. Part (a) also proves that `dagger` respects ⊗
   and makes the symmetry unitary (β† = β⁻¹), as a symmetric monoidal dagger would. Unitarity of
   the associators and unitors is not stated separately.
3. **Uniqueness covers f, not the whole dagger.** Part (b) shows every dagger fixes f and every
   fⁿ, on all of Bord^dir_1. It does **not** claim that the dagger of part (a) is the only dagger
   on all of Bord^dir_1, since its values on permutations are not pinned down by this argument.
   On End(x) it is unique, because End(x) consists of the fⁿ.
4. **Not formalized:** the O(2)-dagger of Mueller [Def 3.7, Thm 4.2]. It concerns the source
   category of another construction and was not part of the brief.

**Sign-off:** ☒ approved — 2026-11-21
