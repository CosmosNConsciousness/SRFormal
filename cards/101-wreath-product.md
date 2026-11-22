# Card 101 — The hom-sets of Bord^dir_1: End(x^{⊗n}) ≅ ℕ ≀ Sₙ

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P3 Prop "Freeness" (prop:bord-free), proof: "By Proposition no-caps-cups(i)
every connected bordism x → x is f^k for a unique k, and every object is a finite disjoint union of
copies of x; a general morphism is therefore a permutation of the factors composed with a tuple of
powers of f, which is exactly the description of the free symmetric monoidal category on the
stated data." Stage 11 brief, item 1. Upgrades card 0, item 5.

**Lean file:** `SRFormal/Bord/Wreath.lean`

## Paper statement (plain language)

An endomorphism of x^{⊗n} is a permutation of the n points together with a power of f on each
of them. As a monoid, End(x^{⊗n}) is the wreath product ℕ ≀ Sₙ.

## Lean statements

```lean
structure Wreath (n : ℕ) where len : Fin n → ℕ; perm : Perm (Fin n)     -- ℕ ≀ Sₙ
instance : Mul (Wreath n)        -- (a, σ) * (b, τ) = (b + a ∘ τ, σ * τ)
instance : Monoid (Wreath n)
def Wreath.ofLen : Multiplicative (Fin n → ℕ) →* Wreath n             -- the base ℕⁿ
def Wreath.ofPerm : Perm (Fin n) →* Wreath n                           -- Sₙ
lemma Wreath.eq_ofLen_mul_ofPerm (p) : p = ofPerm p.perm * ofLen (ofAdd p.len)
def Wreath.toPerm : Wreath n →* Perm (Fin n)
def BordDir.endWreath : End (⟨n⟩ : BordDir) ≃* Wreath n                -- φ ↦ (len φ, perm φ)
def BordDir.endWreathPow : End (xPow n) ≃* Wreath n                    -- End(x^{⊗n}) ≅ ℕ ≀ Sₙ
lemma BordDir.endWreath_f : endWreath 1 (End.of f) = ⟨fun _ => 1, 1⟩
-- through freeness (Stage 1, `psi`, `Zfun`):
def FreeSym.cmp (n) : T x n ≅ ⟨n⟩                                      -- x ⊗ ⋯ ⊗ x ≅ ⟨n⟩
def FreeSym.gen (n) (a) (σ) : T x n ⟶ T x n := E f a ≫ P x n σ        -- (f^{a₀} ⊗ ⋯ ⊗ f^{a_{n-1}}) ≫ P σ
theorem FreeSym.end_decomp (φ) : φ = (cmp n).inv ≫ gen n (len φ) (perm φ) ≫ (cmp n).hom
theorem FreeSym.end_decomp_unique (φ a σ) (h : φ = (cmp n).inv ≫ gen n a σ ≫ (cmp n).hom) :
    a = len φ ∧ σ = perm φ
theorem FreeSym.endWreath_symm_eq (p) :
    ((endWreath n).symm p).asHom = (cmp n).inv ≫ gen n p.len p.perm ≫ (cmp n).hom
```

## Library results used

Mathlib's `CategoryTheory.End` (its monoid structure, `End.mul_asHom`), `Iso.conj`,
`Equiv.Perm`. From Stage 1: `psi_natural` (the comparison of a strong braided functor with its
free extension, card 4), `Zfun_map`, `E`, `P`, `Pc_perm`.

## Differences from the paper

1. **As stated, with the convention made explicit.** The paper gives the description ("a
   permutation of the factors composed with a tuple of powers of f") but does not name the
   monoid. The name ℕ ≀ Sₙ is the Stage 1 brief's (card 0, item 5). Composition in Mathlib's
   `End` is `φ * ψ = ψ ≫ φ`. With that convention the matching law is (a, σ) * (b, τ) =
   (b + a ∘ τ, σ * τ), the semidirect product ℕⁿ ⋊ Sₙ with Sₙ acting by precomposition.
2. **Two forms.** `endWreath` reads the pair off the skeletal morphism. `end_decomp` and
   `end_decomp_unique` give the paper's form through freeness. The free extension `Zfun x f` of
   (x, f) is the identity functor up to Stage 1's comparison isomorphism `cmp` (`psi` for 𝟭). So
   every endomorphism is the tensor product of powers of f, followed by a permutation of the
   factors, for exactly one (a, σ).
3. **ℕ ≀ Sₙ is defined here.** Mathlib has semidirect products of groups but not this monoid.
   ℕ is a monoid, not a group, so `Wreath n` is defined directly with its monoid laws.

**Sign-off:** ☐ approved ☐ changes requested
