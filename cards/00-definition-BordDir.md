# Card 0 — The definition of Bord^dir_1

**Status:** compiles, no `sorry`, no new axioms. Needs your sign-off.

**Paper reference:** P3, Definition 5.1 (`def:bord-dir`), as refined in the Stage 1 brief.

**Lean file:** `SRFormal/Bord/Basic.lean`, `SRFormal/Bord/Monoidal.lean`

## Paper statement (plain language)

The objects are finite disjoint unions of points, x^{⊗n}. A morphism x^{⊗m} → x^{⊗n} exists only
when m = n. It is then a permutation σ of the points together with a length kᵢ ∈ ℕ for each
point: a directed path of kᵢ edges from point i to point σ(i). Paths of different lengths are
different morphisms. Composition composes the permutations and adds the lengths along each
matched path. The monoidal product is disjoint union: block sum of permutations and
concatenation of length lists. The symmetry is the block swap.

## Lean definition

```lean
structure BordDir : Type where
  n : ℕ                                   -- the object ⟨n⟩ = x^{⊗n}

structure Hom (A B : BordDir) : Type where
  perm : Fin A.n ≃ Fin B.n               -- point i goes to point perm i
  len  : Fin A.n → ℕ                     -- the path from i has len i edges

id A          := ⟨Equiv.refl _, 0⟩
comp φ ψ      := ⟨φ.perm.trans ψ.perm, fun i => φ.len i + ψ.len (φ.perm i)⟩

⟨m⟩ ⊗ ⟨n⟩     := ⟨m + n⟩,     𝟙 := ⟨0⟩
φ ⊗ ψ         := ⟨blockSum φ.perm ψ.perm, Fin.append φ.len ψ.len⟩
associator, unitors := identity bijection with all lengths 0 (`castIso`)
braiding A B  := ⟨blockSwap A.n B.n, 0⟩
```

Lean checks the instances `MonoidalCategory BordDir` and `SymmetricCategory BordDir`. That
covers the pentagon, the triangle, both hexagons, naturality, and β ∘ β = id.

## Differences from the paper

1. **Skeletal presentation (my choice; please confirm).** There is exactly one object for each
   n ∈ ℕ. The paper's "finite disjoint union of points" is read up to relabelling the points.
   Every finite set of points is isomorphic to exactly one ⟨n⟩, so the two versions are
   equivalent categories. I chose this version for two reasons. First, the functor Z in
   Theorem 4 can then be defined on objects directly as Z(⟨n⟩) = X^{⊗n}, with no arbitrary
   ordering of the points. Second, the coherence proofs on the Bord side become finite checks
   on the positions 0, 1, …, n−1.
2. **"Exists only when m = n" is built into the types.** A morphism carries a bijection
   `Fin m ≃ Fin n`, and such a bijection exists only when m = n. So the Hom-set is empty when
   m ≠ n without a separate rule. This is proved as `n_eq_of_hom` and used in Theorem 3.
3. **Lengths are attached to the source points.** `len i` is the length of the path that
   starts at source point i and ends at target point `perm i`. This matches "a length kᵢ for
   each point: a path from i to σ(i)".
4. **Structural isomorphisms are not literally identities.** ⟨(m+n)+p⟩ and ⟨m+(n+p)⟩ are equal
   objects mathematically, but Lean does not treat them as the same object by definition.
   The associator is therefore the identity bijection with all lengths 0 rather than literally
   the identity morphism. The same holds for the unitors. This is invisible mathematically.
5. **Wreath product.** The brief notes that Hom(n, n) ≅ ℕ ≀ Sₙ. This is proved in Stage 11
   (card 101): `endWreath : End ⟨n⟩ ≃* Wreath n`, together with the decomposition through
   freeness.
6. **x and f.** `x := ⟨1⟩`. `f : x ⟶ x` is the identity bijection of the single point with
   length 1. `xPow n` (written x^{⊗n}) is defined by x^{⊗0} = 𝟙 and x^{⊗(n+1)} = x^{⊗n} ⊗ x.
   Lean proves `xPow n = ⟨n⟩`, so every object is literally a tensor power of x.

**Sign-off:** ☒ approved — 2026-11-21
