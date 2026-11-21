# Card 46 — The interaction filtration, and the perturbation raises filtration degree

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.7, Def "The interaction filtration" (def:filtration), Lem "The
perturbation raises filtration degree" (lem:filtration-raise). Stage 5 brief, item b.

**Lean file:** `SRFormal/HPL/Filtration.lean`

Setting for cards 46–52: `V⟦κ⟧` is modelled as sequences `ℕ → V` (the m-th term is the
κ^m-coefficient), `F^m` (`Fil R V m`) is the sequences whose coefficients below m vanish. The
SDR S lives on such sequence modules (for instance `SDR.ext`, the κ-linear extension of an SDR
on V), and its homotopy K preserves F (`RaisesBy S.K 0`).

## Paper statement (plain language)

V^κ := V ⊗ k[[κ]] with F^m := κ^m V^κ. δ = Σ_{k≥2} κ^{k−1} ℓ_k raises filtration degree by at least
one (ℓ₂ by exactly one), and K^BV preserves it, being κ-linear.

## Lean statements

```lean
def Fil (R V) (m) : Submodule R (ℕ → V)                    -- {x | ∀ k < m, x k = 0}
theorem eq_zero_of_forall_Fil : (∀ m, x ∈ Fil R V m) → x = 0  -- Hausdorff
def RaisesBy (T) (r) : Prop := ∀ m x, x ∈ Fil m → T x ∈ Fil (m + r)
def ext (f : V →ₗ[R] W) : (ℕ → V) →ₗ[R] (ℕ → W)            -- κ-linear extension
theorem ext_raises (f) : RaisesBy (ext f) 0                  -- κ-linear maps (K, i, p) preserve F
def SDR.ext (S : SDR dA dB) : SDR (ext dA) (ext dB)
def kappa : (ℕ → V) →ₗ[R] (ℕ → V)                           -- multiplication by κ
theorem kappa_mem_Fil_iff (m x) : kappa x ∈ Fil (m+1) ↔ x ∈ Fil m     -- raises by exactly one
theorem kappa_ext_raises (ℓ) : RaisesBy (kappa ∘ₗ ext ℓ) 1
theorem filtration_raise (hδ : RaisesBy δ 1) (hK : RaisesBy K 0) :
    RaisesBy (δ ∘ₗ K) 1 ∧ RaisesBy (K ∘ₗ δ) 1
```

## Differences from the paper

1. **Sequences model V⟦κ⟧.** For finite-dimensional V, V ⊗ k[[κ]] = V⟦κ⟧ is the space of
   sequences. The Lean uses sequences for every V, so it is the completed tensor product. That is
   the space where the paper's limits live (card 50).
2. **The lemma in abstract form.** "δ raises by one" is a hypothesis on δ, and "K, i, p preserve F"
   holds for every κ-linear extension (`ext_raises`). "ℓ₂ raises by exactly one" is stated for the
   weight: multiplication by κ raises degree by exactly one (`kappa_mem_Fil_iff`). A given ℓ₂ may
   of course raise it by more (for instance ℓ₂ = 0).
3. **The weighting of brackets** (δ = Σ κ^{k−1} ℓ_k on L(HDA, 𝔤)) is not constructed here. The HDA
   brackets are Stage 7. Card 48 constructs the κℓ₂ term for a bilinear ℓ.

**Sign-off:** ☐ approved ☐ changes requested
