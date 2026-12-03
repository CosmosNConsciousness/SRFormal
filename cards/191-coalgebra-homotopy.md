# Card 191 — Coderivations, coalgebra homotopies and the replacement K̂ ↦ K̂∂K̂

**Status:** proved. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound` (or fewer).
**Observation for the author** (not a false sentence): P2's symmetrized K̂ is not a coalgebra
homotopy in the one-sided sense the tensor trick uses, already on Sym² over ℚ.

**Paper reference:** P2 §6.6 (sec:sdr-lift). Text of 2 December. Step 6 of 3 December.

**Lean file:** `SRFormal/HPL/CoalgHomotopy.lean`

## Paper statement

> "The replacement $\hat K\mapsto\hat K\partial\hat K$ preserves these identities and yields
> $\hat K^{2}=0$. The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
> $\hat K^{2}=0$, which only $K_\delta$ requires."

> "An $L_\infty$-structure on $A$ with brackets $\{\ell_{k}\}$ is exactly a degree $+1$
> coderivation $D$ of $\hat S(A[1])$ with $D^{2}=0$, its linear part being $\ell_{1}$ and its
> $m$-ary component $\ell_{m}$."

> "… with $\partial_{A}$ the coderivation extending $\ell_{1}=Q_{\mathrm{free}}$ … and the
> perturbed data $i_\delta,p_\delta,K_\delta$ it returns are the $L_\infty$-morphisms of
> \cite{Cattaneo2026}."

The question settled here (3 December): does K̂ ↦ K̂∂K̂ preserve the property of being a
coalgebra homotopy, the property the tensor trick uses to make i_δ, p_δ coalgebra maps?

## Lean statements

```lean
def TensorPow.deconcat p q : A^{⊗(p+q)} →ₗ A^{⊗p} ⊗ A^{⊗q}          -- deconcatenation Δ_{p,q}
theorem TensorPow.kSum_deconcat p q b c :
    deconcat p q ∘ₗ kSum (p+q) b c = (map (kSum p b c) id + map (pw p b) (kSum q b c)) ∘ₗ deconcat p q
theorem SDR.powDA_coder p q :      -- ∂_m is a coderivation of the tensor coalgebra
    Δ ∘ₗ ∂_{p+q} = (map ∂_p id + map ε^{⊗p} ∂_q) ∘ₗ Δ
theorem SDR.powK_coalg p q :       -- K_m is a coalgebra homotopy (one-sided)
    Δ ∘ₗ K_{p+q} = (map K_p id + map (ipε)^{⊗p} K_q) ∘ₗ Δ
theorem KdK_eq (homotopy) (K_i) x : K (∂ (K x)) = K x − K (K (∂ x))          -- K∂K = K − K²∂
theorem KdK_defect Δ … (coder : Δ∂ = (∂⊗1 + ε⊗∂)Δ) (coalg : ΔK = (K⊗1 + ipε⊗K)Δ) :
    Δ(K∂K) = (K∂K ⊗ 1 + ipε ⊗ K∂K)Δ − (K²ε ⊗ ∂ + ip∂ ⊗ K²)Δ
-- over ℚ: A = ℚ² (u odd, v even), ∂u = v, Kv = u, B = 0; z = v ⊗ v, w = u ⊗ v
theorem SymCounterexample.K2_z : powK σ 2 z = w
theorem SymCounterexample.sym_z : symA σ 2 z = z
theorem SymCounterexample.sym_K2_z_ne : symA σ 2 (powK σ 2 z) ≠ powK σ 2 z
theorem SymCounterexample.hatK_z : (symSDR σ 2).K ⟨z, _⟩ = symA σ 2 w
theorem SymCounterexample.sym2_not_coalgebra_homotopy : (symSDR σ 2).K ⟨z, _⟩ ≠ powK σ 2 z
```

## The settlement

1. **In general, K∂K = K − K²∂** (`KdK_eq`, from (SDR2) and Ki = 0 alone). So when K² = 0
   the replacement is the identity and preserves everything.
2. **When K is a coalgebra homotopy and ∂ a coderivation**, K∂K is again one exactly when
   (K²ε ⊗ ∂ + ip∂ ⊗ K²)Δ = 0 (`KdK_defect`). In particular it is one when K² = 0, and need not
   be otherwise.
3. **On the tensor coalgebra** P2's unsymmetrized homotopy K_m is a coalgebra homotopy and
   ∂_m a coderivation (`powK_coalg`, `powDA_coder`), and K_m² = 0 already (card 190), so no
   replacement is needed there.
4. **On Ŝ(A[1]) the symmetrized K̂ = π_m K_m ι_m is not a coalgebra homotopy in that sense**,
   before or after the replacement. The (1,1)-component on Sym² of ΔK̂ = (K̂ ⊗ 1 + îp̂ε ⊗ K̂)Δ,
   with Δ the deconcatenation restricted to symmetric tensors (Δ_{1,1} is the inclusion
   Sym² ⊂ A ⊗ A) and K̂ = K on Sym¹ = A, reads K̂z = K₂z. At z = v ⊗ v the left side is
   π₂(u ⊗ v) = ½(u ⊗ v + v ⊗ u) (`hatK_z`) and the right side is u ⊗ v (`K2_z`); they differ
   (`sym2_not_coalgebra_homotopy`). Here K² = 0, so the failure is not caused by the
   replacement.

So the question "does K̂ ↦ K̂∂K̂ preserve the coalgebra homotopy" is answered as follows: it
preserves it whenever there is one with K² = 0 (items 1–2), but P2's K̂ on Ŝ(A[1]) is not a
one-sided coalgebra homotopy to begin with (item 4). P2's claim that i_δ, p_δ, K_δ are
L∞-morphisms therefore rests on the citation (Cattaneo–Mnev 2026, classical limit), not on a
tensor-trick argument from K̂.

**Not settled.** In the example the *symmetrized* condition
ΔK̂ = ½(K̂ ⊗ 1 + 1 ⊗ K̂ + îp̂ε ⊗ K̂ + K̂ ⊗ îp̂)Δ (with Koszul signs) does hold at (1,1):
½(Kv ⊗ v + v ⊗ Kv) = π₂(u ⊗ v). Whether it holds on all of Ŝ(A[1]), and whether it suffices
for i_δ, p_δ to be coalgebra maps, is not formalized: it needs the unshuffle coproduct on Sym.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `KdK_eq` | (a) | "The replacement $\hat K\mapsto\hat K\partial\hat K$ preserves these identities and yields $\hat K^{2}=0$" (it is K̂ − K̂²∂̂) |
| `kSum_deconcat`, `powDA_coder` | (a), on the tensor coalgebra | "$\partial_{A}$ the coderivation extending $\ell_{1}=Q_{\mathrm{free}}$" |
| `powK_coalg`, `KdK_defect` | (b) | the coalgebra-homotopy question of 3 December (P2 makes no explicit claim) |
| `sym2_not_coalgebra_homotopy`, `hatK_z` | (b), observation | "the perturbed data … are the $L_\infty$-morphisms of \cite{Cattaneo2026}" rests on the citation |

**Non-vacuity.** The example is an SDR (`S`, all fields proved) with a Koszul sign (`σ`);
K₂ z = w ≠ 0, π₂ moves w (`sym_K2_z_ne`), and the failure is at the first nontrivial
component. `KdK_defect` has no K² = 0 hypothesis; its defect term is nonzero whenever
K² ≠ 0 meets a nonzero ∂ (as in card 185's 6-dimensional example).

## Differences from the paper

1. **The tensor coalgebra, not Ŝ.** Coderivations and coalgebra homotopies are proved for
   deconcatenation on A^{⊗•}; the unshuffle coproduct on Sym and the arity-k coderivations
   of the ℓ_k are not formalized.
2. **One-sided convention.** "Coalgebra homotopy" means ΔK = (K ⊗ 1 + ipε ⊗ K)Δ, the form
   K_m satisfies; the symmetrized form is discussed above and is open.

**Sign-off:** ☒ approved — 2026-12-02
