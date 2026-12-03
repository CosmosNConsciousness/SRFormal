# Card 53 — Lifting the SDR to tensor powers

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.6, sec:sdr-lift ("Lifting the SDR to the Chevalley–Eilenberg Complex"):
the homotopy K̂ = ⊕_m π_m(Σ_{r+1+s=m} (ip)^{⊗r} ⊗ K ⊗ id^{⊗s})ι_m, the telescoping identity, and the
replacement K̂ ↦ K̂∂K̂. Stage 5 brief, item h.

**Lean file:** `SRFormal/HPL/Tensor.lean`

## Paper statement (plain language)

On A^{⊗m} the telescoping identity id^{⊗m} − (ip)^{⊗m} = Σ_{r+1+s=m} (ip)^{⊗r} ⊗ (id − ip) ⊗ id^{⊗s},
with the middle factor replaced using (SDR2), gives (SDR2) for the unsymmetrized homotopy. Ŝ(i),
Ŝ(p) and K̂ (symmetrized over a field of characteristic 0) form an SDR of Ŝ(A[1]) onto Ŝ(B[1]),
after replacing K̂ by K̂∂K̂ if necessary to secure K̂² = 0.

## Lean statements

```lean
def SDR.ofNoKK (i p K) (dA_sq dB_sq i_chain p_chain p_i homotopy K_i p_K) : SDR dA dB   -- K ↦ K∂K

structure SDR.Sign (S) where                  -- the Koszul sign ε = (−1)^deg
  εA εB;  εA_sq εB_sq : ε² = 1;  εA_d εB_d : ε∂ = −∂ε;  εA_K : εK = −Kε
  εA_i : εi = iε;  εB_p : εp = pε
def tensorD σ := map dA id + map σ.εA dA'                      -- ∂ ⊗ 1 + ε ⊗ ∂'
def tensorK σ S' := map S.K id + map (S.i ∘ₗ S.p ∘ₗ σ.εA) S'.K  -- K ⊗ 1 + ipε ⊗ K'
def SDR.tensor (σ : S.Sign) : SDR (tensorD σ) (tensorDB σ)     -- i ⊗ i', p ⊗ p', K⊗
def SDR.tensorSign (σ σ') : (SDR.tensor σ).Sign                -- ε ⊗ ε'

structure SignedSDR (R) where  A B : ModuleCat R;  dA dB;  S : SDR dA dB;  σ : S.Sign
def SignedSDR.pow (X) : ℕ → SignedSDR R            -- A^{⊗0} = R, A^{⊗(m+1)} = A ⊗ A^{⊗m}
theorem pow_succ_K_tmul (X m x y) :
    (pow X (m+1)).S.K (x ⊗ₜ y) = X.S.K x ⊗ₜ y + X.S.i (X.S.p (X.σ.εA x)) ⊗ₜ (pow X m).S.K y
```

## Differences from the paper

1. **The unsymmetrized tensor-power SDR is proved; the symmetrization is not.** The brief's
   fallback applies. The SDR on A^{⊗m} onto B^{⊗m} is built by iterating the tensor product of two
   SDRs, whose proof is the telescoping identity. The passage to Sym^m (the maps π_m, ι_m over a
   field of characteristic 0), the completed cofree coalgebra Ŝ(A[1]), and L∞-structures as
   coderivations are not formalized here. Since Step 6 of 3 December they are: card 190 (the
   m-fold power directly, the Koszul-signed S_m action, Sym^m, Π_m, the HPL on Ŝ(A[1])) and card
   191 (coderivations and coalgebra homotopies on the tensor coalgebra; K̂ ↦ K̂∂K̂).
2. **Koszul signs are written out.** On a tensor product the differential is ∂ ⊗ 1 + ε ⊗ ∂', with
   ε = (−1)^deg, and the homotopy is K ⊗ 1 + ipε ⊗ K'. So the paper's (ip)^{⊗r} carries the sign ε.
   Unfolding `pow_succ_K_tmul` gives Σ_{r+1+s=m} (ipε)^{⊗r} ⊗ K ⊗ id^{⊗s}. Without the signs,
   ∂ ⊗ 1 + 1 ⊗ ∂' does not square to zero. The sign is part of the data (`SDR.Sign`); its
   construction from a grading (card 32) is not formalized.
3. **K̂² = 0 comes for free on tensor powers.** The tensor-product homotopy already satisfies
   K⊗² = 0, so the replacement is not needed there. It is proved in general (`SDR.ofNoKK`), as the
   paper's "if necessary" allows.

**Sign-off:** ☒ approved — 2026-11-21
