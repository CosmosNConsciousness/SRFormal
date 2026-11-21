# Card 61 — The U(1) instance at X = C_N

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P1 Rem "The choice of section, and the flat holonomy" (rem:contractible-scope),
second paragraph; P2 Thm 6.13, Cor 6.14 (cards 27–28). Stage 6 brief, item h.

**Lean file:** `SRFormal/Classes/U1.lean`

## Paper statement (plain language)

At X = C_N on the U(1) level: π₀Becoming(C_N) = H²(S¹; ℤ) = 0, h = 0, and ε ≡ 0. The gauge-fixed
sector is all of π₀Being(C_N) = J(C_N) = H¹(C_N; ℝ)/H¹(C_N; ℤ) ≅ (ℋ¹ ⊗ 𝔲(1))/ℤ ≅ U(1), and
S_h(0) is the trivial connection, with holonomy 1.

## Lean statements

```lean
noncomputable def u1Hexagon (N) : Hexagon (Additive Circle) PUnit PUnit PUnit ℝ PUnit
  -- θ = A = q = ch = d = 0,  j = holHom N  (Hol : ℋ¹ ⊗ 𝔲(1) ≅ ℝ → U(1), card 27)
def u1Section (N) : (u1Hexagon N).Section                -- h = 0
theorem u1_Bc_trivial (p : PUnit) : p = 0
theorem u1_residual_zero (O) : residual (u1Section N) O = 0                     -- ε ≡ 0
theorem u1_GF_univ : GF (u1Section N) = Set.univ                                -- all of Be
theorem u1_J_top : (u1Hexagon N).J = ⊤                                          -- Be = J
theorem u1_ker_j : (u1Hexagon N).j.ker = (sectorHom N).range                   -- ker j = ℤ
noncomputable def u1_J_equiv (N) : ℝ ⧸ zmultiples (2π/N) ≃+ Additive Circle   -- (ℋ¹⊗𝔲(1))/ℤ ≅ U(1)
theorem u1_S_zero (S) : Additive.toMul (S.S 0) = 1                              -- S_h(0) has Hol = 1
```

## Differences from the paper

1. **The instance is modelled, not derived.** The groups are put in by hand: L = ℋ¹ ⊗ 𝔲(1) ≅ ℝ,
   Be = U(1), j = Hol, and the rest 0. That π₀Being(C_N) and π₀Becoming(C_N) are these groups
   (H¹(C_N; ℝ)/H¹(C_N; ℤ) and H²(S¹; ℤ) = 0) is cohomology of C_N in the hexagon, and it is not
   formalized. With this model the hexagon hypotheses hold (`u1Hexagon`), and the conclusions
   follow from the abstract theorems.
2. **The link to Stage 3.** j is the holonomy `holHom N` of card 27. Its kernel is the lattice ℤ of
   winding sectors (`large_gauge_exact`), and J ≅ U(1) is `harmonicQuotientEquiv` (card 28).
3. **Not formalized:** the X = S² case (J(S²) = 0, where Synthesis and Analysis are inverse), and
   J(X) = Hⁿ(X; ℝ)/Hⁿ(X; ℤ) in general.

**Sign-off:** ☐ approved ☐ changes requested
