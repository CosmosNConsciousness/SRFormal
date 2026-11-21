# Card 45 — The HPL as geometric series: nilpotent and complete filtered cases

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 Thm "HPL" (the series (HPL-i)–(HPL-dB)), "for instance because δK is small
in the sense of [CM, Lemma 3.2]"; P2 Rem "Smallness of the perturbation" (rem:smallness).
Stage 5 brief, item a.

**Lean files:** `SRFormal/HPL/Lemma.lean` (nilpotent), `SRFormal/HPL/Filtration.lean` (filtered)

## Paper statement (plain language)

When δK is small, the geometric series converge, and they are the inverses used in the HPL. Each
coefficient of the series is a finite sum, since only finitely many terms contribute at a fixed
filtration degree.

## Lean statements

```lean
-- nilpotent: (δK)ⁿ = 0
def ofNilpotent (δ) (sq) (n) (hn : (δ * K)^n = 0) : S.Perturbation      -- X = Σ_{k<n} (−δK)^k
theorem Kδ_pow_eq_zero : (K * δ)^(n+1) = 0
theorem ofNilpotent_iδ (b) : iδ b = (Σ_{k<n+1} (−Kδ)^k) (i b)
theorem ofNilpotent_pδ (x) : pδ x = p ((Σ_{k<n} (−δK)^k) x)
theorem ofNilpotent_Kδ (x) : Kδ x = K ((Σ_{k<n} (−δK)^k) x)
theorem ofNilpotent_dBδ (b) : dBδ b = dB b + p ((Σ_{k<n} (−δK)^k) (δ (i b)))

-- complete filtered: sequences ℕ → V, K preserves F, δ raises F by one
def geomInv (T) : End R (ℕ → V)          -- (Σ_k (−T)^k x)_m := (Σ_{k ≤ m} (−T)^k x)_m
theorem one_add_geomInv (hT : RaisesBy T 1) : (1 + T) * geomInv T = 1
theorem geomInv_one_add (hT : RaisesBy T 1) : geomInv T * (1 + T) = 1
theorem geomInv_coeff_finite (T x m) : geomInv T x m = ∑ k ∈ range (m+1), ((−T)^k x) m
def filteredPerturbation (S) (hK : RaisesBy S.K 0) (δ) (hδ : RaisesBy δ 1) (sq) : S.Perturbation
theorem filtered_iδ (b) : iδ b = geomInv (K * δ) (i b)                 -- Σ_k (−Kδ)^k i
theorem filtered_pδ (x) : pδ x = p (geomInv (δ * K) x)                  -- p Σ_k (−δK)^k
theorem filtered_Kδ (x) : Kδ x = K (geomInv (δ * K) x)
```

## Differences from the paper

1. **Two precise forms of "small".** (a) δK is nilpotent. (b) δ raises the degree of a complete
   filtration and K preserves it. In (b) the series is summed coefficientwise: the κ^m-coefficient
   involves only k ≤ m (`geomInv_coeff_finite`), which is Rem "Smallness". "Converges" means
   this coefficientwise finiteness. The space of sequences is complete by construction.
2. **The filtered setting is concrete.** V⟦κ⟧ is ℕ → V (card 46). A general complete filtered
   module is not used.

**Sign-off:** ☐ approved ☐ changes requested
