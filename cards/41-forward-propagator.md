# Card 41 — The forward propagator on C_N

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §6.5, the paragraph after Thm "Antifield-Doubled DEC-Level SDR" ("The
propagator of the pass chain is the forward homotopy …"). Stage 4 brief, item f.

**Lean file:** `SRFormal/SDR/Forward.lean`

## Paper statement (plain language)

On C_N with edges j : v_j → v_{j+1}, take ghosts based at v₀ (c(v₀) = 0) and
(KA)_j := Σ_{i<j} (A_i − Ā), Ā = (1/N) Σ_i A_i. Then dK = id − ip on fields, Kd = id on based
ghosts, and Ki = 0, so (i, p, K) is again an SDR onto B. Extended to the antifields by its
transpose, it gives an SDR of the doubled complex with based ghosts onto B^BV. (KA)_j depends only
on the edges before j and on Ā. Applied to A = A⁽ⁿ⁾ + i dφ it returns i(φ_j − φ_0).

## Lean statements

```lean
def based (N) : Submodule ℝ (cycle N).Omega0                        -- {c | c 0 = 0}
noncomputable def fwdK (N) : (cycle N).Omega1 →ₗ[ℝ] based N
theorem fwdK_apply (A j) : fwdK N A j = ∑ i ∈ univ.filter (· < j), (A i - meanE A)
theorem cycle_pr1 (A) : (cycle N).pr1 A = toLp (const N (mean A))   -- pr_ℋ¹ is the mean (via Stage 3)

theorem d_fwdK (A) : (cycle N).d (fwdK N A) = A - (cycle N).H1.starProjection A   -- dK = id − ip
theorem fwdK_d (c : based N) : fwdK N ((cycle N).d c) = c                          -- Kd = id
theorem fwdK_harm (h) (hh : h ∈ (cycle N).H1) : fwdK N h = 0                       -- Ki = 0
noncomputable def fwdRetract (N) : TwoTermRetract (based N) (cycle N).Omega1
noncomputable def fwdSDR (N) := (fwdRetract N).sdr          -- SDR of Ω⁰_based ⊕ Ω¹ onto ℋ¹
noncomputable def fwdSDRBV (N) := (fwdRetract N).sdrBV      -- doubled, K‡ = transpose of K
theorem fwd_adjd_apply (A v) : ((fwdRetract N).d.adjoint A) v = if v = 0 then 0 else (cycle N).dstar A v

theorem fwdK_causal (A A' j) (h : ∀ i < j, A i = A' i) (hm : meanE A = meanE A') :
    fwdK N A j = fwdK N A' j
theorem fwdK_windingConn_add_d (n φ j) :
    fwdK N (toLp (U1.windingConn N n) + (cycle N).d φ) j = φ j - φ 0
-- Step 1 of 3 December: the transpose, explicitly
noncomputable def bwdVal (c) (i) : ℝ := ∑ j ∈ univ.filter (i < ·), c j
theorem fwdK_transpose (A c) :
    ∑ j, fwdK N A j * c j = ∑ i, A i * (bwdVal c i - U1.mean (bwdVal c))
theorem fwdKt_backward (c c' i) (h : ∀ j, i < j → c j = c' j)
    (hm : U1.mean (bwdVal c) = U1.mean (bwdVal c')) :
    bwdVal c i - U1.mean (bwdVal c) = bwdVal c' i - U1.mean (bwdVal c')
```

## Paper text of 2 December (Step 1 of 3 December)

> "Then $dK=\id-ip$ on fields, $Kd=\id$ on based ghosts, and $Ki=0$, with $i$ and $p$ as above, so
> $(i,p,K)$ is again a strong deformation retract onto $B$. Extended to the antifields by its
> transpose, as $K^{BV}$ is in \eqref{eq:extended-sdr-data}, it gives a strong deformation retract
> of the doubled complex with based ghosts onto $B^{BV}_{\mathcal G}$. There the antifield
> component of $Q_{BV}$ is the transpose of $d$ on the based ghosts, which is $d^*A^\ddagger$ with
> its $v_0$ entry removed. It respects the pass order: $(KA)_j$ depends only on the edges before
> $j$ and on the mean $\bar A$, which is the closure $v_N\equiv v_0$ entering as an identification
> of data (Remark~\ref{rem:recap-DEC})."

The antifield sentence is now the paper's own: it is `fwd_adjd_apply`, so difference 1 below is
resolved. The causality sentence is `fwdK_causal`. Its transpose, which acts on the antifields,
is explicit (`fwdK_transpose`): (Kᵀc)_i = Σ_{j>i} c_j minus its mean. It depends on the entries
*after* i and on a mean (`fwdKt_backward`). This is consistent with the paper, whose causality
sentence is about (KA)_j on fields.

## Differences from the paper

1. **Q_BV with based ghosts (resolved in the text of 2 December).** With based ghosts,
   c‡ lives in the dual of the based ghosts. The antifield component of Q_BV is therefore the
   transpose of d restricted to based ghosts. That is d*A‡ *with its v₀ entry removed*
   (`fwd_adjd_apply`), not d*A‡ itself. Eq. (Qbv) was written for Ω⁰_red, where the transpose is d*
   (card 37). The paper gives no separate formula for the based case, so this is the reading used.
2. **The remaining SDR conditions.** All of them (chain maps, pK = 0, KK = 0, the antifield
   components) follow from `fwdRetract` by the abstract theorem of card 40. Their degree side
   conditions hold as well (card 40).
3. **The transpose is used as an adjoint.** The doubled K‡ is Mathlib's adjoint of K. No
   explicit matrix formula for it is given.
4. **Real-coefficient convention.** As in Stage 3, A⁽ⁿ⁾ + i dφ is recorded as
   `windingConn N n + dφ`, and the result i(φ_j − φ_0) as φ_j − φ_0. φ is any 0-cochain, not
   necessarily based.
5. **Causality is stated pointwise.** Two field configurations that agree before j and have the same
   mean give the same (KA)_j.

**Sign-off:** ☒ approved — 2026-11-21
