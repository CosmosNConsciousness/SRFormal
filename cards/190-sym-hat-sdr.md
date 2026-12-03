# Card 190 — The Koszul-signed S_m action, Sym^m, the product over m, and the HPL on Ŝ(A[1])

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound` (or fewer).

**Paper reference:** P2 §6.6 (sec:sdr-lift). Text of 2 December. Step 6 of 3 December.

**Lean files:** `SRFormal/HPL/TensorPow.lean`, `SRFormal/HPL/Koszul.lean`, `SRFormal/HPL/SymHat.lean`

## Paper statement

> "Let $(A,B,i,p,K)$ be a strong deformation retract in the sense of Definition~\ref{def:SDR},
> over a field of characteristic zero, and write $\hat S(A[1]) := \prod_{m\geq0}\mathrm{Sym}^{m}(A[1])$
> for the completed cofree cocommutative coalgebra on $A[1]$, and likewise for $B$. Then
> $\hat S(i)$, $\hat S(p)$, $\hat K := \bigoplus_{m\geq0}\ \pi_{m}\circ\Bigl(\sum_{r+1+s=m}
> (ip)^{\otimes r}\otimes K\otimes \id^{\otimes s}\Bigr)\circ\iota_{m}$, where
> $\iota_{m}\colon\mathrm{Sym}^{m}\to(-)^{\otimes m}$ and $\pi_{m}\colon(-)^{\otimes m}\to\mathrm{Sym}^{m}$
> are the symmetrization maps, $\pi_{m}\iota_{m}=\id$, form a strong deformation retract of
> $\hat S(A[1])$ onto $\hat S(B[1])$, after replacing $\hat K$ by $\hat K\,\partial\,\hat K$ if
> necessary to secure $\hat K^{2}=0$ \cite{LambeStasheff1987}."

> "On $(-)^{\otimes m}$ the telescoping identity
> $\id^{\otimes m}-(ip)^{\otimes m}=\sum_{r+1+s=m}(ip)^{\otimes r}\otimes(\id-ip)\otimes\id^{\otimes s}$,
> with the middle factor replaced using \eqref{eq:SDR2}, gives \eqref{eq:SDR2} for the
> unsymmetrized homotopy. Since $\partial$, $\id$ and $(ip)^{\otimes m}$ commute with the
> symmetric group action, conjugating by $\pi_m$ and $\iota_m$ preserves this identity,
> together with the side conditions $\hat K\hat S(i)=0$ and $\hat S(p)\hat K=0$, which hold
> summand by summand from $Ki=0$ and $pK=0$."

> "Accordingly, throughout \S\ref{sec:synthesis-HPL}--\S\ref{sec:SR-HPL} the Homological
> Perturbation Lemma is applied to the lifted retract of \S\ref{sec:sdr-lift}, with
> $\partial_{A}$ the coderivation extending $\ell_{1}=Q_{\mathrm{free}}$ and $\delta$ the
> coderivation extending $\sum_{k\geq2}\varkappa^{k-1}\ell_{k}$. Both are \emph{linear} on
> $\hat S(A[1])$, as Theorem~\ref{thm:HPL} requires"

In plain language: the retract of A onto B lifts to the m-th tensor power, then to its
symmetric part, then to the product over all m, and the perturbation lemma applies there.

## Lean statements

```lean
-- TensorPow.lean: the m-fold tensor power, directly (Fin m → A), not by iteration
abbrev T R M m := PiTensorProduct R (fun _ : Fin m => M)
def kSum m b c := ∑ k, PiTensorProduct.map (slot k b c id)          -- Σ_k b^{⊗<k} ⊗ c ⊗ 1^{⊗>k}
def pw m f := PiTensorProduct.map (fun _ => f)                       -- f^{⊗m}
abbrev powDA σ m := kSum m σ.εA dA                                   -- ∂_m
abbrev powK σ m := kSum m (S.i ∘ₗ S.p ∘ₗ σ.εA) S.K                   -- K_m = Σ (ipε)^{⊗r} ⊗ K ⊗ 1^{⊗s}
theorem kSum_sq m ε d (hεd : ε d = −d ε) (hdd : d d = 0) : kSum m ε d ∘ₗ kSum m ε d = 0
def SDR.powSDR σ m : SDR (powDA σ m) (powDB σ m)   -- i^{⊗m}, p^{⊗m}, K_m; (SDR2) by telescoping

-- Koszul.lean: the sign-twisted S_m action
def kz σ c : R := ∏ i, ∏ j, if j < i then sgn (c i && c j && flipd σ i j) else 1   -- Koszul sign
theorem kz_mul : kz (σ * τ) c = kz τ c * kz σ (fun l => c (τ.symm l))              -- cocycle
def rho ε hε : Perm (Fin m) →* Module.End R (T R M m)                                -- a group hom
theorem rho_homog (hg : Homog ε c g) σ :
    rho ε hε σ (tprod g) = kz σ c • tprod (g ∘ σ.symm)          -- permute, with the Koszul sign
theorem kSum_rho (hε : ε² = 1) (hd : ε d = −d ε) σ : kSum m ε d ∘ₗ ρσ = ρσ ∘ₗ kSum m ε d
theorem pw_rho (hf : f εM = εN f) σ : pw m f ∘ₗ ρσ = ρσ ∘ₗ pw m f

-- SymHat.lean: Sym^m, the product, the HPL
def SDR.pi (S : ∀ m, SDR (dA m) (dB m)) : SDR (piMap dA) (piMap dB)  -- product of SDRs
theorem SDR.powEquivariant σ m : (powSDR σ m).Equivariant (rhoA σ m) (rhoB σ m)
abbrev SDR.symA σ m := avg (factUnit m) (rhoA σ m)                     -- π_m = (1/m!) Σ_σ ρσ
def SDR.symSDR σ m := avgSDR (powEquivariant σ m) rfl                  -- on Sym^m = range π_m
theorem SDR.symSDR_K_coe m x : (symSDR σ m).K x = π K_m π ∂_m π K_m x  -- K̂∂̂K̂, K̂ = π_m K_m ι_m
def SDR.hatSDR σ : SDR (hatDA σ) (hatDB σ) := SDR.pi fun m => symSDR σ m   -- on Π_m Sym^m
theorem SDR.hat_KK : (hatSDR σ).K ∘ₗ (hatSDR σ).K = 0
def SDR.hatPerturbed σ δ (hδ : RaisesBy δ 1) (sq : (∂̂ + δ)² = 0)      -- the perturbed SDR
```

## Proof

`powSDR`: (SDR1) and the chain-map and side conditions are slotwise. (SDR2) is the
telescoping identity: with T_n the sum of the first n summands,
(ipε)^{⊗n} ⊗ 1^{⊗(m−n)} − (ipε)^{⊗(n+1)} ⊗ 1^{⊗(m−n−1)} is the n-th summand of ∂_m K_m + K_m ∂_m,
and `Finset.sum_range_sub'` collapses the sum. K_m² = 0 term by term: a K after an ipε in the
same slot gives K i = 0, two K's in one slot give K² = 0, and an ipε after a K gives
p ε K = −p K ε = 0.

`rho`: on a homogeneous pure tensor ρσ permutes the factors and multiplies by the Koszul sign
kz σ c (the product over inverted pairs of odd factors). The projectors `par ε b = ½(1 ± ε)`
split a pure tensor into homogeneous ones (`tprod_decomp`), so ρσ is defined on all of
A^{⊗m} and agrees with the formula on homogeneous tensors (`rho_homog`). `kz_mul` gives
ρ(στ) = ρσ ρτ (`ext_homog`). `kSum_rho`: ∂_m moves the Koszul sign of the factor it acts on
(`kz_flip_shift`); `pw_rho`: f^{⊗m} preserves homogeneity.

`symSDR`: card 179's `avgSDR` with G = S_m, |G| = m! a unit in characteristic 0. `hatSDR`:
products of SDRs are SDRs, componentwise. `hatPerturbed`: card 45's filtered perturbation
lemma applied to the κ-extension of `hatSDR`.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `powSDR`, `kSum_sq` | (a) | "On $(-)^{\otimes m}$ the telescoping identity … gives \eqref{eq:SDR2} for the unsymmetrized homotopy." |
| `rho`, `rho_homog`, `kz_mul` | (a) | "the symmetric group action" (with Koszul signs, on A[1]) |
| `kSum_rho`, `pw_rho`, `powEquivariant` | (a) | "Since $\partial$, $\id$ and $(ip)^{\otimes m}$ commute with the symmetric group action" |
| `symSDR`, `symSDR_K_coe` | (a) | "conjugating by $\pi_m$ and $\iota_m$ preserves this identity, together with the side conditions"; "after replacing $\hat K$ by $\hat K\partial\hat K$" |
| `SDR.pi`, `hatSDR`, `hat_KK` | (a) | "form a strong deformation retract of $\hat S(A[1])$ onto $\hat S(B[1])$" |
| `hatPerturbed` | (a), restricted | "the Homological Perturbation Lemma is applied to the lifted retract … Both are \emph{linear} on $\hat S(A[1])$" |

**Non-vacuity.** In card 191's ℚ-example (A = ℚ², B = 0) K₂ sends v ⊗ v to u ⊗ v ≠ 0
(`K2_z`), and π₂ is not the identity on A ⊗ A (`sym_K2_z_ne`), so neither the tensor-power
retract nor the symmetrization is trivial. The Koszul sign is not trivial: kz on two odd
factors and the swap is −1 (`kz_flip`).

## Differences from the paper

1. **Gradings are carried by ε.** As in card 53, the degree enters only through the sign
   ε = (−1)^deg (`SDR.Sign`), and A[1] is A with ε replaced by −ε. Koszul signs are written
   out: the paper's (ip)^{⊗r} is (ipε)^{⊗r}, and its "symmetric group action" is the
   sign-twisted one.
2. **Sym^m is the range of π_m inside A^{⊗m}** (invariants), not the coinvariant quotient;
   in characteristic 0 they agree. ι_m is the inclusion. The ground ring is any field of
   characteristic 0 (`[Field R] [CharZero R]`); ℝ is an instance.
3. **K̂ is K̂∂̂K̂.** `avgSDR` always applies the replacement (card 179), so `symSDR`'s homotopy
   is π K_m π ∂_m π K_m. The paper's "if necessary" allows this; by `KdK_eq` (card 191) it equals
   K̂ − K̂²∂̂, and equals K̂ when K̂² = 0.
4. **δ is abstract.** `hatPerturbed` takes any linear δ on κ-sequences in Ŝ(A[1]) that raises
   the κ-filtration by one with (∂̂ + δ)² = 0. That P2's δ, the coderivation extending
   Σ ϰ^{k−1}ℓ_k, is such a map is not formalized here: the arity-k coderivations of the
   ℓ_k, the unshuffle coproduct on Sym, and "D² = 0 ⇔ the L∞ relations" remain open (Roadmap).
5. **The product is over m ∈ ℕ, coefficientwise in κ.** Ŝ(A[1]) is `∀ m, Sym^m`; the
   κ-adic completion is the sequence space of card 45.

**Sign-off:** ☒ approved — 2026-12-02
