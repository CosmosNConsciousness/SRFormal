# P2's L∞-morphism claim: a proof for P2's K̂ and the published source

Item 1 after the review of PRs #55–#58 (3 December). Follows up card 193. **Status: proved on
paper, and formalized in Lean since #64 (card 198; §9 says what is not).** Each lemma below is also checked by exact rational arithmetic
(`scripts/experiments/hpl_coalgebra.py`; this script is not run by `scripts/check.sh`). The
papers are not edited.

## 1. The claim

P2 §6.6 (sec:sdr-lift), text of 2 December:

> "Then $\hat S(i)$, $\hat S(p)$,
> $\hat K := \bigoplus_{m\geq0}\ \pi_{m}\circ\Bigl(\sum_{r+1+s=m}
> (ip)^{\otimes r}\otimes K\otimes \id^{\otimes s}\Bigr)\circ\iota_{m}$ … form a strong
> deformation retract of $\hat S(A[1])$ onto $\hat S(B[1])$, after replacing $\hat K$ by
> $\hat K\,\partial\,\hat K$ if necessary to secure $\hat K^{2}=0$ \cite{LambeStasheff1987}."

> "… with $\partial_{A}$ the coderivation extending $\ell_{1}=Q_{\mathrm{free}}$ and $\delta$ the
> coderivation extending $\sum_{k\geq2}\varkappa^{k-1}\ell_{k}$. Both are \emph{linear} on
> $\hat S(A[1])$, as Theorem~\ref{thm:HPL} requires, and the perturbed data
> $i_\delta,p_\delta,K_\delta$ it returns are the $L_\infty$-morphisms of \cite{Cattaneo2026}."

Theorem HPL gives i_δ = Σ_k (−K̂δ)^k î, p_δ = p̂ Σ_k (−δK̂)^k, K_δ = K̂ Σ_k (−δK̂)^k and
∂_B^δ = ∂̂_B + p̂ Σ_k (−δK̂)^k δ î. Here î = Ŝ(i) and p̂ = Ŝ(p). An L∞-morphism is a coalgebra
map that is also a chain map for the codifferentials. The HPL already gives the chain-map
property. The open question (cards 191, 193) was whether i_δ and p_δ are coalgebra maps and
∂_B^δ is a coderivation. K̂ is a coalgebra homotopy in neither the one-sided nor the
symmetrized sense, so the usual tensor-trick argument does not apply.

**Answer: yes, for P2's K̂ exactly as written.** Two independent routes:

- the direct proof below (§3–§5), which uses only P2's Def SDR (including SDR3), char 0, and
  the fact that δ has no linear part;
- Berglund's transfer theorem (§7), whose symmetric homotopy is P2's K̂.

**Corollary:** the replacement K̂ ↦ K̂∂K̂ is never necessary. Under Def SDR, K̂² = 0 and
K̂∂̂K̂ = K̂ already hold (§3).

## 2. Setting and notation

- **Spaces.** V = A[1] and W_B = B[1]. Sym = Sym(V) is the graded-symmetric coalgebra with the
  unshuffle coproduct Δ, counit ε and reduced coproduct Δ̄. P2 identifies Sym^m with symmetric
  tensors via π_m, ι_m. Under that identification, Δ is deconcatenation up to the scalar
  C(p+q, p) (card 193), which none of the identities below depends on.
- **SDR.** (i, p, K) is an SDR in P2's sense: (SDR1) pi = 1; (SDR2) 1 − ip = ∂K + K∂;
  (SDR3) Ki = 0, pK = 0, KK = 0. The shift to A[1] changes signs only, so it is suppressed.
- **Coderivations.** For a linear map f: V → V, D_f is its derivation extension
  x₁⋯x_m ↦ Σ_j ± x₁⋯f(x_j)⋯x_m. This is also the coderivation of Sym with corestriction f.
- **The perturbation.** δ is the coderivation with corestriction ℓ = Σ_{k≥2} ℓ_k, so it has
  no linear part. Thus δ maps Sym^n into Sym^{<n}, and pr₁δ vanishes on Sym¹.
- **Coalgebra maps.** A coalgebra map G with G(1) = 1 is determined by its corestriction
  g = pr₁G:

      G(b₁⋯b_m) = Σ_{set partitions π of {1..m}} ± Π_{B∈π} g(b_B).        (2.1)

  An element y ∈ Sym(B[1]) is determined by pr₁y and Δ̄y, because Δ̄ restricted to Sym^k → Sym¹ ⊗
  Sym^{k−1} is injective for k ≥ 2 in characteristic 0.

## 3. The structure of K̂ (Lemma 1)

**Decomposition of A.** Under SDR1–3, the maps π_H = ip, π_L = K∂ and π_M = ∂K are orthogonal
idempotents with sum 1. Proofs:
- KdK = K(1 − ip − Kd) = K, using Ki = 0 and K² = 0. Hence K∂ and ∂K are idempotent.
- Every cross product vanishes, using ∂² = 0, Ki = 0, pK = 0, K² = 0 and the fact that i, p
  are chain maps.

So A = H ⊕ L ⊕ M, where H = im ip, L = im K and M = im ∂K. Moreover:
- K kills H and L, and maps M isomorphically onto L, with inverse ∂.
- W := L ⊕ M = ker p.
- Sym(V) = Sym(H[1]) ⊗ Sym(W[1]) as coalgebras.

Let N = D_{1−ip} be the **number operator**. It is the even derivation that counts the factors
lying in W.

**Lemma 1.** On Sym(H) ⊗ Sym^n(W):
- K̂ = (1/n)·D_K when n ≥ 1;
- K̂ = 0 when n = 0.

D_K commutes with N.

*Proof.* Write the weights as r!s!/m! = ∫₀¹ t^r(1−t)^s dt, and set φ_t = (1−t)·1 + t·ip. Then
P2's K̂ is

    K̂(x₁⋯x_m) = ∫₀¹ Σ_j ± φ_t(x₁)⋯K(x_j)⋯φ_t(x_m) dt.

Take each x_l in H or in W, with n of them in W.
- The terms with x_j ∈ H vanish, since Ki = 0.
- On the others, φ_t is 1 on the H-factors and (1−t) on the n − 1 remaining W-factors.

So the integrand is (1−t)^{n−1}·D_K, and ∫₀¹ (1−t)^{n−1} dt = 1/n. Finally, K maps W to W,
so D_K preserves N. ∎

This is Berglund's decomposition h^Σ = q·h^der (§7, Prop. 5.2), with q acting as 1/N.

**Corollaries.**
- (a) K̂² = D_K²/N² = D_{K²}/N² = 0. The square of the odd derivation D_K is the derivation
  D_{K²}, which is 0.
- (b) K̂î = 0, because î lands where n = 0.
- (c) p̂K̂ = 0, because p̂ kills every monomial with a W-factor.
- (d) [∂̂, K̂] = D_{[∂,K]}/N = D_{1−ip}/N = 1 on n ≥ 1, and 0 on n = 0. So
  1 − îp̂ = ∂̂K̂ + K̂∂̂, which is P2's SDR on Ŝ.
- (e) K̂∂̂K̂ = D_K(N − D_K∂̂)/N² = K̂.

Corollaries (a) and (e) make P2's replacement K̂ ↦ K̂∂K̂ a no-op. The check confirms Lemma 1
(K̂·N = D_K) on every monomial through arity 4.

## 4. Sym² and Sym³

These two arities are what the item asked for first. They also show where the weights matter.

**K̂ on Sym².**
K̂(x₁x₂) = ½ Kx₁·(x₂ + ipx₂) ± ½ (x₁ + ipx₁)·Kx₂.
- For x₁ ∈ W and x₂ ∈ H this is Kx₁·x₂, which is D_K/1.
- For x₁, x₂ ∈ W it is ½(Kx₁·x₂ ± x₁·Kx₂), which is D_K/2.

**i_δ on Sym² and Sym³.** Write g₁ = i and g₂(b₁b₂) = −Kℓ₂(ib₁, ib₂).
- On Sym²: i_δ(b₁b₂) = ib₁·ib₂ − K̂ℓ₂(ib₁, ib₂) = g₁b₁·g₁b₂ + g₂(b₁b₂). This is (2.1) for
  m = 2.
- On Sym³, start from δî(b₁b₂b₃) = Σ_{pairs} ±ℓ₂(ib_a, ib_b)·ib_c + ℓ₃(ib₁, ib₂, ib₃).
  - Every monomial y·ib_c has at most one W-factor (y_W), so K̂ acts as D_K and
    −K̂δî = Σ ±g₂(b_ab_b)·g₁b_c − Kℓ₃(i, i, i).
  - Applying −K̂δ once more gives −Σ ±Kℓ₂(g₂(b_ab_b), ib_c).
  - So i_δ = (2.1) with g₃ = −K(ℓ₃(i,i,i) + Σ ±ℓ₂(g₂, i)).
- The weights 1/N first matter for i_δ on Sym⁴, at the term y·g₂(b₃b₄). It has two
  W-factors, so K̂ contributes ½·Ky·g₂ (Kg₂ = 0 since K² = 0). The two choices of merged block
  then add to 1 (§5, Prop A).

**p_δ on Sym² and Sym³.**
- On Sym², p_δ = p̂ − p̂δK̂. The correction lands in Sym¹, so the coalgebra condition is
  automatic.
- Sym³ is the first real test, and it is where the symmetrized condition of card 193 fails.
  Take x₁, x₂ ∈ W and h ∈ H. Then K̂(x₁x₂h) = ½(Kx₁·x₂h ± x₁·Kx₂·h).
  - The Sym² part of −p̂δK̂(x₁x₂h) keeps only the terms whose untouched factor is h, since p
    kills W. It is −½ p(ℓ₂(Kx₁, x₂) ± ℓ₂(x₁, Kx₂))·ph.
  - The coalgebra condition asks for q₂(x₁x₂)·ph, where q₂ = −pℓ₂K̂ on Sym². That is the same
    −½ coefficient, because h does not count in N.
  - With weight 1/m in place of 1/N, this would read 1/3 against 1/2. That is the
    "1/3 against 1/2" of card 193, which is a different identity.
- The other cases at Sym³ are:
  - one W-factor (weight 1 on both sides);
  - no W-factor (K̂ = 0);
  - three W-factors (both sides vanish, since p kills W).

## 5. All arities

**Prop A (i_δ is a coalgebra map).** Let G be the coalgebra map (2.1) with corestriction g
given recursively by g₁ = i and g_m = −K·pr₁δG on Sym^m for m ≥ 2. The right side only
involves g_{<m}, because δ has no linear part. Then i_δ = G.

*Proof.* i_δ is the unique solution of F = î − K̂δF. For uniqueness, induct downward on the
output arity: δ lowers arity and K̂ preserves it. So it suffices to show K̂δG = î − G.

*Step 1: expand δG.* Since δ is the coderivation with corestriction ℓ,
δ(y₁⋯y_n) = Σ_{S, |S|≥2} ±ℓ(y_S)·y_{S^c}. Apply this to (2.1) and merge the blocks in S into
one block M. The result is

    δG(b) = Σ_{partitions π'} Σ_{M∈π', |M|≥2} ± y_M · Π_{B∈π', B≠M} g(b_B),
    y_M = pr₁δG(b_M),   so  K y_M = −g(b_M)  by the recursion.

*Step 2: locate the factors.* g(b_B) lies in H when |B| = 1, and in L = im K when |B| ≥ 2.

*Step 3: apply K̂ to one term.* Let k(π') be the number of blocks of π' with at least 2
elements.
- In y_M·Π, the factors other than y_M contribute k(π') − 1 W-factors, all in L.
- y_M = y_H + y_W contributes 0 or 1 more.
- D_K kills H and L, so only Ky_W survives. By Lemma 1,
  K̂(y_M·Π) = (1/k(π'))·Ky_M·Π = −(1/k(π'))·Π_{B∈π'} g(b_B).

*Step 4: sum over M.* For fixed π' there are k(π') choices of M, so the weights add to 1 when
k(π') ≥ 1. Hence

    K̂δG(b) = −Σ_{π' with a block of size ≥ 2} Π g(b_B) = −(G(b) − î(b)).  ∎

Prop A uses only SDR3, Lemma 1, and the absence of a linear part in δ. It does not use
(∂+δ)² = 0. The recursion g_m = −K·pr₁δG is the tree formula for the ∞-inclusion: the same
i_∞ as in the homotopy transfer theorem. By Berglund's Theorem 1.7 (§7), the structure on the
inclusion does not depend on the choice of homotopy.

**Lemma 2.** p_δK̂ = 0.

*Proof.* p_δK̂ = p̂K̂ + Σ_{k≥1} p̂(−δK̂)^{k−1}(−δ)K̂K̂ = 0, by Corollaries (a) and (c). ∎

**Prop B (p_δ is a coalgebra map).** Write P = p_δ. It satisfies P = p̂ − PδK̂. Let Q be the
coalgebra map with corestriction q = pr₁P. Then P = Q.

*Proof.* Induct on the input arity n. For n ≤ 1 the claim is clear (P = p on Sym¹). Assume
P = Q on Sym^{<n}, and take x ∈ Sym^n. Since pr₁Px = q(x) = pr₁Qx, by §2 it suffices to show
Δ̄Px = (Q⊗Q)Δ̄x.

*Case N(x) = 0.* Then x ∈ Sym(H), K̂ vanishes on Sym(H), and P = p̂ there. Since p̂ is a
coalgebra map and Δ̄x ∈ Sym(H) ⊗ Sym(H), the claim holds.

*Case N(x) = ν ≥ 1 (x an eigenvector of N).* Here p̂x = 0, so

    Px = −PδK̂x = −(1/ν)·QδD_K x,

because δD_K x has arity < n. Q is a coalgebra map, and δ and D_K are coderivations, so

    Δ̄Px = −(1/ν)(Q⊗Q)(δ⊗1 + 1⊗δ)(D_K⊗1 + 1⊗D_K)Δ̄x.

Write Δ̄x = Σ a⊗b with a, b eigenvectors of N, so N(a) + N(b) = ν, and both of arity < n.

- *Cross terms.* They vanish, because QD_K a = 0. Indeed, D_K a = 0 if N(a) = 0. Otherwise
  QD_K a = PD_K a = N(a)·PK̂a = 0 by Lemma 2. The same holds for b.
- *Diagonal terms.* QδD_K a = PδD_K a = N(a)·PδK̂a = N(a)(p̂a − Pa). Here N(a)·p̂a = 0 in both
  cases (N(a) = 0, or p̂a = 0).

So the bracket equals −Σ (N(a) + N(b))·Qa⊗Qb = −ν(Q⊗Q)Δ̄x, and Δ̄Px = (Q⊗Q)Δ̄x. ∎

**Prop C (∂_B^δ is a coderivation).**
- ∂_B^δ = p̂(∂̂ + δ)i_δ, because p̂∂̂i_δ = ∂̂_B p̂i_δ = ∂̂_B, using p̂i_δ = p̂î = 1 (Lemma 1 (c)).
- (∂̂ + δ)i_δ is an (i_δ, i_δ)-coderivation: Prop A together with ∂̂ + δ being a coderivation.
- Hence Δ∂_B^δ = (p̂(∂̂+δ)i_δ ⊗ p̂i_δ + p̂i_δ ⊗ p̂(∂̂+δ)i_δ)Δ = (∂_B^δ ⊗ 1 + 1 ⊗ ∂_B^δ)Δ. ∎

**What is used where.**
- Props A, B and C use SDR1–3, char 0 and ℓ₁-free δ. They do not use (∂+δ)² = 0.
- That hypothesis enters only through the HPL's chain-map conclusions:
  - (∂_B^δ)² = 0;
  - (∂̂+δ)i_δ = i_δ∂_B^δ;
  - ∂_B^δ p_δ = p_δ(∂̂+δ).
- With them, i_δ and p_δ are L∞-morphisms and ∂_B^δ is the transferred L∞-structure.
- K_δ is a homotopy, not a morphism (card 193, Differences 3). By Berglund's theorem it is a
  "C-structure on h" (a coalgebra homotopy of the perturbed contraction), but it is not an
  L∞-morphism.

**Numerical cross-check.** `hpl_coalgebra.py` checks the following, by exact rationals with
generic conjugated retracts:

| Check | Range |
|---|---|
| Lemma 1 (K̂·N = D_K) | arity 4 |
| Lemma 2 (p_δK̂ = 0) | arity 4 |
| Prop A (i_δ equals the tree-recursion map) | arity 4 |
| coalgebra property of p_δ | arity 4 |
| coderivation property of ∂_B^δ | arity 4 |

The tables above are for the 2-dimensional non-abelian 𝔤. For sl₂ every check runs to arity 3.
All checks pass. For example, i_δ − î has 224 non-zero Sym⁴ → Sym² terms, so the identities are
not trivial.

## 6. The completion

P2 uses the product Ŝ = Π_m Sym^m. On a product, i_δ sums contributions from inputs of
arbitrarily high arity into a fixed output arity. In P2 every ℓ_k carries ϰ^{k−1}, so each
coefficient of ϰ is a finite sum. The proofs above are identities between such finite sums, so
they hold coefficientwise in ϰ.

This is the same convention as card 190 (`hatPerturbed`, the product over m, coefficientwise
in κ).

The coalgebra half needs more than the chain-map half (round of 9 December, item 3; card 198,
Differences 5):
- **The coproduct.** On Π_m Sym^m the unshuffle coproduct leaves the algebraic tensor product.
  For one even generator x, s = Σ_m x^m has Δ(s) with (p, q)-coefficient C(p+q, p) (the Pascal
  matrix, of infinite rank). So Π_m Sym^m is a coalgebra only for the completed tensor product
  Π_{p,q} Sym^p ⊗ Sym^q, or coefficientwise in ϰ.
- **Local nilpotence.** At ϰ = 1, (K̂δ)ⁿ s can be non-zero for every n when s has components in
  unboundedly many arities, so the operator argument of Props A–C (which uses ∃n, Tⁿx = 0) applies on ⊕_m,
  or on Π_m coefficientwise in ϰ, not on Π_m at ϰ = 1.
P2 states neither convention for the coalgebra claim.

**9 December text and card 208.** P2 now states the convention: the HPL is applied coefficientwise
in ϰ, and each coefficient is a finite computation, because the ℓ_k-component of δ lowers arity
by k − 1 and carries ϰ^{k−1} while K̂, Ŝ(i), Ŝ(p) preserve arity. Card 208
(`HPL/Coefficientwise.lean`) proves this as cone-locality. At (ϰ^n, Sym^m), every HPL output
depends only on the n + 1 components (n′, n + m − n′), n′ ≤ n, through the series terms k ≤ n.
It also builds δ from the ℓ_k on the tensor coalgebra, as an odd coderivation of the ϰ-graded
deconcatenation coproduct, and discharges the local-nilpotence hypotheses on the ϰ-truncated
object. The coproduct point above stands: the coproduct of Π_n Π_m lands in Π_n Π_{p,q}, a
completed tensor product that `CoalgNumber` (algebraic ⊗) does not cover.

## 7. The published source

All statements in this section are checked against the arXiv text of the cited paper unless
marked otherwise.

**Berglund, "Homological perturbation theory for algebras over operads", Algebr. Geom. Topol.
14 (2014) 2511–2548; arXiv:0909.3485v2.** Checked against the arXiv v2 text, not the journal
version, whose numbering is unverified.

This covers P2's construction exactly. The relevant statements:
- **Theorem 1.5 (Transfer theorem; compact form).**
  - Hypotheses: C a connected cooperad, a contraction (f, g, h) of chain complexes
    (Definition 1.1: ∂h = gf − 1, fg = 1, fh = 0, hg = 0, hh = 0), and an Ω(C)-algebra
    structure t on A, that is, "a weight decreasing coderivation perturbation t of C[A]".
  - Formulas: F′ = F Σ(tH)^k, G′ = Σ(Ht)^k G, H′ = H Σ(tH)^k, t′ = F t Σ(Ht)^k G.
  - Conclusion: these make B(A,t) ⇄ B(B,t′) "into a contraction of C-coalgebras", with F′, G′
    morphisms of C-coalgebras and t′ a C-coderivation (Remark 1.6).
  - The homotopy may be taken to be H = C[h̄] for the symmetrization
    h̄^Σ_n = (1/n!) Σ_{σ∈Σ_n} σ⁻¹ h_n σ of h_n = Σ_{p+1+q=n} 1^{⊗p} ⊗ h ⊗ (gf)^{⊗q}, when ℚ ⊆ k.
- **Definition 5.1 and Proposition 5.2.** h^Σ = q·h^der, where h^der is the derivation
  extension of h. The coefficient of a term with k factors gf is Q^n_k = k!(n−1−k)!/n!. These
  are P2's weights r!s!/m!.
- **Theorem 5.4.** h^Σ is a pseudo-derivation. This is the property that makes F′, G′
  coalgebra maps.

**The identification P2 needs.**
1. **Data:** (g, f, h) = (i, p, −K). Berglund's ∂(h) = gf − 1 is SDR2 with h = −K. His
   contraction conditions are SDR1 and SDR3.
2. **Cooperad:** C is the Koszul dual cooperad of Lie, so Ω(C)-algebras are L∞-algebras, and
   "a chain map with an Ω(C)-structure is the same as an O∞-map" (Berglund §1).
   - C[A] = ⊕ C(n) ⊗_{Σ_n} A^{⊗n} is Sym^c(A[1]). The sign representation and the shift give
     P2's Koszul-signed action (card 190).
   - Berglund's coinvariants correspond to P2's symmetric tensors through π_m, ι_m (char 0).
3. **Homotopy:**
   - Under the identification in (2), C[h^Σ] = π_m h_n ι_m = π_m(Σ 1^{⊗p} ⊗ h ⊗ (ip)^{⊗q})ι_m.
     This is P2's K̂ up to the sign of h and the order of the factors.
   - The order does not matter after symmetrization: conjugating by the order-reversing
     permutation swaps the two sides, and Q^n_k depends only on the number of ip-factors.
   - So P2's K̂ is −H. The sign is absorbed in P2's (−K̂δ)^k against Berglund's (Ht)^k.
4. **Perturbation:** t = δ, the coderivation extending Σ_{k≥2} ϰ^{k−1}ℓ_k. It decreases
   weight because δ has no linear part. Then F′ = p_δ, G′ = i_δ, H′ = −K_δ and
   t′ = ∂_B^δ − ∂̂_B.
5. **Completion:** Berglund uses the direct sum C[A] = ⊕ C(n) ⊗_{Σ_n} A^{⊗n}. P2 uses Π_m with
   the ϰ-adic convergence of §6. The identification is coefficientwise in ϰ. This is a step P2
   would have to say; Berglund does not treat the product.

With (1)–(5), Theorem 1.5 is exactly P2's claim for i_δ, p_δ and ∂_B^δ. Its H′ is a
"C-structure on h", not an L∞-morphism.

Berglund also says the structure on the inclusion and the transferred structure do not depend
on the choice of pseudo-derivation, while the structure on the projection does (§1, discussing
Theorem 1.7). So P2's p_δ is specific to P2's K̂, and Theorem 1.5 with the symmetric choice is
the exact match.

**Other candidates.**

| Source | What was checked | Covers P2 exactly? |
|---|---|---|
| Huebschmann, "The Lie algebra perturbation Lemma", arXiv:0708.3977 (Progress in Math. 287, 2010) | Theorem 2.1 and the side conditions (2.3)–(2.5) were read in the arXiv text (first part only) | **No.** The input is a dg Lie algebra (ℓ₂ only). The transferred structure is built through a twisting cochain with recursion τ^j = ½h(Σ[τ^a, τ^b]), not through P2's K̂. The text says that the projection and the homotopy on the CCE coalgebra are in general not compatible with the coalgebra structures. It gives i_∞ (as τ̄), not P2's p_δ. |
| Huebschmann–Kadeishvili 1991 (Math. Z. 207) | not checked (no text) | **No, unverified.** From memory it concerns A∞ and the tensor coalgebra, not Sym. |
| Loday–Vallette, *Algebraic Operads*, Ch. 10 (Homotopy Transfer Theorem, Thm 10.3.x) | not checked (no text) | **Partly, unverified.** From memory: the HTT with tree formulas for the transferred structure and for i_∞; this is our Prop A recursion. The formula for p_∞ depends on the homotopy, so it matches P2's p_δ only with Berglund's choice. The exact theorem numbers and the p_∞ formula were not checked. |
| Cattaneo2026 (P2's citation) | not in the repository | Unverified. P2 identifies i_δ, p_δ with Cattaneo–Mnev's maps without argument (card 193). |

## 8. Minimal wording for P2

P2 needs only a justification and a corrected list. Proposed replacement for "and the
perturbed data $i_\delta,p_\delta,K_\delta$ it returns are the $L_\infty$-morphisms of
\cite{Cattaneo2026}":

> "… and the perturbed $i_\delta$, $p_\delta$ it returns are $L_\infty$-morphisms,
> $\partial_B^\delta$ is the transferred $L_\infty$-structure, and $K_\delta$ is the
> perturbed homotopy: $\hat K$ is Berglund's symmetrized tensor-trick homotopy, a
> pseudo-derivation \cite[Def.~5.1, Prop.~5.2, Thm.~5.4]{Berglund2014}, so
> \cite[Thm.~1.5]{Berglund2014} applies (coefficientwise in $\varkappa$)."

Optional:
- **On the replacement.** Drop "after replacing $\hat K$ by $\hat K\,\partial\,\hat K$ if
  necessary to secure $\hat K^{2}=0$". Under Def SDR, K̂² = 0 already, and K̂∂K̂ = K̂ (§3,
  Corollaries (a), (e)).
- **On card 185.** "The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
  $\hat K^2=0$" stays as card 185 found it. p_δ i_δ = 1 uses K̂² = 0, and so does the coalgebra
  property of p_δ (Lemma 2). That is harmless here, since K̂² = 0 holds.

## 8.1 Combined replacement for P2 §6.6.1 (8 December)

One replacement covering the K̂ ↦ K̂∂K̂ clause, the K̂² sentence and the L∞ clause. P2's K̂
already has K̂² = 0 and K̂∂K̂ = K̂ (Lean: `SDR.khat_sq`, `SDR.khat_d_khat`, `SDR.hatK_eq_khat`,
card 198), so the replacement goes and the K̂² sentence says what K̂² = 0 is used for.

(1) In the displayed statement, replace "…, form a strong deformation retract of
$\hat S(A[1])$ onto $\hat S(B[1])$, after replacing $\hat K$ by $\hat K\,\partial\,\hat K$ if
necessary to secure $\hat K^{2}=0$ \cite{LambeStasheff1987}." by

> "…, form a strong deformation retract of $\hat S(A[1])$ onto $\hat S(B[1])$
> \cite{LambeStasheff1987,Berglund2014}."

(2) Replace "The replacement $\hat K\mapsto\hat K\partial\hat K$ preserves these identities and
yields $\hat K^{2}=0$. The perturbed $i_\delta$, $p_\delta$ and $\partial_B^\delta$ do not use
$\hat K^{2}=0$, which only $K_\delta$ requires." by

> "No replacement of $\hat K$ is needed. Let $N$ and $D_K$ be the coderivations of
> $\hat S(A[1])$ extending $\id-ip$ and $K$; on $\mathrm{Sym}^{m}$, $N$ counts the factors in
> $\ker p$. Then $\hat K=D_K N^{-1}$ on the image of $\id-\hat S(ip)$ and $\hat K=0$ on the
> image of $\hat S(ip)$. Since $K^{2}=0$, $D_K^{2}=0$, and $D_K$ commutes with $N$, while
> $\partial D_K+D_K\partial=N$ by \eqref{eq:SDR2}; hence $\hat K^{2}=0$ and
> $\hat K\partial\hat K=\hat K$. That the perturbed $i_\delta$, $p_\delta$ are chain maps,
> $(\partial_B^\delta)^{2}=0$, and $K_\delta$ is a homotopy (SDR2) does not use $\hat K^{2}=0$; the identities $p_\delta i_\delta=\id$,
> $\hat K i_\delta=0$ and $p_\delta\hat K=0$, and with them the side conditions of $K_\delta$,
> do."

(3) Replace "and the perturbed data $i_\delta,p_\delta,K_\delta$ it returns are the
$L_\infty$-morphisms of \cite{Cattaneo2026}." by

> "and of the perturbed data it returns, $i_\delta$ and $p_\delta$ are $L_\infty$-morphisms,
> $\partial_B^\delta$ is the transferred $L_\infty$-structure, and $K_\delta$ is the perturbed
> homotopy: $\hat K$ is the symmetrized tensor-trick homotopy, a pseudo-derivation
> \cite[Def.~5.1, Prop.~5.2, Thm.~5.4]{Berglund2014}, so \cite[Thm.~1.5]{Berglund2014}
> applies, coefficientwise in $\varkappa$."

Bibitem:

```latex
\bibitem{Berglund2014}
A.~Berglund, \emph{Homological perturbation theory for algebras over operads},
Algebr. Geom. Topol. \textbf{14} (2014), no.~5, 2511--2548,
doi:10.2140/agt.2014.14.2511; arXiv:0909.3485.
```

The volume, year and arXiv number were checked against arXiv v2; the issue number, pages and
DOI are from memory (no network access to the journal page) and should be checked before
submission. `\cite{Cattaneo2026}` stays in P2 for everything else it supports (Def SDR, the HPL
Lemma 3.2, the propagator, the BV pushforward, Rem CM-notation); only this sentence loses it.

## 9. What is not done

- **Lean (card 198).** Formalized: Lemma 1 and Corollaries (a)–(e) on Sym^m for P2's K̂ as
  written, every arity (`HPL/NumberOp.lean`); Props A–C for an abstract coalgebra with a number
  operator (`SDR.CoalgNumber`), every arity, by the operator argument (the defects X, Y are
  fixed by a locally nilpotent map up to sign), and every field of `CoalgNumber` componentwise
  for P2's data on A^{⊗p} ⊗ A^{⊗q} (`HPL/CoalgTransfer.lean`). Not formalized:
  - assembling the components into one coalgebra on ⊕/Π_m Sym^m (one `CoalgNumber` instance);
  - ~~the arity-k coderivations of the ℓ_k~~ built in card 208 (`coder`, `deltaL`) on the tensor
    coalgebra, with the odd-coderivation identity for deconcatenation (`deltaL_coder`), and the
    local-nilpotence conditions derived on the ϰ-truncated object (`iδ_coalg_ϰ` etc.). Still not
    done: the restriction to Sym with the unshuffle coproduct, and a completed tensor product
    for Π_n Π_m (card 208, Differences 4).
  - Both were attempted in the round of 9 December and stalled (§6 and card 198, Differences 5):
    there is no instance on Π_m at ϰ = 1, and the instance on ⊕_m (or coefficientwise in ϰ)
    needs the arity assembly, the Koszul-signed coderivation extension of each ℓ_k, and a
    re-verification of the hypotheses for the unshuffle coproduct (or a transport along
    x^m ↦ x^m/m!). That is more than one round's work.
- **Berglund's later sections.** §§9–11 (the coalgebra form, the proof of Theorem 1.5) were not
  read beyond what is quoted above.
- **Not seen:** Loday–Vallette, Huebschmann–Kadeishvili and Cattaneo2026. PDFs would settle the
  "unverified" cells in §7.
