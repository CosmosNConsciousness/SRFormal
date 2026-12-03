# Card 186 — Φ(n) as the n-fold concatenation of f₁; Thm 4.6 at k = 0; k ≥ 1 forces E abelian

**Status:** proved. Checked with `--cubical --safe --guardedness`. No postulates.

**Paper reference:** P3, text of 2 December. Step 1 of 3 December (quote sync).
- Thm "Charge-as-Witness" (thm:charge-witness), eq. (Phi-explicit), and Thm "Type Evaluation of
  the Physical Witness" (thm:type-evaluation).
- Thm "Charge-as-Witness, single-stage general case" (thm:charge-witness-general), its k = 0
  paragraph.
- Lemma "The shape corner deloops the obstruction group" (lem:delooping-id), last sentence.

**Agda file:** `agda/SRFormal/ChargeConcat.agda`; uses cards 86 (`Witness.agda`, with the new
generic `loopOf-hom`) and 89 (`DeloopingNonAbelian.agda`)

## Paper statements

> "… which sends each charge value $n \in \mathbb{Z}$ to the $n$-fold concatenation of the
> generating $2$-loop $f_1$, the degree-one pointed map $S^2\to K(\mathbb{Z},2)$, a term whose
> class is that of the degree-$n$ map; since $\Omega^2K(\mathbb{Z},2)\simeq\mathbb{Z}$ is discrete,
> the class determines the term: $\Phi(n) := f_1^{\,n}$" (Thm charge-witness)

> "… as a specific element of $\pi_{k+1}$ of the halting stage
> $\tau_{\le k+1}\Pi\hat{\mathbb{E}}_\omega\simeq K(E,k+1)$, where $\Omega^{k+1}K(E,k+1)\simeq E$
> is discrete and the class determines its term." (Thm type-evaluation)

> "At $k=0$, where the comparison is the quotient by a discrete group $E$, abelian or not …, the
> first stage of the shape corner is $\mathbf{B}E\simeq K(E,1)$, and the extracted datum $e\in E$
> is a based loop in $K(E,1)$, a proof term of the first-order identity type
> $\mathrm{Id}_{K(E,1)}(*,*)$. Then $\Phi\colon E\to\pi_1(K(E,1))\cong E$ is the identity of
> groups, and the composite of $e$ with $e^{-1}$ is trivial." (Thm charge-witness-general)

> "The first delooping exists for any group, and further ones require it abelian, so $k\geq1$
> forces the group abelian." (Lemma delooping-id)

In plain language: the 2-loop representing the charge n is f₁ composed with itself n times; its
class is n, and because the 2-loops of K(ℤ,2) form a set, the class pins down the 2-loop. At
k = 0 the extracted datum is a loop in K(E,1), for any group E. And a group that appears as a
second or higher homotopy group is abelian.

## Agda statements

```agda
loopOf-hom : loopOf (g · h) ≡ loopOf g ∙ loopOf h          -- Witness.agda, generic
f₁ : Id²                                                    -- loopOf 1, the degree-one 2-loop
f₁^ : ℤ → Id²                                               -- n-fold concatenation (f₁⁻¹ for n < 0)
Φ-loop≡f₁^ : (n : ℤ) → loopOf n ≡ f₁^ n                     -- Φ(n) := f₁ⁿ
f₁^-class : (n : ℤ) → Ψf ∣ f₁^ n ∣₂ ≡ n                     -- its class is n
class-determines-term : (p q : Id²) → Ψf ∣ p ∣₂ ≡ Ψf ∣ q ∣₂ → p ≡ q
-- for any group E (abelian or not)
Φ₀ : GroupIso E (πGr 0 (BE E))                               -- Φ : E → π₁(K(E,1))
Φ₀-identity : (e : E) → Ψf (Φf e) ≡ e                       -- Φ is the identity of groups
Φ₀-loop : (e : E) → loopOf e ≡ emloop e                     -- the datum is a based loop
Φ₀-cancel : (e : E) → emloop e ∙ emloop (e⁻¹) ≡ refl         -- the composite is trivial
deloop²→abelian : (G : Group) (Y : Pointed) (k : ℕ) → GroupIso G (πGr (suc k) Y)
  → (g h : G) → g · h ≡ h · g                               -- k ≥ 1 forces abelian
```

## Proof

`loopOf` sends a class to its representing loop, through the inverse of Φ and the set truncation.
It is a homomorphism (`loopOf-hom`), because Φ is a group isomorphism and the representing loop of
a class is unique in a set. The n-fold concatenation follows by induction on n. `loopOf 0 ≡ refl`
is the cancellation l = l ∙ l ⇒ l = refl. `class-determines-term` is injectivity of the
set truncation on a set. At k = 0, card 89's π₁(K(E,1)) ≅ E is used for any group E.
`deloop²→abelian` transports commutativity of π_{k+1}, k ≥ 1 (Eckmann–Hilton, `π-comm`),
along the isomorphism.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `Φ-loop≡f₁^`, `f₁^-class` | (a) | "$\Phi(n) := f_1^{\,n}$ … a term whose class is that of the degree-$n$ map" |
| `class-determines-term` | (a) | "since $\Omega^2K(\mathbb{Z},2)\simeq\mathbb{Z}$ is discrete, the class determines the term"; Thm type-evaluation "the class determines its term" |
| `Φ₀`, `Φ₀-identity` | (c): card 89 | "$\Phi\colon E\to\pi_1(K(E,1))\cong E$ is the identity of groups" |
| `Φ₀-loop` | (c): by definition | "the extracted datum $e\in E$ is a based loop in $K(E,1)$" |
| `Φ₀-cancel` | (a) | "the composite of $e$ with $e^{-1}$ is trivial" |
| `deloop²→abelian` | (a) | "further ones require it abelian, so $k\geq1$ forces the group abelian" |
| `loopOf-hom` | supporting | — |

**Non-vacuity.** `f₁` is not `refl`: its class is 1 (`f₁^-class 1`). At k = 0, E ranges over all
groups, including non-abelian ones such as S₃; `Φ₀-cancel` is the group law of π₁(K(E,1)).

## Differences from the paper

1. **At U(1), the corner is K(ℤ,2)** (`K₂`), as on card 86; card 85's re-basing on ʃBU(1)
   carries over.
2. **"Abelian" only for k ≥ 1.** `deloop²→abelian` is stated for a group isomorphic to π_{k+1},
   k ≥ 1, of some pointed type. That is the content of "further ones require it abelian". The
   k = 0 case needs no commutativity (`Φ₀`).
3. **Axioms used:** none (plain HoTT, agda/cubical).

**Sign-off:** ☒ approved — 2026-12-02
