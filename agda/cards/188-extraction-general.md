# Card 188 — The extracted invariant beyond U(1): the new E, and π₀hofib ≅ H² ≅ Hom

**Status:** proved, for every comparison q : BG̃ → BG with ʃBG̃ 2-connected and ʃBG 1-connected,
and every discrete test object K(A,2). Checked with `--cubical --safe --guardedness` (the generic
file); the U(1) instance also uses `--cohesion`. No postulates.

**Paper reference:** P1 §2.4.4 (sec:deloop_detect), text of 2 December. Step 2 of 3 December.

**Agda files:** `agda/SRFormal/ExtractEGeneral.agda` (generic in the nullification ʃ = Null S);
U(1) instance in `agda/SRFormal/Cohesion/ExtractE.agda` (`U1-E≅π₂`, `U1-π₀hofib≅Hom`)

## Paper statements

> "$E\;=\;\pi_0\,\hofib\bigl(\Gamma\etacov_{X_G}\bigr)\;\cong\;H^2\bigl(\Pi\mathbf{B}G;\pi_1G\bigr)\;\cong\;\mathrm{Hom}\bigl(\pi_1G,\pi_1G\bigr)$,
> whose element $\mathrm{id}_{\pi_1G}$ is the universal obstruction to lifting a $G$-bundle along
> $\rho$" (The intrinsic class)

> "In every case $E$ is the lowest homotopy group of the fiber of the comparison and $k$ is its
> degree. The invariant the tower carries forward, in \eqref{eq:halting} and
> Definition~\ref{def:reg-inter}, is $E$, the group of which the class is the identity;
> $\pi_0\hofib\cong\mathrm{Hom}(E,E)$ coincides with it when $E$ is cyclic." (The class of a
> general comparison)

In plain language: for the universal cover of a structure group G, two things are computed. First,
the fiber of the shape of the comparison map is connected, and its first homotopy group, the new
E, is π₂ of the shape of BG (which is π₁ of the shape of G). Second, the set of components of the
homotopy fiber of the cell, at the test object K(A,2), is H²(ΠBG; A) ≅ Hom(π₂ΠBG, A), and with
A = E the obstruction class is the identity.

## Agda statements

```agda
-- generic: S a family of types, ʃ = Null S; q : BG̃ → BG, b₀ = q b̃₀
-- conn̂ : isConnected 4 (ʃ BG̃)   (ʃBG̃ 2-connected)     conn : isConnected 3 (ʃ BG)  (1-connected)
π₁-contr, π₂-contr : isConnected 4 Y → isContr (π 1 Y), isContr (π 2 Y)
ʃq : ʃBG̃∙ →∙ ʃBG∙                                      -- Πq
fibʃq : Pointed                                         -- the fiber of Πq
fibʃq-conn : Conn (typ fibʃq)                           -- connected
E≅π₂ : GroupIso (πGr 1 ʃBG∙) (πGr 0 fibʃq)             -- E := π₁(fib Πq) ≅ π₂ΠBG, k = 1
-- the test object K(A,2), with nK : isNull S (EM A 2)  (P1's Disc K(E,k+1))
restrict : (BG → K) → (BG̃ → K)                         -- the cell (= res q of TowerContexts)
fib≃ : fiber restrict (const k₀) ≃ (ʃBG∙ →∙ EM∙ A 2)
π₀hofib = ∥ fiber restrict (const k₀) ∥₂
π₀hofib≅Hom : Iso π₀hofib (AbGroupHom (πAb ʃBG∙ 0) A)   -- ≅ Hom(π₂ΠBG, A)
π₀hofib≅H²  : Iso π₀hofib (coHom 2 A (ʃ BG))            -- ≅ H²(ΠBG; A)
obstruction↦id : π₀hofib≅Hom obstruction ≡ idGroupHom   -- A = π₂ΠBG: the class ↦ id
-- U(1) (card 108's ʃBU(1) ≃ K(ℤ,2); ʃBR contractible)
U1-E≅π₂ : GroupIso (πGr 1 ʃBU∙) (πGr 0 (fibʃq at Bπ : BR → BU))
U1-π₀hofib≅Hom : Iso π₀hofib (AbGroupHom (π₂ʃBU(1)) ℤ)
```

## Proof

**The new E.** The long exact sequence of Πq (agda/cubical's `πLES`) at π₂ΠBG → π₁(fib):
- it is injective, because its kernel is the image of π₂ΠBG̃ = 0;
- it is onto, because the next map lands in π₁ΠBG̃ = 0.

The fibre is connected: ΠBG̃ is connected, and the loops of ΠBG are connected (ΠBG is 1-connected).

**π₀hofib.**
1. Maps BG̃ → K(A,2) are constant. They are maps ʃBG̃ → K(A,2) (K is S-null), and ʃBG̃ is
   2-connected while K(A,2) is a 2-type, so precomposition with ʃBG̃ → 1 is an equivalence.
2. So the condition f ∘ q ≡ const k₀ becomes f(b₀) ≡ k₀ (evaluation at b̃₀).
3. Maps BG → K(A,2) are maps out of ʃBG. So the fibre is the type of pointed maps
   ʃBG →∙ K(A,2) (`fib≃`), which is a set.
4. Card 177 (`pointed≅`, `H²≅Hom`) identifies that set with Hom(π₂ΠBG, A), and with H²(ΠBG; A)
   (pointed and unpointed classes agree since ΠBG is connected).
5. The fundamental map ΠBG → τ_{≤2}ΠBG ≃ K(π₂, 2) goes to the identity.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `E≅π₂`, `fibʃq-conn` | (a) | "$E$ is the lowest homotopy group of the fiber of the comparison and $k$ is its degree" (k = 1 for the universal cover) |
| `π₀hofib≅H²`, `π₀hofib≅Hom`, `fib≃` | (a) | "$E=\pi_0\hofib(\Gamma\etacov_{X_G})\cong H^2(\Pi\mathbf{B}G;\pi_1G)\cong\mathrm{Hom}(\pi_1G,\pi_1G)$" (the first two isomorphisms, beyond U(1)) |
| `obstruction↦id` | (a) | "whose element $\mathrm{id}_{\pi_1G}$ is the universal obstruction" |
| `U1-E≅π₂`, `U1-π₀hofib≅Hom` | non-vacuity | the U(1) instance (card 124) |

**Non-vacuity.** At U(1) every hypothesis holds without a cited input: ʃBR is contractible, ʃBU(1)
≃ K(ℤ,2) is 1-connected and discrete (card 108).

## Differences from the paper

1. **Hypotheses.** ʃBG̃ is 2-connected (the paper: "Since $\tilde G$ is simply connected,
   $\Pi\mathbf{B}\tilde G$ is $2$-connected") and ʃBG is 1-connected (the paper: "$\Pi\mathbf{B}G$
   is simply connected"); both are taken as hypotheses. At SU(2) → SO(3) they follow from the
   cited closed-manifold shape (cards 175, 176), not instantiated here.
2. **The test object is discrete by hypothesis.** P1's test object is Disc K(E, k+1), discrete by
   construction. Here K(A,2) is assumed S-null. At U(1) this is proved (card 108). For
   A = ℤ/2, discreteness of K(ℤ/2, 2) is not proved, so the SO(3) instance of π₀hofib is not
   stated (E at SO(3) is, card 189).
3. **π₁G is read as π₂ΠBG ≅ π₁ΠG** (card 177's `π₂≅π₁`).
4. **The paper's display names π₀hofib "E".** With the 2 December definition, E is π₁ of the fibre
   (`E≅π₂`) and π₀hofib ≅ Hom(E, E); this card proves both (see Step 1's paper finding).
5. **Generic in the nullification.** The file uses only Null S, so it applies to the ʃ of the
   cohesive layer (`Cohesion/ExtractE.agda` instantiates it) without crisp hypotheses.
6. **Only the universal-cover case of "The class of a general comparison".** The paper's general
   comparison assumes F (k−1)-connected and ΠD' simply connected, and computes
   π₀hofib ≅ H^{k+1}(ΠD, ΠD'; E). This card is the case k = 1 with ΠD' 2-connected, where the
   relative group is H²(ΠD; E). General k and the relative cohesive cohomology are not stated.

**Sign-off:** ☒ approved — 2026-12-02
