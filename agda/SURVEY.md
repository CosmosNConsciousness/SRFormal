# Stage 8 survey: what the cubical library makes provable

This survey takes the exact statements in `papers/` and agda/cubical **v0.9**, checked with Agda
**2.8.0** under `--cubical --safe --guardedness`. For each item it gives a verdict:
- **from the library**: the library has the result, and only a restatement is needed;
- **new work**: provable here, with an estimate;
- **out of reach**, with the reason.

Nothing below is proved yet, except the library restatement in `SRFormal/Feasibility.agda`.

## Modelling conventions

These conventions hold throughout. They will appear in each card's "Differences" section.

- **No smooth or cohesive structure.** Cubical Agda has no real numbers with their topology, no
  Lie groups, no shape modality Π, and no ∞-toposes or slices. The homotopy type Π U(1) is
  modelled by the circle HIT S¹. Π B U(1) and the shape corner Π Ê_ω are modelled by
  K(ℤ,2) = `coHomK 2` = ∥S²∥₄ (or `EM ℤ 2`). The paper's identifications of these
  shapes are inputs, not theorems here.
- **Identity types are identity types.** P3 reads the obstruction 2-cell in
  Id_{Id_Y(A,A)}(refl, refl). In Cubical Agda this is the type `refl ≡ refl` of 2-loops in Y,
  that is Ω²(Y, A). So the "second-order identity type" statements become statements about
  `typ ((Ω^ 2) Y)` and π₂.
- **Cohomology** is the library's ℤ-cohomology: Hⁿ(X) = ∥X → Kₙ∥₂ (`coHom`), and reduced
  cohomology `coHomRed` for pointed types. The suspension isomorphism is the `Suspension` field
  of the Eilenberg–Steenrod structure `isCohomTheoryZ'` (`Cubical.ZCohomology.EilenbergSteenrodZ`).
  It comes with its naturality.

## The items

### 1. P1 §4.1 — ΩS¹ ≃ ℤ by encode–decode through the universal cover

The paper (§4.1, "Spectral Realization at this level…") says the identification ΩS¹ ≃ ℤ is made
through the universal cover ℝ → U(1). Decode sends n to the n-fold loop, encode reads the winding
off the cover, and encode ∘ decode = id.

**Verdict: from the library.** `Cubical.HITs.S1.Base` has:
- the universal cover as the type family `helix : S¹ → Type` with fibre ℤ;
- `encode` (transport in `helix`) and `winding = encode base`;
- `intLoop : ℤ → ΩS¹`, which is literally loopⁿ (iterated composition with `loop` or `sym loop`);
- `decode`, `decodeEncode`, `windingℤLoop : winding (intLoop n) ≡ n` (encode ∘ decode = id),
  `ΩS¹Isoℤ`;
- the homomorphism laws `intLoop-hom` and `winding-hom`.

The feasibility file already restates the equivalence with these two maps.

**Restriction:** the cover is the HIT family `helix` (fibre ℤ), not the map ℝ → U(1) of real
numbers. The real line is not available, but its role (the contractible total space) is played by
Σ S¹ helix, which the library's proof uses.

**Estimate:** one card, under an hour.

### 2. P1 Lem two-Z — H̃¹(S¹; ℤ) ≅ H̃²(S²; ℤ) by suspension, and π₂(K(ℤ,2)) ≅ ℤ

The lemma reads: π₀(Gau(P)) ≅ H̃¹(S¹; ℤ) ≅(Σ) H̃²(S²; ℤ) ≅ π₂(Π Ê_ω).

- **H̃¹(S¹) ≅ H̃²(S²) by suspension: from the library.** This is the `Suspension` equivalence of
  `isCohomTheoryZ'` at n = 1, A = S¹, with S² = Susp S¹ definitionally (`S₊ 2 = Susp (S₊ 1)`).
  Each side is ≅ ℤ: `Hⁿ-Sⁿ≅ℤ` for unreduced cohomology, and reduced and unreduced agree in
  positive degree (`coHomGr≅coHomRedGr`, or a short argument). **New work, small:** check that the
  composite ℤ ≅ H̃¹(S¹) ≅ H̃²(S²) ≅ ℤ is the identity (or ±id). The library builds `Hⁿ-Sⁿ≅ℤ` from
  its own suspension isomorphism. To match it with the Eilenberg–Steenrod `Suspension`, chase a
  generator (about half a day).
- **π₂(K(ℤ,2)) ≅ ℤ: new work, small.** Use `Kn≃ΩKn+1` twice (ΩK₂ ≃ K₁ and ΩK₁ ≃ ℤ, with
  K₁ = ∥S¹∥₃ ≃ S¹), with the group structure from `Kn→ΩKn+1-hom`. Alternatively, truncation
  preserves π₂, together with `πₙSⁿ≅ℤ` (`Cubical.Homotopy.Group.PinSn`). About half a day.
- **[S², K(ℤ,2)]_* ≅ H̃²(S²): new work, small.** By definition reduced cohomology is the set
  truncation of pointed maps, and Map_*(S², K₂) ≃ Ω²K₂ because S² is a suspension.
- **The left-hand identification π₀(Gau(P)) ≅ H̃¹(S¹): out of reach** in the paper's form.
  Gau(P) is the smooth gauge group of a principal U(1)-bundle. Its homotopy form, with S¹ for U(1),
  is item 3.

### 3. P1 eq. u1-shape and Lem large-gauge-charge, homotopy form

- **U(1) ≃ K(ℤ,1) as a homotopy type: out of reach as stated, modelled.** The paper's U(1) is
  the Lie group, and "U(1) ≃ K(ℤ,1)" is a statement about its shape, which needs the real
  numbers and the shape modality. What is provable (**from the library**) is S¹ ≃ K(ℤ,1):
  - K₁ = ∥S¹∥₃ ≃ S¹, because S¹ is a groupoid (`isGroupoidS¹`);
  - S¹ is 1-truncated with ΩS¹ ≃ ℤ (item 1);
  - `EM ℤ 1` ≃ S¹ via `EM₁ ℤGroup`, with `ΩEM₁Iso`.
- **π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹; ℤ) ≅ ℤ: from the library.** H¹(S¹) is defined as ∥S¹ → K₁∥₂
  (`coHom 1 (S₊ 1)`), so the first isomorphism is the definition. The second is `H¹-S¹≅ℤ`. The
  winding reading, that a map S¹ → S¹ goes to its degree, is **new work, small** (about half a
  day): identify ∥S¹ → S¹∥₂ ≅ ℤ by the winding of `cong f loop` after basing.
- **Eq. u1-shape** (Ω^∞ Π Ê_ω ≃ B(Π U(1)) ≃ B²ℤ ≃ K(ℤ,2), Π Ê_ω ≃ Σ²Hℤ): **out of reach** in its
  shape and spectrum parts. The library has prespectra and spectra
  (`Cubical.Homotopy.Prespectrum`, `Spectrum`), but not Π, Ω^∞ of Ê_ω, or the smooth stack.
  Only the homotopy-type part is provable (**new work, small**):
  - B(S¹) ≃ K(ℤ,2), in the form ΩK₂ ≃ S¹;
  - the comparison of `EM ℤ 2` with `coHomK 2`, if both models are used.

### 4. P3 Lem 3.1 — π₀(G) ≅ π_{k+1}(B^{k+1}G) for a discrete group G; G = ℤ, k = 1

The lemma: the truncation of the shape corner is the iterated delooping B^{k+1}E of the discrete
obstruction group, and the canonical iterated-delooping isomorphism π₀(E) → π_{k+1}(Π Ê_ω) places
[η] in π_{k+1}.

- **The isomorphism E ≅ π_{k+1}(K(E, k+1)) for an abelian group E: new work, medium.** Iterate
  `Iso-EM-ΩEM+1` (`Cubical.Homotopy.EilenbergMacLane.Properties`, for any `AbGroup`) k+1 times to
  get Ω^{k+1} K(E, k+1) ≃ E. Then show this is a group isomorphism, using the library's
  homomorphism lemmas for `EM→ΩEM+1`. The library has no ready-made "πₙ(K(G,n)) ≅ G". About 1–2
  days.
- **k = 0, any group (non-abelian allowed): from the library.** π₁(B G) ≅ G is `ΩEM₁Iso` for
  `EM₁ G`.
- **G = ℤ, k = 1: new work, small.** It is item 2's π₂(K(ℤ,2)) ≅ ℤ.
- **The hypothesis that the truncation of the shape corner is B^{k+1}E** (the halting
  condition, P1 §2.4.4): **out of reach** as a theorem. It is a condition on Ê_ω in an
  ∞-topos. Here it becomes a hypothesis: the corner is taken to be K(E, k+1).
- **Correction to note.** For k ≥ 1, B^{k+1}G exists only for abelian G. The paper's E is
  abelian at every stage it treats (Thm 4.6 assumes it), so the statement holds with "discrete
  abelian group" for k ≥ 1.

### 5. P3 Thm 3.5 at U(1) — the class equation [σ] = Σ(g*u) = (Σg)*ε*ι = [η]_O

Step 2 of the proof is the evaluation (eq. sigma-equals-eta):

[σ] = Σ(g*u) = (Σg)*Σu = (Σg)*ε*ι = [η]_O.

Here:
- g : X → U(1) represents the charge n, and u ∈ H¹(K(ℤ,1)) is the fundamental class;
- ε : ΣK(ℤ,1) → K(ℤ,2) is adjoint to K(ℤ,1) ≃ ΩK(ℤ,2);
- ι ∈ H²(K(ℤ,2)) is the fundamental class.

Steps 2′ and 3 are the group law in π₂: n + (−n) = 0, so η̄ · σ⁻¹ ≃ refl_refl.

**Verdict: new work, medium** (about 2–3 days), with X = S¹ and U(1) modelled by S¹ ≃ K₁:
- define u ∈ H¹(K₁) and ι ∈ H²(K₂) as the classes of the identity maps;
- define ε : Susp K₁ → K₂ from `Kn→ΩKn+1` (the library's `suspΩFun` is exactly this
  construction);
- prove ε*ι = Σu, unfolding the `Suspension` equivalence, which is built from the same
  `Kn→ΩKn+1`;
- naturality of suspension gives Σ(g*u) = (Σg)*Σu. The library proves this naturality (the
  second component of `Suspension`);
- conclude [σ] = [η]_O for every g : S¹ → K₁, and that a g of winding n gives n under
  H̃²(S²) ≅ ℤ;
- Steps 2′ and 3 (σ⁻¹ has class −n, and the composite 2-loop is homotopic to refl) are then
  small. In the identity type they are `rUnit`/`rCancel`-style path algebra: the composite
  `η̄ ∙ sym σ` is refl once η̄ = σ.

**Out of reach:** the reading of [η] as the Beck–Chevalley 2-cell of the tower. That
[η]_O := (ε ∘ Σg)*ι *is* the obstruction of the causal transition is a definition about the
∞-topos. Here it is taken as the definition.

### 6. P3 Thm 4.1 at U(1) — Charge-as-Witness via D^cpt = S² = ΣS¹

The theorem states:
- Φ : ℤ → π₂(K(ℤ,2)), n ↦ [degree-n pointed map S² → K(ℤ,2)];
- Φ(n) is a term of Id_{Id_{K(ℤ,2)}(*,*)}(refl, refl);
- Φ is a group isomorphism, with Φ(−n) = −Φ(n) and Φ(n) + Φ(−n) = 0.

**Verdict:**
- **The homotopy-theoretic content: new work, small to medium** (about 1–2 days, mostly shared
  with item 2):
  - define Φ(n) as the class of n · ∣–∣ : S² → ∥S²∥₄ (or via the loop iso);
  - show it lies in `typ ((Ω^ 2) (coHomK-ptd 2))`;
  - show Φ is a group isomorphism ℤ ≅ π₂(K₂);
  - Φ(−n) = −Φ(n) and the trivial composite follow from the homomorphism property.

  S² = ΣS¹ is definitional for `S₊ 2`, and Map_*(ΣS¹, K) ≃ Map_*(S¹, ΩK) is the library's
  suspension–loop adjunction.
- **Map_c(D, K(ℤ,2)) ≃ Map_*(D^cpt, K(ℤ,2)) and D^cpt ≅ S²: out of reach.** These are
  point-set statements about the open causal diamond D ≅ ℝ², compactly supported maps and the
  one-point compactification. Cubical Agda has no ℝ² with its topology. The theorem would start
  from Map_*(S², K₂).

### 7. P3 Prop 2.5 (Pre-Spectral Identity Type Defect), Thm 4.6, Cor 4.8

- **Prop 2.5, mathematical part: new work, small, once item 2 is done.**
  - Id_{Id_Y(A,A)}(refl, refl) is a group isomorphic to ℤ for Y = K(ℤ,2);
  - refl_refl has class 0;
  - the class cancelling n is −n.

  **Out of reach:**
  - [η]_O = n as the class produced by the causal transition (a definition about the tower);
  - "the tower data alone supply no term of class −n". This is a claim about what the tower's
    data construct, not a mathematical statement of the type theory, so there is nothing to
    formalize. Every class −n is inhabited in Ω²K₂.
- **Thm 4.6 (Charge-as-Witness, single-stage general case).**
  - **The Eilenberg–MacLane part: new work, medium** (it is item 4). For any abelian group E and
    k ≥ 1: Ω^{k+1} K(E, k+1) ≃ E and π_{k+1}(K(E, k+1)) ≅ E as groups, and Φ : E → π_{k+1}(K(E,k+1))
    is a group isomorphism with a trivial bidirectionality composite. The open (k+1)-region
    D_{k+1} compactifying to S^{k+1} is out of reach, as in item 6.
  - **Out of reach:**
    - G a connected Lie group, (k−1)-connected with π_k(G) ≅ E;
    - the charge [X, G] ≅ π_k(G) for Π X ≃ S^k (free = based homotopy for a connected H-space is
      provable for an abstract H-space type, but G as a Lie group is not available);
    - the Postnikov-stage map G → K(E, k);
    - triviality of P.

    With G replaced by an abstract pointed connected H-space type with π_k ≅ E, most of this
    becomes **new work, large** (about 1–2 weeks). It needs H-space theory, partly present in
    `Cubical.Homotopy.HSpace`, and truncation and connectivity lemmas.
- **Cor 4.8 (Structural Verification of the Tower): out of reach as stated.** It quantifies over
  every level of the tower and uses the halting condition. Its per-level content is Thm 4.6's
  EM part.

## Summary

| Item | Verdict | Estimate |
|---|---|---|
| 1. ΩS¹ ≃ ℤ by encode–decode (P1 §4.1) | from the library | < 1 hour |
| 2a. H̃¹(S¹) ≅ H̃²(S²) by suspension (P1 Lem two-Z) | from the library, plus a generator check | ½ day |
| 2b. π₂(K(ℤ,2)) ≅ ℤ; [S², K₂]_* ≅ H̃²(S²) | new work, small | ½ day |
| 2c. π₀(Gau(P)) ≅ H̃¹(S¹) | out of reach (smooth gauge group) | — |
| 3a. U(1) ≃ K(ℤ,1) | out of reach as stated; S¹ ≃ K(ℤ,1) from the library | < 1 hour |
| 3b. π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹) ≅ ℤ, with the winding reading | from the library, plus new work, small | ½ day |
| 3c. eq. u1-shape (Π, Ω^∞, Σ²Hℤ) | out of reach; ΩK₂ ≃ S¹ is new work, small | ½ day |
| 4. Lem 3.1: E ≅ π_{k+1}(K(E,k+1)), E abelian; k = 0 any group; ℤ, k = 1 | new work, medium; k = 0 from the library | 1–2 days |
| 5. Thm 3.5 at U(1): the class equation, Steps 2′–3 | new work, medium; the Beck–Chevalley reading out of reach | 2–3 days |
| 6. Thm 4.1 at U(1): Φ, the 2-loop, the group isomorphism | new work, small to medium; D^cpt ≅ S² out of reach | 1–2 days |
| 7a. Prop 2.5: Ω²K₂ ≅ ℤ, refl ↦ 0, the cancelling class −n | new work, small; the tower claims out of reach | ½ day |
| 7b. Thm 4.6: EM part for any abelian E, k ≥ 1 | new work, medium (shared with 4) | — |
| 7b′. Thm 4.6 with G a Lie group (or an abstract H-space) | out of reach (Lie group); abstract H-space version new work, large | 1–2 weeks |
| 7c. Cor 4.8 | out of reach as stated (tower-wide) | — |

The whole provable part (items 1, 2a–b, 3a–b, the homotopy part of 3c, 4, 5, 6, 7a, and 7b's EM
part) is about 1½–2 weeks of work. Items 4 and 5 are the substantial ones.
