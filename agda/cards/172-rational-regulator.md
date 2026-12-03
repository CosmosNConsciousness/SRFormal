# Card 172 — P2 Main Theorem (iii) at U(1): proved on finitely generated groups, without choice

**Status:** proved on finitely generated groups. The statement dates from Step 8. After the review
of Steps 1–9 the null-homotopy was proved from `QInjective` (Baer's theorem as a module parameter).
By the decisions of 3 December choice is not used anywhere: `QInjective` is removed, and the
null-homotopy is proved for the restriction to every finitely generated group, by explicit
division in ℚ. The fully general case (Baer) is not a target. Checked with
`--cubical --safe --guardedness --cohesion`. No postulates, no choice. The row stays counted, in
the column "restricted form".

**Paper reference:** P2 Thm thm:main (iii): "At the $U(1)$ level the composite of $\regintra$
with the rationalization $K(\mathbb Z,2)\to K(\mathbb Q,2)$ of its target is null-homotopic, in
agreement with \cite[Lem.~3.9]{Shaw2026P1}: the charge lattice $\ker(\Hol)\cong\mathbb Z$ is not
transported by $\regintra$" (unchanged in the version of 2 December 2026).

**Agda files:** `agda/SRFormal/Cohesion/RationalRegulator.agda` (statement),
`agda/SRFormal/Cohesion/RationalRegulatorProof.agda` (proof), `agda/SRFormal/FGExtension.agda`
(the extension by explicit division), `agda/SRFormal/NullCriterion.agda` (the null criterion,
card 174).

## Agda statements

```agda
-- RationalRegulator: for Q : AbGroup and r : AbGroupHom ℤAbGroup Q  (P2: Q = ℚ, r the inclusion)
ratK : EM∙ ℤAbGroup 2 →∙ EM∙ Q 2                       -- K(r, 2)
rationalized-reg : ΓÊ∙ →∙ EM∙ Q 2                       -- reg^intra (card 128), then ʃBU(1)_conn ≃∙ K(ℤ,2), then ratK
MainThm-iii : Type ;  MainThm-iii = rationalized-reg ≡ const∙ ΓÊ∙ (EM∙ Q 2)     -- P2's claim, as a type
rationalized-reg-π₁-target : isContr (π 1 (EM∙ Q 2))
rationalized-reg-π-source : (k : ℕ) → isContr (π (2 + k) ΓÊ∙)     -- card 128

-- FGExtension (no --cohesion)
record SES B E A        -- i : B ↪ E, p : E ↠ A, ker p = im i
Div F = (m : ℕ) (x : F) → Σ[ y ∈ F ] (m+1)·y ≡ x                     -- explicit division
record Cyclic A         -- generator g, order n (0: infinite), every a merely c·g, c·g = c'·g ⇒ c ≡ c' mod n
data FinCyc : AbGroup → Type₁   -- cyc, prod (A ⊕ A'), iso: finite direct sums of cyclic groups
Extends A = ∀ F → Div F → ∀ B E (S : SES B E A) (λ : B → F) → ∥ Σ φ : E → F , φ ∘ i ≡ λ ∥₁
cyclic-extends : Cyclic A → Extends A
prod-extends : Extends A₁ → Extends A₂ → Extends (A₁ ⊕ A₂)
iso-extends : A ≅ A' → Extends A → Extends A'
fincyc-extends : FinCyc A → Extends A          -- the finitely generated case of Baer's theorem
ℚ-div : Div ℚAb                                  -- y = [1/(m+1)]·x
ℤ-cyclic : Cyclic ℤAbGroup ;  ℤ²-fincyc : FinCyc ℤ² ;  pairHom G u v : ℤ² → G

-- RationalRegulatorProof (no QInjective)
rreg : EM₁ (♭U(1)) → EM ℚAb 2                                  -- the rationalized regulator on K(♭U(1),1)
rationalized-reg-factors : (u : ♭ BU1conn) → rationalized-reg u ≡ rreg (K(♭U(1),1) ≃ ♭BU(1))⁻¹(♭ forget u)
rreg-cover-null : (y : EM₁ (♭ℝ)) → rreg (Bp y) ≡ 0ₖ 2
MainThm-iii-fg : (A' : AbGroup) (ψ : A' → ♭U(1)) → FinCyc A'
  → ∥ ((x : EM₁ A') → rreg (Bψ x) ≡ 0ₖ 2) ∥₁
MainThm-iii-torus : (u v : ♭U(1)) → ∥ ((x : EM₁ ℤ²) → rreg (B(pairHom u v) x) ≡ 0ₖ 2) ∥₁
```

## Proof

1. The composite factors through `rreg` : K(♭U(1),1) ≃ ♭BU(1) → K(ℚ,2), u ↦ K(r,2)(h ∣ε u∣), with
   h : ʃBU(1) ≃ K(ℤ,2) (card 108) (`rationalized-reg-factors`).
2. On the cover K(♭ℝ,1) → K(♭U(1),1), `rreg` is null (`rreg-cover-null`): ♭ is natural in crisp
   homomorphisms (card 118), ε is natural, and ʃBℝ is contractible (card 108). The kernel of
   ♭ℝ → ♭U(1) is ♭ℤ (card 107).
3. **Restriction.** For ψ : A' → ♭U(1), pull the cover back: E' = A' ×_{♭U(1)} ♭ℝ, with
   ♭ℤ ↪ E' ↠ A' exact. The null-homotopy of step 2 pulls back along K(E',1) → K(♭ℝ,1).
4. **The divisibility step, by explicit division.** On the kernel, the pulled-back null-homotopy
   gives λ : ♭ℤ → Ω(fibre) ≅ Ω²K(ℚ,2) ≅ ℚ. For A' a finite direct sum of cyclic groups, λ extends
   to E' (`fincyc-extends`): for a cyclic summand with generator g of order n, lift g to ẽ, divide
   λ(n·ẽ) by n in ℚ to get γ, and set φ(i b + c·ẽ) = λ b + c·γ; direct sums are done one summand
   at a time. No choice: the lifts are mere, and the conclusion is a proposition.
5. By the null criterion (card 174), K(A',1) → K(ℚ,2) is null.

## Fidelity audit

| Formal statement | Class | Paper sentence |
|---|---|---|
| `ratK`, `rationalized-reg`, `rationalized-reg-factors` | (b) | "the composite of reg^intra with the rationalization K(ℤ,2) → K(ℚ,2) of its target" |
| `MainThm-iii` | (b) | "is null-homotopic" (P2's claim, as a type; not proved) |
| `MainThm-iii-fg`, `MainThm-iii-torus` | (a) | "is null-homotopic", restricted along K(A',1) → K(♭U(1),1) for every finitely generated A' |
| `fincyc-extends`, `ℚ-div` | (a), supporting | the splitting of the pushed-out extension, on finitely generated groups |
| `rationalized-reg-π₁-target`, `rationalized-reg-π-source` | (c) | the composite is zero on every homotopy group (true of any map of this shape) |

**Non-vacuity.** The conclusion is not automatic. Zero on homotopy groups does not make a map
K(A',1) → K(ℚ,2) null, since H²(K(A',1); ℚ) = Hom(Λ²A', ℚ) need not vanish. At A' = ℤ²
(`MainThm-iii-torus`, any two classes u, v ∈ ♭U(1)) it is ℚ, and the map is null because the
extension it comes from is abelian and splits after ⊗ℚ. For cyclic A' the conclusion is automatic
(H²(K(ℤ/n,1); ℚ) = H²(S¹; ℚ) = 0). No module parameter beyond those of card 128.

## Not a target: the fully general case (Baer)

`MainThm-iii` itself is the case A' = ♭U(1) with ψ the identity. ♭U(1) is not finitely generated,
and the extension step needs a homomorphism ♭ℝ → ℚ with 1 ↦ 1. That is Baer's theorem (divisible
groups are injective; Zorn's lemma), and no choice-free version exists: in Solovay's model of ZF + DC every additive map ℝ → ℚ is
continuous, hence 0. By the decisions of 3 December this
case is not a target and choice is not added as a parameter.

## Differences from the paper

1. **Restricted to finitely generated groups.** The paper's claim is on all of ♭U(1); this card
   proves it after restriction to every finitely generated A' → ♭U(1), with "finitely generated"
   in its constructive form, a finite direct sum of cyclic groups (classically equivalent, by
   the structure theorem).
2. **r is any homomorphism ℤ → ℚ.** The cubical library has ℚ as a commutative ring but no
   homomorphism ℤ → ℚ. The theorem holds for every r, so in particular for the inclusion.
3. **Merely null.** The null-homotopy is a mere existence. "Null-homotopic" in the paper is a
   property, so this is the paper's claim.

History: statement 2026-12-02; finitely generated proof without choice, decisions of 3 December.

**Sign-off:** ☒ approved — 2026-12-02
