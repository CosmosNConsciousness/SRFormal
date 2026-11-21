# Card 32 — Strong deformation retracts

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §2 (sec:HPL-background), Def "Strong Deformation Retract", eqs. (SDR1)–(SDR3).
Stage 4 brief, item a.

**Lean file:** `SRFormal/SDR/Basic.lean`

## Paper statement (plain language)

An SDR consists of chain complexes (A, ∂_A) and (B, ∂_B), chain maps i : B → A and p : A → B,
and a degree −1 map K : A → A, with p∘i = id_B (SDR1), id_A − i∘p = ∂_A K + K ∂_A (SDR2), and
K∘i = 0, p∘K = 0, K∘K = 0 (SDR3).

## Lean statements

```lean
variable {R : Type*} [CommRing R] {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

structure SDR (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) where
  i : B →ₗ[R] A
  p : A →ₗ[R] B
  K : A →ₗ[R] A
  dA_sq : dA ∘ₗ dA = 0
  dB_sq : dB ∘ₗ dB = 0
  i_chain : dA ∘ₗ i = i ∘ₗ dB
  p_chain : dB ∘ₗ p = p ∘ₗ dA
  p_i : p ∘ₗ i = LinearMap.id                                  -- (SDR1)
  homotopy : LinearMap.id - i ∘ₗ p = dA ∘ₗ K + K ∘ₗ dA          -- (SDR2)
  K_i : K ∘ₗ i = 0                                              -- (SDR3)
  p_K : p ∘ₗ K = 0
  K_K : K ∘ₗ K = 0

structure Grading (R) (A) where            -- a finite ℤ-grading by complete orthogonal idempotents
  π : ℤ → A →ₗ[R] A
  support : Finset ℤ
  π_eq_zero : ∀ n ∉ support, π n = 0
  sum_π : ∑ n ∈ support, π n = LinearMap.id
  π_comp_π : ∀ m n, π m ∘ₗ π n = if m = n then π n else 0
def Grading.HasDegree (gA gB) (f : A →ₗ[R] B) (k : ℤ) : Prop := ∀ n, f ∘ₗ gA.π n = gB.π (n + k) ∘ₗ f
structure SDR.IsGraded (S : SDR dA dB) (gA gB) : Prop where
  dA_deg : HasDegree dA 1;  dB_deg : HasDegree dB 1
  i_deg : HasDegree S.i 0;  p_deg : HasDegree S.p 0;  K_deg : HasDegree S.K (-1)
```

## Differences from the paper

1. **A complex is its total module with a square-zero differential.** The SDR equations are
   equations of linear maps on the total modules. Degrees are recorded separately: a `Grading`
   is a finite family of degree projections π n, and `SDR.IsGraded` states that ∂ has degree +1,
   i and p degree 0, and K degree −1. Both BV complexes of this stage are proved graded
   (`sdr_isGraded`, `sdrBV_isGraded`, card 40). This form was chosen so that Stage 5 can perturb
   the differential: the perturbed retract is again an `SDR (dA + δ) dB'`.
2. **Modules over a commutative ring.** The paper leaves the coefficients implicit. Stage 4 uses
   R = ℝ.
3. **The differentials are parameters, and their nilpotency is a field.** So an SDR is always
   between complexes.

**Sign-off:** ☐ approved ☐ changes requested
