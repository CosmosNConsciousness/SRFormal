# Card 75 — Plaquette holonomy and the discrete Maurer–Cartan expression

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.4, Prop "Plaquette holonomy and the discrete Maurer–Cartan expression"
(prop:bch), eqs. (bch), (discrete-MC). Stage 7 brief, item f.

**Lean file:** `SRFormal/HDA/BCH.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

The truncated setting (`SRFormal/HDA/BCH.lean`): an associative K-algebra R, made a Lie
algebra by the commutator [x, y] = xy − yx. The edge values lie in a K-submodule N ⊆ R whose triple
products vanish: x(yz) = 0 for x, y, z ∈ N. An example is A = εA_μ with ε³ = 0, in the truncated
power series R₀[ε]/(ε³). There expT x = 1 + x + ½x² and logT u = (u − 1) − ½(u − 1)², and
O(A³) = 0 exactly.

## Paper statement (plain language)

For a 2-cube x and A ∈ L¹, the plaquette holonomy U_x = e^{A(a)} e^{A(b)} e^{−A(a')} e^{−A(b')}
satisfies, exactly through second order,
log U_x = ℓ₁(A)(x) + ½ℓ₂(A,A)(x) + ½[A(a) + A(b), ℓ₁(A)(x)] + O(A³).
Here ℓ₁(A)(x) = A(a) + A(b) − A(a') − A(b'), and ½ℓ₂(A,A)(x) = ½([A(a), A(b)] + [A(a'), A(b')]).
F(x) := ℓ₁(A)(x) + ½ℓ₂(A,A)(x) is the discrete Maurer–Cartan expression.

## Lean statements

```lean
def expT (x : R) : R := 1 + x + (2⁻¹ : K) • (x * x)
def logT (u : R) : R := (u - 1) - (2⁻¹ : K) • ((u - 1) * (u - 1))
def q4 (X₁ X₂ X₃ X₄ : R) : R      -- the quadratic part of e^{X₁}e^{X₂}e^{X₃}e^{X₄}
-- below, hN : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * (y * z) = 0, and Xᵢ ∈ N
theorem expT_four : expT X₁ * expT X₂ * expT X₃ * expT X₄ = 1 + (X₁ + X₂ + X₃ + X₄) + q4 X₁ X₂ X₃ X₄
theorem q4_mul (s ∈ N) : s * q4 … = 0 ∧ q4 … * s = 0 ∧ q4 … * q4 … = 0
theorem logT_one_add (hsq hqs hqq) : logT (1 + s + q) = s + q - 2⁻¹ • (s * s)
theorem logT_four [NeZero (2 : K)] :          -- BCH to second order, exactly
    logT (expT X₁ * expT X₂ * expT X₃ * expT X₄) =
      (X₁ + X₂ + X₃ + X₄) + 2⁻¹ • (⁅X₁,X₂⁆ + ⁅X₁,X₃⁆ + ⁅X₁,X₄⁆ + ⁅X₂,X₃⁆ + ⁅X₂,X₄⁆ + ⁅X₃,X₄⁆)

def holonomy (A : P.X 1 → R) (x) : R := expT (A a) * expT (A b) * expT (-A a') * expT (-A b')
def mc (A) : P.X 2 → R := P.d1 A + 2⁻¹ • P.l11 A A                 -- F = ℓ₁(A) + ½ℓ₂(A,A)
theorem l11_self [NeZero (2 : K)] : P.l11 A A x = ⁅A a, A b⁆ + ⁅A a', A b'⁆
theorem bch [NeZero (2 : K)] (A) (hA : ∀ e, A e ∈ N) (x) :
    logT (P.holonomy A x) = P.d1 A x + 2⁻¹ • P.l11 A A x + 2⁻¹ • ⁅A a + A b, P.d1 A x⁆
```

## Differences from the paper

1. **No BCH series in Mathlib.** The statement "exactly through second order … + O(A³)" is
   formalized where the O(A³) remainder is identically zero: the truncated setting above. In that
   setting eq. (bch) holds exactly, with exp and log the second-order truncations. The full BCH
   series is not formalized (`docs/Roadmap.md`). The O(A³) remainder bound in a Banach algebra,
   along the paper's scaling, is card 94 (Stage 9).
2. **𝔤 is the commutator Lie algebra of R.** For a matrix Lie algebra 𝔤 ⊆ 𝔤𝔩_n take
   R = M_n(K)[ε]/(ε³) and N = ε·M_n(K) ⊕ ε²·M_n(K).
3. **ℓ₂ on A is the general bracket-valued ℓ₂ of card 72.** `l11_self` checks the paper's formula
   ℓ₂(A,A)(x) = [A(a), A(b)] + [A(a'), A(b')].
4. **2 ≠ 0 in K** is needed for the ½'s.
5. The remark that the correction is of third order in the lattice spacing under A = εA_μ, with
   ℓ₁(A)(x) = O(ε²), is not formalized.

**Sign-off:** ☒ approved — 2026-11-21
