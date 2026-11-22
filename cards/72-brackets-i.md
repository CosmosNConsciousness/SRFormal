# Card 72 — Cochains, the Serre-diagonal cup, ℓ₁ and ℓ₂; Thm "The brackets" (i)

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §4.3, Def "The tangent L∞-algebra of the HDA" (def:Linf-HDA), Thm "The
brackets" (thm:brackets) (i), eq. (brackets). Stage 7 brief, item e.

**Lean file:** `SRFormal/HDA/Brackets.lean`

Setting for cards 69–79 (`SRFormal/HDA/`): faces are indexed from 0. `face n i α` with
`i : Fin (n+1)` is the paper's ∂^α_{i+1}, and `α = true` is the back face ∂¹. On a 2-cube x the
edges are a = ∂⁰₂x (`ea`), b = ∂¹₁x (`eb`), a' = ∂¹₂x (`ea'`), b' = ∂⁰₁x (`eb'`), so the two causal
paths from v₀₀ to v₁₁ are (a, b) and (b', a').

## Paper statement (plain language)

L(X, 𝔤) = C^•(X) ⊗ 𝔤, graded with L⁰, L¹, L² the 𝔤-values on vertices, edges and 2-cubes.
ℓ₁ = d_□ ⊗ id, and ℓ₂(α⊗X, β⊗Y) = ½(α⌣β + (−1)^{|α||β|} β⌣α) ⊗ [X, Y], with ⌣ the cubical cup
given by the Serre diagonal. Part (i): ℓ₁² = 0; ℓ₂ is graded antisymmetric; ℓ₁ is a graded
derivation of ℓ₂, which is the Leibniz rule of the cup.

## The cup, defined precisely

The Serre diagonal is Δ(x) = Σ ± ∂⁰_J x ⊗ ∂¹_I x. Written out in total degree ≤ 2, with μ the
pairing of coefficients:
- (f ⌣ g)(v) = μ(f v, g v);
- (f ⌣ α)(e) = μ(f(s e), α e) and (α ⌣ f)(e) = μ(α e, f(t e));
- (f ⌣ γ)(x) = μ(f v₀₀, γ x) and (γ ⌣ f)(x) = μ(γ x, f v₁₁);
- (α ⌣ β)(x) = μ(α a, β b) − μ(α b', β a'), one term for each causal path.

For 𝔤-valued cochains μ is the Lie bracket. Then ℓ₂(u, v) = ½(u ⌣ v − (−1)^{|u||v|} v ⌣ u). On pure
tensors this is eq. (brackets).

## Lean statements

```lean
def src, tgt (e : P.X 1) : P.X 0;  def ea, eb, ea', eb' (x : P.X 2) : P.X 1;  v00, v11
theorem src_ea, tgt_ea, tgt_eb, tgt_eb', vertex_nf      -- the vertex identities of a square
def d0 (f : P.X 0 → M) : P.X 1 → M := fun e => f (tgt e) - f (src e)
def d1 (α : P.X 1 → M) : P.X 2 → M := fun x => α (ea x) + α (eb x) - α (ea' x) - α (eb' x)
theorem d1_d0 (f) : P.d1 (P.d0 f) = 0                                       -- ℓ₁² = 0
def cup00, cup01, cup10, cup11, cup02, cup20                                -- bracket-valued cups
def l00 … l20   -- ℓ₂ = 2⁻¹ • (u ⌣ v − (−1)^{pq} v ⌣ u), e.g. l11 α β = 2⁻¹ • (cup11 α β + cup11 β α)
theorem l00_antisymm : l00 g f = -l00 f g;  l10_antisymm : l10 α f = -l01 f α
theorem l11_symm : l11 β α = l11 α β;       l20_antisymm : l20 γ f = -l02 f γ
theorem leibniz00 : d0 (l00 f g) = l10 (d0 f) g + l01 f (d0 g)
theorem leibniz01 : d1 (l01 f α) = l11 (d0 f) α + l02 f (d1 α)
theorem leibniz10 : d1 (l10 α f) = l20 (d1 α) f - l11 α (d0 f)
def pure (α : P.X n → K) (X : L) := fun c => α c • X                      -- α ⊗ X
theorem l01_pure : l01 (f⊗X) (α⊗Y) e = (2⁻¹ * (f (src e) * α e + α e * f (tgt e))) • ⁅X, Y⁆
theorem l11_pure : l11 (α⊗X) (β⊗Y) x =
    (2⁻¹ * ((α a * β b − α b' * β a') − (β a * α b − β b' * α a'))) • ⁅X, Y⁆
```

## Differences from the paper

1. **Degrees 0, 1, 2 only**, the grading displayed in Def Linf-HDA. The cup and ℓ₂ are defined in
   total degree ≤ 2, and the Leibniz rule is proved in every case that stays in degree ≤ 2:
   (0,0), (0,1), (1,0). The general-degree cup and the degree-3 cases are not formalized.
2. **ℓ₂ on all cochains, not only pure tensors.** ℓ₂ is defined on arbitrary 𝔤-valued cochains by
   the bracket-valued cup. It agrees with eq. (brackets) on pure tensors (`l01_pure`,
   `l11_pure`). Coefficients are in a field K, and 𝔤 is any Lie algebra over K.
3. **The relative sign of the Serre diagonal** in bidegree (1,1), a⊗b − b'⊗a', is the one the paper
   derives. The Lean Leibniz proofs confirm it.
4. **Precubical cochains.** These are cochains of X itself, not of the completion X^Γ (card 69,
   item 3).

**Sign-off:** ☐ approved ☐ changes requested
