/-
# The brackets on cubical cochains (P2 §4.3, Def "The tangent L∞-algebra of the HDA",
Thm "The brackets")

`𝔤`-valued cubical cochains of a precubical set in degrees `0, 1, 2` (the grading displayed in
P2 Def Linf-HDA: values on vertices, edges, 2-cubes): `C⁰ = X₀ → 𝔤`, `C¹ = X₁ → 𝔤`, `C² = X₂ → 𝔤`.

On a 2-cube `x` the edges are `a = ∂⁰₂x`, `b = ∂¹₁x`, `a' = ∂¹₂x`, `b' = ∂⁰₁x` (paper indexing), so
the two causal paths are `(a, b)` and `(b', a')`, from `v₀₀` to `v₁₁`. The precubical identities give
`s a = s b' = v₀₀`, `t a = s b`, `t b = t a' = v₁₁`, `t b' = s a'`.

**The cubical cup by the Serre diagonal**, in total degree `≤ 2`
(`Δ(x) = Σ ± ∂⁰_J x ⊗ ∂¹_I x`): with `μ` the pairing of coefficients,
* `(f ⌣ g)(v) = μ(f v, g v)`;
* `(f ⌣ α)(e) = μ(f(s e), α e)`, `(α ⌣ f)(e) = μ(α e, f(t e))`;
* `(f ⌣ γ)(x) = μ(f v₀₀, γ x)`, `(γ ⌣ f)(x) = μ(γ x, f v₁₁)`;
* `(α ⌣ β)(x) = μ(α a, β b) − μ(α b', β a')`, one term for each causal path.
For `𝔤`-valued cochains `μ` is the Lie bracket (`cupL`), for scalar cochains the product.

`ℓ₁ = d_□` and `ℓ₂(u, v) = ½(u ⌣ v − (−1)^{|u||v|} v ⌣ u)` (with the bracket as `μ`); on pure
tensors this is P2 eq. (brackets), `ℓ₂(α⊗X, β⊗Y) = ½(α⌣β + (−1)^{|α||β|}β⌣α) ⊗ [X, Y]`.
-/
import SRFormal.HDA.Precubical

namespace SRFormal.HDA.Precubical

variable (P : Precubical)

/-! ### Vertices and edges of cubes -/

/-- Source and target of an edge. -/
def src (e : P.X 1) : P.X 0 := P.face 0 0 false e
def tgt (e : P.X 1) : P.X 0 := P.face 0 0 true e

/-- The edges of a 2-cube: `a = ∂⁰₂ x`, `b = ∂¹₁ x`, `a' = ∂¹₂ x`, `b' = ∂⁰₁ x`. -/
def ea (x : P.X 2) : P.X 1 := P.face 1 1 false x
def eb (x : P.X 2) : P.X 1 := P.face 1 0 true x
def ea' (x : P.X 2) : P.X 1 := P.face 1 1 true x
def eb' (x : P.X 2) : P.X 1 := P.face 1 0 false x

/-- The initial and final vertices of a 2-cube. -/
def v00 (x : P.X 2) : P.X 0 := P.src (P.ea x)
def v11 (x : P.X 2) : P.X 0 := P.tgt (P.eb x)

theorem src_ea (x : P.X 2) : P.src (P.ea x) = P.src (P.eb' x) := P.face_face 0 0 0 le_rfl _ _ x
theorem tgt_ea (x : P.X 2) : P.tgt (P.ea x) = P.src (P.eb x) := P.face_face 0 0 0 le_rfl _ _ x
theorem tgt_eb (x : P.X 2) : P.tgt (P.eb x) = P.tgt (P.ea' x) := (P.face_face 0 0 0 le_rfl _ _ x).symm
theorem tgt_eb' (x : P.X 2) : P.tgt (P.eb' x) = P.src (P.ea' x) :=
  (P.face_face 0 0 0 le_rfl _ _ x).symm

/-! ### Cochains and the coboundary -/

variable {M : Type*} [AddCommGroup M]

/-- `d_□` on 0-cochains: `(df)(e) = f(t e) − f(s e)`. -/
def d0 (f : P.X 0 → M) : P.X 1 → M := fun e => f (P.tgt e) - f (P.src e)

/-- `d_□` on 1-cochains: `(dα)(x) = α(∂_□ x) = α a + α b − α a' − α b'`. -/
def d1 (α : P.X 1 → M) : P.X 2 → M := fun x => α (P.ea x) + α (P.eb x) - α (P.ea' x) - α (P.eb' x)

/-- **`ℓ₁² = 0`** (P2 Thm "The brackets" (i)). -/
theorem d1_d0 (f : P.X 0 → M) : P.d1 (P.d0 f) = 0 := by
  funext x
  simp only [d1, d0, Pi.zero_apply]
  rw [P.tgt_ea, P.tgt_eb, P.tgt_eb']
  rw [P.src_ea]; abel

/-! ### The cup product with the Lie bracket -/

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

def cup00 (f g : P.X 0 → L) : P.X 0 → L := fun v => ⁅f v, g v⁆
def cup01 (f : P.X 0 → L) (α : P.X 1 → L) : P.X 1 → L := fun e => ⁅f (P.src e), α e⁆
def cup10 (α : P.X 1 → L) (f : P.X 0 → L) : P.X 1 → L := fun e => ⁅α e, f (P.tgt e)⁆
def cup11 (α β : P.X 1 → L) : P.X 2 → L :=
  fun x => ⁅α (P.ea x), β (P.eb x)⁆ - ⁅α (P.eb' x), β (P.ea' x)⁆
def cup02 (f : P.X 0 → L) (γ : P.X 2 → L) : P.X 2 → L := fun x => ⁅f (P.v00 x), γ x⁆
def cup20 (γ : P.X 2 → L) (f : P.X 0 → L) : P.X 2 → L := fun x => ⁅γ x, f (P.v11 x)⁆

variable (K)

/-- `ℓ₂` in each pair of degrees: `ℓ₂(u, v) = ½(u ⌣ v − (−1)^{|u||v|} v ⌣ u)`. -/
def l00 (f g : P.X 0 → L) : P.X 0 → L := (2⁻¹ : K) • (P.cup00 f g - P.cup00 g f)
def l01 (f : P.X 0 → L) (α : P.X 1 → L) : P.X 1 → L := (2⁻¹ : K) • (P.cup01 f α - P.cup10 α f)
def l10 (α : P.X 1 → L) (f : P.X 0 → L) : P.X 1 → L := (2⁻¹ : K) • (P.cup10 α f - P.cup01 f α)
def l11 (α β : P.X 1 → L) : P.X 2 → L := (2⁻¹ : K) • (P.cup11 α β + P.cup11 β α)
def l02 (f : P.X 0 → L) (γ : P.X 2 → L) : P.X 2 → L := (2⁻¹ : K) • (P.cup02 f γ - P.cup20 γ f)
def l20 (γ : P.X 2 → L) (f : P.X 0 → L) : P.X 2 → L := (2⁻¹ : K) • (P.cup20 γ f - P.cup02 f γ)

/-! ### P2 Thm "The brackets" (i): graded antisymmetry -/

theorem l00_antisymm (f g : P.X 0 → L) : P.l00 K g f = -P.l00 K f g := by
  funext v; simp only [l00, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, ← smul_neg, neg_sub]
theorem l10_antisymm (α : P.X 1 → L) (f : P.X 0 → L) : P.l10 K α f = -P.l01 K f α := by
  funext v; simp only [l10, l01, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, ← smul_neg, neg_sub]
theorem l11_symm (α β : P.X 1 → L) : P.l11 K β α = P.l11 K α β := by
  funext x; simp only [l11, Pi.smul_apply, Pi.add_apply, add_comm]
theorem l20_antisymm (γ : P.X 2 → L) (f : P.X 0 → L) : P.l20 K γ f = -P.l02 K f γ := by
  funext v; simp only [l20, l02, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, ← smul_neg, neg_sub]

/-! ### P2 Thm "The brackets" (i): `ℓ₁` is a derivation of `ℓ₂` (the Leibniz rule of the cup) -/

/-- The vertex normal form on a 2-cube: `v₀₀ = s a`, `v₁₀ = s b`, `v₁₁ = t b`, `v₀₁ = s a'`. -/
theorem vertex_nf (x : P.X 2) :
    P.src (P.eb' x) = P.src (P.ea x) ∧ P.tgt (P.ea x) = P.src (P.eb x) ∧
      P.tgt (P.ea' x) = P.tgt (P.eb x) ∧ P.tgt (P.eb' x) = P.src (P.ea' x) :=
  ⟨(P.src_ea x).symm, P.tgt_ea x, (P.tgt_eb x).symm, P.tgt_eb' x⟩

/-- **Leibniz, degrees (0,0)**: `ℓ₁ ℓ₂(f, g) = ℓ₂(ℓ₁ f, g) + ℓ₂(f, ℓ₁ g)`. -/
theorem leibniz00 (f g : P.X 0 → L) :
    P.d0 (P.l00 K f g) = P.l10 K (P.d0 f) g + P.l01 K f (P.d0 g) := by
  funext e
  have hsk : ∀ u v, ⁅g u, f v⁆ = -⁅f v, g u⁆ := fun u v => by rw [← lie_skew (f v) (g u), neg_neg]
  simp only [d0, l00, l10, l01, cup00, cup01, cup10, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    lie_sub, sub_lie, hsk]
  module

/-- **Leibniz, degrees (0,1)**: `ℓ₁ ℓ₂(f, α) = ℓ₂(ℓ₁ f, α) + ℓ₂(f, ℓ₁ α)`. -/
theorem leibniz01 (f : P.X 0 → L) (α : P.X 1 → L) :
    P.d1 (P.l01 K f α) = P.l11 K (P.d0 f) α + P.l02 K f (P.d1 α) := by
  funext x
  obtain ⟨h1, h2, h3, h4⟩ := P.vertex_nf x
  have hsk : ∀ u v, ⁅α u, f v⁆ = -⁅f v, α u⁆ := fun u v => by rw [← lie_skew (f v) (α u), neg_neg]
  simp only [d1, d0, l01, l11, l02, cup01, cup10, cup11, cup02, cup20, v00, v11, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, h1, h2, h3, h4, lie_add, lie_sub, sub_lie, add_lie, hsk]
  module

/-- **Leibniz, degrees (1,0)**: `ℓ₁ ℓ₂(α, f) = ℓ₂(ℓ₁ α, f) − ℓ₂(α, ℓ₁ f)`. -/
theorem leibniz10 (α : P.X 1 → L) (f : P.X 0 → L) :
    P.d1 (P.l10 K α f) = P.l20 K (P.d1 α) f - P.l11 K α (P.d0 f) := by
  rw [P.l10_antisymm, P.l20_antisymm, P.l11_symm]
  have h := P.leibniz01 K f α
  funext x
  have hx := congrFun h x
  simp only [d1, Pi.neg_apply, Pi.sub_apply, Pi.add_apply] at hx ⊢
  linear_combination (norm := abel_nf) -hx

/-! ### P2 Thm "The brackets" (ii): the abelian case -/

/-- **If `𝔤` is abelian, `ℓ₂ = 0`** (in every pair of degrees). -/
theorem l2_abelian [IsLieAbelian L] :
    (∀ f g : P.X 0 → L, P.l00 K f g = 0) ∧ (∀ f (α : P.X 1 → L), P.l01 K f α = 0) ∧
      (∀ (α : P.X 1 → L) f, P.l10 K α f = 0) ∧ (∀ α β : P.X 1 → L, P.l11 K α β = 0) ∧
      (∀ f (γ : P.X 2 → L), P.l02 K f γ = 0) ∧ (∀ (γ : P.X 2 → L) f, P.l20 K γ f = 0) := by
  refine ⟨fun f g => ?_, fun f α => ?_, fun α f => ?_, fun α β => ?_, fun f γ => ?_,
    fun γ f => ?_⟩ <;>
  · funext v
    simp [l00, l01, l10, l11, l02, l20, cup00, cup01, cup10, cup11, cup02, cup20, trivial_lie_zero]

/-! ### Pure tensors and P2 eq. (brackets) -/

/-- The pure tensor `α ⊗ X` of a scalar cochain and an element of `𝔤`. -/
def pure {n : ℕ} (α : P.X n → K) (X : L) : P.X n → L := fun c => α c • X

/-- P2 eq. (brackets) in degrees (0,1): `ℓ₂(f⊗X, α⊗Y) = ½(f⌣α + α⌣f) ⊗ [X,Y]`. -/
theorem l01_pure (f : P.X 0 → K) (α : P.X 1 → K) (X Y : L) (e : P.X 1) :
    P.l01 K (P.pure K f X) (P.pure K α Y) e =
      ((2⁻¹ : K) * (f (P.src e) * α e + α e * f (P.tgt e))) • ⁅X, Y⁆ := by
  simp only [l01, pure, cup01, cup10, Pi.smul_apply, Pi.sub_apply, smul_lie, lie_smul]
  rw [← lie_skew Y X]
  simp only [smul_neg, smul_smul]
  module

/-- P2 eq. (brackets) in degrees (1,1): `ℓ₂(α⊗X, β⊗Y) = ½(α⌣β − β⌣α) ⊗ [X,Y]`. -/
theorem l11_pure (α β : P.X 1 → K) (X Y : L) (x : P.X 2) :
    P.l11 K (P.pure K α X) (P.pure K β Y) x =
      ((2⁻¹ : K) * ((α (P.ea x) * β (P.eb x) - α (P.eb' x) * β (P.ea' x)) -
        (β (P.ea x) * α (P.eb x) - β (P.eb' x) * α (P.ea' x)))) • ⁅X, Y⁆ := by
  simp only [l11, pure, cup11, Pi.smul_apply, Pi.add_apply, smul_lie, lie_smul]
  rw [← lie_skew Y X]
  simp only [smul_neg, smul_smul]
  module

/-! ### P2 Thm "The brackets" (iii): the Jacobiator on an edge -/

/-- The Jacobiator of `ℓ₂` on `u = α⊗X` (degree 1), `v = f⊗Y`, `w = g⊗Z` (degree 0):
`ℓ₂(ℓ₂(u,v),w) + ℓ₂(ℓ₂(v,w),u) + ℓ₂(ℓ₂(w,u),v)` (all Koszul signs are `+` here). -/
def jacobiator (u : P.X 1 → L) (v w : P.X 0 → L) : P.X 1 → L :=
  P.l10 K (P.l10 K u v) w + P.l01 K (P.l00 K v w) u + P.l10 K (P.l01 K w u) v

/-- **P2 Thm "The brackets" (iii)**: on an edge, the Jacobiator is
`¼ α (d_□ f)(d_□ g) ⊗ [[Y, Z], X]`. -/
theorem jacobiator_edge [NeZero (2 : K)] (α : P.X 1 → K) (f g : P.X 0 → K) (X Y Z : L)
    (e : P.X 1) :
    P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e =
      ((4⁻¹ : K) * α e * P.d0 f e * P.d0 g e) • ⁅⁅Y, Z⁆, X⁆ := by
  have hJ := lie_jacobi X Y Z
  have sk : ∀ u v : L, ⁅u, v⁆ = -⁅v, u⁆ := fun u v => by rw [← lie_skew u v]
  have e1 : ⁅⁅Y, Z⁆, X⁆ = -⁅X, ⁅Y, Z⁆⁆ := sk _ _
  have e2 : ⁅⁅Z, X⁆, Y⁆ = -⁅Y, ⁅Z, X⁆⁆ := sk _ _
  have e3 : ⁅⁅X, Y⁆, Z⁆ = -⁅Z, ⁅X, Y⁆⁆ := sk _ _
  have e4 : ⁅⁅Y, X⁆, Z⁆ = ⁅Z, ⁅X, Y⁆⁆ := by rw [sk Y X, neg_lie, sk _ Z, neg_neg]
  have e5 : ⁅Z, ⁅Y, X⁆⁆ = -⁅Z, ⁅X, Y⁆⁆ := by rw [sk Y X, lie_neg]
  have e6 : ⁅⁅Z, Y⁆, X⁆ = ⁅X, ⁅Y, Z⁆⁆ := by rw [sk Z Y, neg_lie, sk _ X, neg_neg]
  have e7 : ⁅X, ⁅Z, Y⁆⁆ = -⁅X, ⁅Y, Z⁆⁆ := by rw [sk Z Y, lie_neg]
  have e8 : ⁅⁅X, Z⁆, Y⁆ = ⁅Y, ⁅Z, X⁆⁆ := by rw [sk X Z, neg_lie, sk _ Y, neg_neg]
  have e9 : ⁅Y, ⁅X, Z⁆⁆ = -⁅Y, ⁅Z, X⁆⁆ := by rw [sk X Z, lie_neg]
  simp only [jacobiator, l10, l01, l00, pure, cup00, cup01, cup10, d0, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_lie, lie_smul, lie_sub, sub_lie, smul_sub,
    e1, e2, e3, e4, e5, e6, e7, e8, e9]
  have h4 : (4⁻¹ : K) = 2⁻¹ * 2⁻¹ := by rw [← mul_inv, show (2 : K) * 2 = 4 by norm_num]
  rw [h4]
  linear_combination (norm := module)
    (-((2⁻¹ : K) * (2⁻¹ : K) * α e * (f (P.src e) + f (P.tgt e)) * (g (P.src e) + g (P.tgt e)))) • hJ

/-- **The Jacobiator does not vanish**: on the one-edge graph, with `α = 1` and `f = g` the indicator
of the target, it is `¼ [[Y, Z], X]`, non-zero whenever `[[Y, Z], X] ≠ 0` (over a field of
characteristic `≠ 2`). -/
theorem jacobiator_ne_zero [CharZero K]
    (X Y Z : L) (h : ⁅⁅Y, Z⁆, X⁆ ≠ 0) :
    ∃ (P : Precubical) (α : P.X 1 → K) (f g : P.X 0 → K) (e : P.X 1),
      P.jacobiator K (P.pure K α X) (P.pure K f Y) (P.pure K g Z) e ≠ 0 := by
  let P := oneDim Bool Unit (fun _ => false) (fun _ => true)
  let ind : Bool → K := fun v => if v then 1 else 0
  refine ⟨P, fun _ => 1, ind, ind, (), ?_⟩
  have hj := P.jacobiator_edge K (fun _ => 1) ind ind X Y Z ()
  rw [hj]
  have hd : P.d0 ind () = 1 := by simp [d0, ind, P, src, tgt, oneDim]
  rw [hd]
  simp only [mul_one]
  intro h0
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 (inv_ne_zero (by norm_num))
  · exact h h1

/-! ### The standard cup on a product of two pass graphs -/

section Product

variable (V₁ E₁ : Type) (s₁ t₁ : E₁ → V₁) (V₂ E₂ : Type) (s₂ t₂ : E₂ → V₂)

/-- The 2-cube `e₁ × e₂` of `𝒢₁ ⊗ 𝒢₂`. -/
def sq (e₁ : E₁) (e₂ : E₂) : (tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X 2 := Sum.inr (Sum.inr ((), e₁), e₂)

/-- The 1-cube `e₁ × {v₂}`. -/
def edge1 (e₁ : E₁) (v₂ : V₂) : (tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X 1 :=
  Sum.inl (Sum.inr ((), e₁), v₂)
/-- The 1-cube `{v₁} × e₂`. -/
def edge2 (v₁ : V₁) (e₂ : E₂) : (tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂).X 1 :=
  Sum.inr (((), v₁), e₂)

/-- **The edges of the product square**: `a = e₁ × {s e₂}`, `b = {t e₁} × e₂`,
`a' = e₁ × {t e₂}`, `b' = {s e₁} × e₂`. So the two causal paths run first along process 1 and
then along process 2, or the other way round, and the cup of card 68 is the standard cubical cup
`(α ⌣ β)(e₁ × e₂) = α(e₁ × s e₂) β(t e₁ × e₂) − α(s e₁ × e₂) β(e₁ × t e₂)`. -/
theorem tensor2_square_edges (e₁ : E₁) (e₂ : E₂) :
    let P := tensor2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂
    P.ea (sq V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ e₁ e₂) = edge1 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ e₁ (s₂ e₂) ∧
    P.eb (sq V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ e₁ e₂) = edge2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ (t₁ e₁) e₂ ∧
    P.ea' (sq V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ e₁ e₂) = edge1 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ e₁ (t₂ e₂) ∧
    P.eb' (sq V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ e₁ e₂) = edge2 V₁ E₁ s₁ t₁ V₂ E₂ s₂ t₂ (s₁ e₁) e₂ := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Product

end SRFormal.HDA.Precubical
