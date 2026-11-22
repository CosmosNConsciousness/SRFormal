/-
# The causal factorization algebra, discrete model (P2 §3.2–3.5, §5.1)

For a group `G` and a commutative ring `k`: `F(I) = k[G]` (Mathlib's `MonoidAlgebra k G`, the
`k`-chains on the discrete group `G^δ` of holonomies with the Pontryagin product) for every nonempty
interval, and `F(∅) = k`.

* `ι I J` (`I ⊆ J`): the identity between nonempty intervals, the unit `k → k[G]` out of `∅`;
* `ν` (`I₁ ≺ I₂` inside `J`): `s₁ ⊗ s₂ ↦ ι(s₁) · ι(s₂)` in `F(J)` (P2 Def "Binary structure maps").

Proved: the prefactorization axioms on the interval poset (unit, functoriality of `ι`,
associativity for `I₁ ≺ I₂ ≺ I₃`; P2 Prop "Unitality and Associativity"), local constancy (P2
Prop "Local Constancy"), and that the product is commutative iff `G` is abelian (for nontrivial
`k`). The discrete content of P2 Prop "The causal slice is an E₁-algebra": the structure on
intervals is the associative unital algebra `k[G]`.
-/
import SRFormal.CFA.Domain

universe u

namespace SRFormal.CFA

variable {α : Type*} [LinearOrder α] [DenselyOrdered α]
variable (k : Type u) [CommRing k] (G : Type u) [Group G]

/-- `F(∅) = k`, `F(I) = k[G]` for nonempty `I`. -/
abbrev F : CI α → Type u
  | .empty => k
  | .ioo _ _ _ => MonoidAlgebra k G

noncomputable instance instRing : (I : CI α) → Ring (F k G I)
  | .empty => inferInstanceAs (Ring k)
  | .ioo _ _ _ => inferInstanceAs (Ring (MonoidAlgebra k G))

noncomputable instance instAlgebra : (I : CI α) → Algebra k (F k G I)
  | .empty => inferInstanceAs (Algebra k k)
  | .ioo _ _ _ => inferInstanceAs (Algebra k (MonoidAlgebra k G))

variable {k G}

/-- The unary structure maps `ι_{I,J}` for `I ⊆ J`. -/
noncomputable def ι : (I J : CI α) → I ≤ J → F k G I →ₐ[k] F k G J
  | .empty, .empty, _ => AlgHom.id k k
  | .empty, .ioo _ _ _, _ => Algebra.ofId k (MonoidAlgebra k G)
  | .ioo _ _ _, .ioo _ _ _, _ => AlgHom.id k (MonoidAlgebra k G)
  | .ioo _ _ h, .empty, hle => absurd hle (CI.not_ioo_le_empty h)

/-- The binary structure maps `ν_{I₁,I₂;J}` for `I₁ ≺ I₂`, both in `J`: the product in causal
order. -/
noncomputable def ν (I₁ I₂ J : CI α) (_h : CI.Prec I₁ I₂) (h₁ : I₁ ≤ J) (h₂ : I₂ ≤ J)
    (s₁ : F k G I₁) (s₂ : F k G I₂) : F k G J :=
  ι I₁ J h₁ s₁ * ι I₂ J h₂ s₂

/-! ### P2 Prop "Unitality and Associativity" -/

omit [DenselyOrdered α] [Group G] in
/-- **Unitality**: `F(∅) = k`. -/
theorem F_empty : F k G (CI.empty : CI α) = k := rfl

/-- **Unitality**: the map out of `∅` is the unit of `F(J)`. -/
theorem ι_empty (J : CI α) (h : CI.empty ≤ J) (c : k) :
    ι (k := k) (G := G) CI.empty J h c = algebraMap k (F k G J) c := by
  cases J <;> rfl

theorem ι_empty_one (J : CI α) (h : CI.empty ≤ J) : ι (k := k) (G := G) CI.empty J h 1 = 1 :=
  map_one _

/-- `ι_{I,I} = id`. -/
theorem ι_refl (I : CI α) (h : I ≤ I) (s : F k G I) : ι I I h s = s := by
  cases I <;> rfl

/-- **Functoriality**: `ι_{J,K} ∘ ι_{I,J} = ι_{I,K}`. -/
theorem ι_comp (I J K : CI α) (h₁ : I ≤ J) (h₂ : J ≤ K) (h₃ : I ≤ K) (s : F k G I) :
    ι J K h₂ (ι I J h₁ s) = ι I K h₃ s := by
  cases I with
  | empty =>
    rw [ι_empty, ι_empty, AlgHom.commutes]
  | ioo a b h =>
    cases J with
    | empty => exact absurd h₁ (CI.not_ioo_le_empty h)
    | ioo c d h' =>
      cases K with
      | empty => exact absurd h₂ (CI.not_ioo_le_empty h')
      | ioo e f h'' => rfl

/-- **Associativity**: for `I₁ ≺ I₂ ≺ I₃`, with `I₁ ∪ I₂ ⊆ U ≺ I₃`, `I₁ ≺ V ⊇ I₂ ∪ I₃`, and
`U ∪ I₃ ⊆ J ⊇ I₁ ∪ V`, the two bracketings agree. -/
theorem ν_assoc (I₁ I₂ I₃ U V J : CI α) (h₁₂ : CI.Prec I₁ I₂) (h₂₃ : CI.Prec I₂ I₃)
    (hU₃ : CI.Prec U I₃) (h₁V : CI.Prec I₁ V) (h₁U : I₁ ≤ U) (h₂U : I₂ ≤ U) (h₂V : I₂ ≤ V)
    (h₃V : I₃ ≤ V) (hUJ : U ≤ J) (h₃J : I₃ ≤ J) (h₁J : I₁ ≤ J) (hVJ : V ≤ J)
    (s₁ : F k G I₁) (s₂ : F k G I₂) (s₃ : F k G I₃) :
    ν U I₃ J hU₃ hUJ h₃J (ν I₁ I₂ U h₁₂ h₁U h₂U s₁ s₂) s₃ =
      ν I₁ V J h₁V h₁J hVJ s₁ (ν I₂ I₃ V h₂₃ h₂V h₃V s₂ s₃) := by
  simp only [ν, map_mul]
  rw [ι_comp I₁ U J h₁U hUJ h₁J, ι_comp I₂ U J h₂U hUJ (CI.le_trans' h₂U hUJ),
    ι_comp I₂ V J h₂V hVJ (CI.le_trans' h₂U hUJ), ι_comp I₃ V J h₃V hVJ h₃J, mul_assoc]

/-- The binary map with a unit factor is the unary map (P2 Prop "Local Constancy", proof). -/
theorem ν_unit_right (I J : CI α) (h : CI.Prec I CI.empty) (h₁ : I ≤ J) (h₂ : CI.empty ≤ J)
    (s : F k G I) : ν I CI.empty J h h₁ h₂ s 1 = ι I J h₁ s := by
  rw [ν, ι_empty_one, mul_one]

/-! ### P2 Prop "Local Constancy" -/

/-- **Local constancy**: `ι_{I,J}` between nonempty intervals is an isomorphism. -/
theorem ι_bijective {a b c d : α} (h : a < b) (h' : c < d) (hle : CI.ioo a b h ≤ CI.ioo c d h') :
    Function.Bijective (ι (k := k) (G := G) (CI.ioo a b h) (CI.ioo c d h') hle) :=
  Function.bijective_id

/-! ### Commutativity -/

/-- **The product is commutative iff `G` is abelian** (for nontrivial `k`): on nonempty intervals
`I₁ ≺ I₂` in `J`, `ν(s₁, s₂) = ι(s₂) ι(s₁)` for all `s₁, s₂` iff `G` is commutative. -/
theorem ν_comm_iff [Nontrivial k] {a₁ b₁ a₂ b₂ c d : α} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (h : c < d) (hp : CI.Prec (CI.ioo a₁ b₁ h₁) (CI.ioo a₂ b₂ h₂))
    (hle₁ : CI.ioo a₁ b₁ h₁ ≤ CI.ioo c d h) (hle₂ : CI.ioo a₂ b₂ h₂ ≤ CI.ioo c d h) :
    (∀ (s₁ : F k G (CI.ioo a₁ b₁ h₁)) (s₂ : F k G (CI.ioo a₂ b₂ h₂)),
        ν _ _ _ hp hle₁ hle₂ s₁ s₂ = ι _ _ hle₂ s₂ * ι _ _ hle₁ s₁) ↔
      ∀ g g' : G, g * g' = g' * g := by
  constructor
  · intro H g g'
    have := H (MonoidAlgebra.single g 1) (MonoidAlgebra.single g' 1)
    change MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * MonoidAlgebra.single g 1 at this
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at this
    exact (MonoidAlgebra.single_left_injective (one_ne_zero (α := k))) this
  · intro H s₁ s₂
    let _ : CommGroup G := { ‹Group G› with mul_comm := H }
    change (s₁ : MonoidAlgebra k G) * s₂ = s₂ * s₁
    exact mul_comm _ _

/-! ### The discrete content of P2 Prop "The causal slice is an E₁-algebra" -/

/-- **The structure on intervals is the associative unital algebra `k[G]`**: on nonempty
intervals `F(J) = k[G]`, every `ι` is the identity, and `ν` is the product of `k[G]`. -/
theorem E1_discrete {a₁ b₁ a₂ b₂ c d : α} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h : c < d)
    (hp : CI.Prec (CI.ioo a₁ b₁ h₁) (CI.ioo a₂ b₂ h₂))
    (hle₁ : CI.ioo a₁ b₁ h₁ ≤ CI.ioo c d h) (hle₂ : CI.ioo a₂ b₂ h₂ ≤ CI.ioo c d h)
    (s₁ s₂ : MonoidAlgebra k G) :
    (ν (k := k) (G := G) _ _ _ hp hle₁ hle₂ s₁ s₂ : MonoidAlgebra k G) = s₁ * s₂ := rfl

end SRFormal.CFA
