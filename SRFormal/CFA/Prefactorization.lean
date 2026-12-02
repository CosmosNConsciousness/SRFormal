/-
Step 9 (card 173): P2 Def "Prefactorization Algebra" and Def "Locally Constant Factorization Algebra",
on the causal interval site, with values in k-modules.

P2 Def preFA: "A prefactorization algebra F on X valued in Ch(k) consists of … (i) For each open set
U ⊆ X, a cochain complex F(U) ∈ Ch(k). (ii) For each configuration of pairwise disjoint open subsets
U₁, …, U_m ↪ V …, a structure map ν_{U₁,…,U_m;V} : F(U₁) ⊗ ⋯ ⊗ F(U_m) → F(V). These data are required to
satisfy: Unitality: F(∅) ≃ k, and the map k ≃ F(∅) → F(U) acts as the unit for each U. Associativity: For
nested configurations … the composite … equals …". P2 Def lcFA: "A factorization algebra F on a manifold M
is locally constant if for any inclusion U ↪ V of open contractible subsets of M, the structure map
F(U) → F(V) is a quasi-isomorphism".

Here, on the site of P2 §3 (the causal intervals `CI α`, where disjoint nonempty intervals are causally
ordered, P2 Lem no-perp, card 63): unary maps ι for inclusions, binary maps ν for causally ordered pairs
(the m-ary maps are their composites, by associativity), unit F(∅) ≃ k. Values are k-modules (Ch(k) in
degree 0).
* `PreFA`: the definition; `PreFA.IsLocallyConstant`: ι is an isomorphism between nonempty intervals
  (the contractible opens of the site);
* `discrete`: card 65's discrete model F(I) = k[G] is a prefactorization algebra, and
  `discrete_locallyConstant`: it is locally constant (non-vacuity).
-/
import SRFormal.CFA.Algebra

universe u

namespace SRFormal.CFA

variable {α : Type*} [LinearOrder α] [DenselyOrdered α]

/-- **P2 Def "Prefactorization Algebra"**, on the causal interval site, valued in `k`-modules -/
structure PreFA (k : Type u) [CommRing k] (α : Type*) [LinearOrder α] [DenselyOrdered α] where
  F : CI α → Type u
  [acg : ∀ I, AddCommGroup (F I)]
  [mod : ∀ I, Module k (F I)]
  /-- unary structure maps, for inclusions -/
  ι : ∀ I J : CI α, I ≤ J → F I →ₗ[k] F J
  /-- binary structure maps, for disjoint (= causally ordered) pairs -/
  ν : ∀ I₁ I₂ J : CI α, CI.Prec I₁ I₂ → I₁ ≤ J → I₂ ≤ J → F I₁ →ₗ[k] F I₂ →ₗ[k] F J
  /-- unitality: F(∅) ≃ k -/
  unit : F CI.empty ≃ₗ[k] k
  ι_refl : ∀ I h (s : F I), ι I I h s = s
  ι_comp : ∀ I J K h₁ h₂ h₃ (s : F I), ι J K h₂ (ι I J h₁ s) = ι I K h₃ s
  /-- the unit of F(∅) acts as the unit -/
  ν_unit_right : ∀ I J h h₁ h₂ (s : F I), ν I CI.empty J h h₁ h₂ s (unit.symm 1) = ι I J h₁ s
  /-- associativity, for I₁ ≺ I₂ ≺ I₃ -/
  ν_assoc : ∀ I₁ I₂ I₃ U V J h₁₂ h₂₃ hU₃ h₁V h₁U h₂U h₂V h₃V hUJ h₃J h₁J hVJ
    (s₁ : F I₁) (s₂ : F I₂) (s₃ : F I₃),
    ν U I₃ J hU₃ hUJ h₃J (ν I₁ I₂ U h₁₂ h₁U h₂U s₁ s₂) s₃ =
      ν I₁ V J h₁V h₁J hVJ s₁ (ν I₂ I₃ V h₂₃ h₂V h₃V s₂ s₃)

attribute [instance] PreFA.acg PreFA.mod

/-- **P2 Def "Locally Constant Factorization Algebra"** (the local-constancy condition): the structure
map between contractible opens (nonempty intervals) is an isomorphism -/
def PreFA.IsLocallyConstant {k : Type u} [CommRing k] (P : PreFA k α) : Prop :=
  ∀ {a b c d : α} (h : a < b) (h' : c < d) (hle : CI.ioo a b h ≤ CI.ioo c d h'),
    Function.Bijective (P.ι (CI.ioo a b h) (CI.ioo c d h') hle)

variable (k : Type u) [CommRing k] (G : Type u) [Group G]

/-- card 65's discrete model, as a prefactorization algebra -/
noncomputable def discrete : PreFA k α where
  F := F k G
  ι I J h := (ι (k := k) (G := G) I J h).toLinearMap
  ν I₁ I₂ J h h₁ h₂ := LinearMap.mk₂ k (ν (k := k) (G := G) I₁ I₂ J h h₁ h₂)
    (fun a a' b => by simp [ν, add_mul]) (fun c a b => by simp [ν])
    (fun a b b' => by simp [ν, mul_add]) (fun c a b => by simp [ν])
  unit := LinearEquiv.refl k k
  ι_refl I h s := ι_refl I h s
  ι_comp I J K h₁ h₂ h₃ s := ι_comp I J K h₁ h₂ h₃ s
  ν_unit_right I J h h₁ h₂ s := ν_unit_right I J h h₁ h₂ s
  ν_assoc I₁ I₂ I₃ U V J h₁₂ h₂₃ hU₃ h₁V h₁U h₂U h₂V h₃V hUJ h₃J h₁J hVJ s₁ s₂ s₃ :=
    ν_assoc I₁ I₂ I₃ U V J h₁₂ h₂₃ hU₃ h₁V h₁U h₂U h₂V h₃V hUJ h₃J h₁J hVJ s₁ s₂ s₃

/-- **the discrete model is locally constant** -/
theorem discrete_locallyConstant : (discrete (α := α) k G).IsLocallyConstant :=
  fun h h' hle => ι_bijective (k := k) (G := G) h h' hle

end SRFormal.CFA
