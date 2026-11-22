# Card 63 — The causal domain and no spacelike separation

**Status:** proved / constructed. No `sorry`. Axioms: `propext, Classical.choice, Quot.sound`.

**Paper reference:** P2 §3.1, Def "Directed Causal Domain" (def:causal-domain); §3.3, Lem "No
spacelike separation in 𝓘" (lem:no-perp). Stage 7 brief, item a.

**Lean file:** `SRFormal/CFA/Domain.lean`

Setting for cards 63–68 (`SRFormal/CFA/`): a linear order α (for the paper, ℝ_{>0}). The
causal domain `CI α` has the empty interval and the open intervals (a, b) with a < b, ordered by
inclusion of the underlying sets. Wherever `CI α` is used, α is also densely ordered, so every
(a, b) is nonempty. The discrete model takes a commutative ring k and a group G in the same universe.

## Paper statement (plain language)

𝓘 is the poset of directed open intervals (t₁, t₂), t₁ ≺ t₂, together with the empty interval,
ordered by inclusion. Lemma: for two nonempty disjoint intervals, exactly one of I₁ ≺ I₂ or I₂ ≺ I₁
holds. I₁ ⊥ I₂ (causally disconnected) never holds.

## Lean statements

```lean
def Precedes (I J : Set α) : Prop := ∀ x ∈ I, ∀ y ∈ J, x < y        -- I ≺ J
theorem no_perp {I J : Set α} (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nonempty)
    (hJn : J.Nonempty) (hdisj : Disjoint I J) :
    (Precedes I J ∨ Precedes J I) ∧ ¬(Precedes I J ∧ Precedes J I)
theorem no_perp_Ioo (h₁ : (Ioo a₁ b₁).Nonempty) (h₂ : (Ioo a₂ b₂).Nonempty)
    (hdisj : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂)) : (same conclusion for the two intervals)

inductive CI (α) | empty : CI α | ioo (a b : α) (h : a < b) : CI α   -- the causal domain 𝓘
def CI.toSet : CI α → Set α                       -- ∅, resp. Ioo a b
instance : LE (CI α) := ⟨fun I J => I.toSet ⊆ J.toSet⟩
theorem CI.le_def, CI.le_refl', CI.le_trans'
def CI.Prec (I J : CI α) : Prop := Precedes I.toSet J.toSet
theorem CI.toSet_nonempty [DenselyOrdered α] (h : a < b) : (ioo a b h).toSet.Nonempty
theorem CI.not_ioo_le_empty [DenselyOrdered α] (h : a < b) : ¬ (ioo a b h ≤ empty)
theorem CI.no_perp_CI [DenselyOrdered α] (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hdisj : Disjoint (ioo a₁ b₁ h₁).toSet (ioo a₂ b₂ h₂).toSet) :
    (Prec I₁ I₂ ∨ Prec I₂ I₁) ∧ ¬(Prec I₁ I₂ ∧ Prec I₂ I₁)
```

## Differences from the paper

1. **More general.** The lemma is proved for any two disjoint nonempty order-convex subsets of any
   linear order, not only open intervals of ℝ_{>0}. The proof does not use endpoints.
2. **⊥ is not defined separately.** "I₁ ⊥ I₂" (no directed causal path either way) is read as
   "neither I₁ ≺ I₂ nor I₂ ≺ I₁". The lemma shows this never happens for nonempty disjoint
   intervals.
3. **Dense order.** For `CI α`, nonemptiness of (a, b) needs α densely ordered (true for ℝ_{>0}).
   On a discrete order such as ℤ, (a, a+1) is empty.

**Sign-off:** ☐ approved ☐ changes requested
