# Card 118 — J(X) = H¹(X; ℝ)/H¹(X; ℤ) at U(1), n = 1

**Status:** proved, for G = BU(1)_conn and every test type X (crisp or not). Checked with
`--cubical --safe --guardedness --cohesion`. No postulates. It uses the cited form classifiers
with FormResolution (card 109): ♭Λ¹ = ∗ and exactness at U(1). It does not use the cited `DeRham`.

**Paper reference:** P1 §3.3.5, Rem "The choice of section, and the flat holonomy": "For
Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the indexing of §…, J(X)=Hⁿ(X;ℝ)/Hⁿ(X;ℤ)." The same remark at X = C_N:
"π₀Being_ω(C_N)=J(C_N)=H¹(C_N;ℝ)/H¹(C_N;ℤ)≅(ℋ¹⊗𝔲(1))/ℤ≅U(1)". J is defined in P1 §3.3.1:
"J(X) := im(π₀𝓔_ω(X, LeftCorner) → π₀Being_ω(X))" (card 114). Stage 16 brief, item 1, finishing
card 117.

**Agda files:** `agda/SRFormal/Cohesion/FlatHolonomyJ.agda`, `FlatEM.agda`; uses
`FlatHolonomyU1.agda` (card 117); the link with card 116, `HexagonLink.agda` (Stage 16 review)

## Statement (plain language)

Take G = BU(1)_conn (line bundles with connection) and its universal ∞-cover G∞. A flat class is
an element of [X, ♭G∞]. J(X) is the set of connection classes that come from flat classes. Then:
- G∞ is the groupoid BR_conn of ℝ-bundles with connection;
- its flat part ♭G∞ is K(♭ℝ, 1), so flat classes are H¹(X; ♭ℝ);
- a flat ℝ-class gives the trivial U(1)-connection exactly when it comes from H¹(X; ℤ).

Hence J(X) ≅ H¹(X; ♭ℝ)/H¹(X; ℤ). ♭ℝ is ℝ with the discrete topology, which is P1's ℝ in
H¹(X; ℝ).

## Agda statements

```agda
-- FlatEM (generic)
♭Ab : (@♭ A : AbGroup) → AbGroup                          ♭Hom, εHom
♭EM₁ : (@♭ A : AbGroup) → EM₁ (♭Ab A) ≃ ♭ (EM₁ A)         -- [My] Lemma 2.1.4, ♭BA ≃ B♭A
♭EM₁-nat : ♭-map (Bhom f) (♭EM₁-map A x) ≡ ♭EM₁-map B (Bhom (♭Hom f) x)
♭fst-equiv : isContr (♭ (P a₀)) → isEquiv (♭-map (fst {B = P}))   -- connected crisp base
con≡-∙, con≡-map, con≡-cong, ♭-equiv, ♭-isProp, ♭-isSet, ♭-isGroupoid

-- FlatHolonomyJ, G = BU(1)_conn, G∞ = fiber (∣_∣ : G → ʃG) ∣ b₀ ∣, j v = fst (ε v)
-- (A)
BRconn = Σ[ y ∈ BR ] Bd (Bπ y) ≡ embase            p : BRconn → BU1conn
p-infCover : isInfCover p                          ʃBRconn-contr : isContr (ʃ BRconn)
cover≃fib : (generic) an ∞-cover with ʃ-contractible total space is the fibre of the shape unit
BRconn≃G∞ : BRconn ≃ G∞                            BRconn≃G∞-fst : fst (e w) ≡ p w
-- (B)
♭fstR : ♭ BRconn ≃ ♭ BR     ♭fstU : ♭ BU1conn ≃ ♭ BU            -- ♭Λ¹ = ∗
K♭R≃♭G∞ : K(♭ℝ, 1) ≃ ♭ G∞
-- (C)
ε-emb : isEquiv (cong ε) on ♭BU1conn               ε-inj₂ : injective on classes
fib♭π : fiber (♭-map Bπ) (con embase) ≃ EM₁ ℤGroup   ker→lift, lift→ker
-- (D), for every X : Type
fHom : AbGroupHom (coHomGr 1 ♭ℝ X) (coHomGr 1 ♭U(1) X)      -- change of coefficients ♭π
key : j (η z) ≡ Ψ (K(♭π,1) z)                                -- j ∘ η = Ψ ∘ K(♭π,1)
J→Φ, Φ→J            : inJ O ⇔ O is in the image of Φ : H¹(X;♭ℝ) → Being(X)
Ψ₂-inj              : Ψ is injective on classes
ker⊂im, im⊂ker      : ker fHom = im (gℤ : H¹(X;ℤ) → H¹(X;♭ℝ))      -- **ker j = im H¹(X;ℤ)**
im≅quotient         : GroupIso (imGroup fHom) (H¹(X;♭ℝ) / ker fHom)  -- first iso theorem
J≃im                : (Σ O, inJ O) ≃ (Σ c, isInIm fHom c)
```

Together: J(X) ≃ im fHom ≅ H¹(X;♭ℝ)/ker fHom, and ker fHom = im H¹(X;ℤ). So
**J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ)** at n = 1.

## One BU(1)_conn with card 116 (Stage 16 review)

Card 116 presents BU(1)_conn as Ω³Y₄ and gives Being(X) its abelian group structure Be(X). This
card works with BU(1)_conn := fib(Bd) directly. `HexagonLink.agda` links the two:

```agda
-- generic: a crisp pointed equivalence e : (A, a) ≃ (B, b) carries the left half of the hexagon
module Transfer a b e ep : ʃe : ʃA ≃ ʃB ;  e∞ : A∞ ≃ B∞ ;  ♭e∞ : ♭A∞ ≃ ♭B∞
  σ-compat : ʃe (σA x) ≡ σB (e x)       π∞-compat : fst (e∞ w) ≡ e (fst w)
  e∞-pt : e∞ (a , refl) ≡ (b , refl)    j-compat : fst (ε (♭e∞ v)) ≡ e (fst (ε v))
link : BU1conn ≃ Ω³Y₄                  link-pt : link b₀ ≡ refl          -- crisp, pointed
♭G∞-link : ♭ G∞ ≃ ♭ (card 116's lower G∞)     j-link : π∞ (ε (♭G∞-link v)) ≡ link (j v)
-- **card 118's J(X) is the image of card 116's homomorphism j_* : Cl X 0 ♭G∞∙ → Be(X)**
J-link : (O : Being X) → inJ X O ≃ isInIm (Post X 0 j♭∙) (βG.β (link∘ O))
J-link-Be : βG.β (link∘ O) ≡ Being≃Be X O                              -- card 116's bijection
```

So J(X) is a subgroup of the abelian group Be(X), the image of a homomorphism, and both cards are
about one object.

**Not shown:** that J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) is a group isomorphism for the group structure J(X)
inherits from Be(X). The isomorphism above is stated for the structure J(X) inherits as the
image of fHom in H¹(X;♭U(1)) (`J≃im`, `im≅quotient`). Identifying the two structures needs
Ψ : K(♭U(1),1) → BU(1)_conn to be a map of deloopings (its tensor-product structure against loop
composition in Y₄), which is not formalized.

## Comparison with Lean card 102 at X = C_N

- **Lean card 102 (Stage 11)** computes the cohomology side on the cochains of the pass graph:
  H¹(C_N; ℝ) ≅ ℝ, H¹(C_N; ℤ) ≅ ℤ, and J(C_N) = H¹(ℝ)/im H¹(ℤ) ≅ ℝ/ℤ ≅ U(1).
- **Here,** |C_N| ≃ S¹ (card 91), and the library's `H¹[S¹,G]≅G` gives H¹(S¹; ♭ℝ) ≅ ♭ℝ and
  H¹(S¹; ℤ) ≅ ℤ. So the theorem gives J(S¹) ≅ ♭ℝ/ℤ, the same quotient of the reals by the
  integers as Lean's ℝ/ℤ.
- **Status of the comparison:** it is a cross-system comparison, not a formal identification.
  Three steps are not formalized:
  - the X = S¹ instance with the naturality of `H¹[S¹,G]≅G` in G;
  - the identification of Lean's ℝ with ♭ℝ (both are the reals without topology);
  - the harmonic reading ℋ¹ ⊗ 𝔲(1), which needs the cited de Rham and Hodge (card 117, item 2).

## Fidelity audit (Stage 16 review)

Classes: **(a) content** (proves something beyond unfolding definitions); **(b) specification**
(defines the paper's object faithfully, proves nothing about it); **(c) restatement** (true by
definition or by a generic library fact).

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `♭Ab`, `♭Hom`, `εHom`, `BRconn`, `p`, `G∞`, `j`, `fHom`, `gℤ`, `inJ`, `Φ`, `Ψ₂` | (b) | §3.3.1: "J(X) := im(π₀𝓔_ω(X, LeftCorner) → π₀Being_ω(X))" |
| `♭EM₁`, `♭EM₁-nat`, `♭fst-equiv` | (a) ([My] Lemma 2.1.4) | (supporting) |
| `p-infCover`, `ʃBRconn-contr`, `cover≃fib`, `BRconn≃G∞` | (a) | (supporting: G∞ ≃ BR_conn) |
| `♭fstR`, `♭fstU`, `K♭R≃♭G∞` | (a) | (supporting: ♭G∞ ≃ K(♭ℝ,1)) |
| `ε-emb`, `ε-inj₂`, `fib♭π`, `ker→lift`, `lift→ker`, `key`, `Ψ₂-inj` | (a) | (supporting: ker j = im H¹(X;ℤ)) |
| `J→Φ`, `Φ→J`, `ker⊂im`, `im⊂ker`, `J≃im` | (a) | §3.3.5: "For Ω^∞Ê_ω ≃ 𝐁ⁿU(1)_conn, in the indexing of §…, J(X)=Hⁿ(X;ℝ)/Hⁿ(X;ℤ)." (n = 1) |
| `im≅quotient` | (c): the first isomorphism theorem (library) | (the quotient form of the same sentence) |
| `Transfer`, `J-link` (HexagonLink) | (a) | (supporting: one BU(1)_conn with card 116) |
| `link`, `J-link-Be` | (c): DeloopU1's equivalence; unfolding | — |

**Verdict:** **content.** P1 §3.3.5's J(X) = H¹(X;ℝ)/H¹(X;ℤ) at n = 1, with ℝ read as ♭ℝ.

## Differences from the paper

1. **ℝ is ♭ℝ,** the reals as a discrete group. P1's Hⁿ(X; ℝ) is singular cohomology with real
   coefficients. On a crisp X, [X, K(♭ℝ,1)] = [ʃX, K(♭ℝ,1)], because K(♭ℝ,1) is discrete (R♭);
   that is the real cohomology of the homotopy type. Matching ʃX with the singular complex is
   external. Reading classes by closed forms needs the cited `DeRham`, which is not used here.
2. **"Hⁿ(X;ℝ)/Hⁿ(X;ℤ)" means the quotient by the image of H¹(X;ℤ),** which is how P1 uses it at
   C_N ("(ℋ¹⊗𝔲(1))/ℤ"). The map H¹(X;ℤ) → H¹(X;♭ℝ) is the inclusion of the fibre of
   ♭Bπ : ♭BR → ♭BU(1), which is Bℤ (`fib♭π`). That it is the change of coefficients ℤ ⊂ ♭ℝ is not
   separately formalized.
3. **The group structure on J(X)** is that of a subgroup of H¹(X; ♭U(1)) (flat U(1)-bundles),
   through the injective Ψ. Its agreement with card 116's group structure on Being(X) (from the
   delooping Ω²Y₄) is not formalized. J(X) here is card 114's definition for the pointed type
   BU(1)_conn. Card 116's hexagon presents G as Ω³Y₄ ≃ BU(1)_conn, and the transport along that
   crisp pointed equivalence is not formalized.
4. **n ≥ 2** needs the Deligne objects B^n_∇U(1). It stays deferred (Roadmap, Deferred).
5. **Axioms used:** crisp Id-, ♭-, truncation- and S¹-induction; the line R with characteristic 0;
   R♭ in both directions; the form classifiers with FormResolution (♭Λ¹ = ∗; exactness at U(1)).
   Not Kock–Lawvere, ♭𝔻 ≃ 1, ℚ-algebra or de Rham.

**Sign-off:** ☒ approved — 2026-11-26
