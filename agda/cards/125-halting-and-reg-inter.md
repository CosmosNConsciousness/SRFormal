# Card 125 — Phase (d), items 6 and 7: halting via card 97 on ʃ, and the inter-node regulator

**Status:** specified (Stage 16 audit: classes (b) and (c) only). Checked with `--cubical --safe
--guardedness --cohesion`. No postulates. **One flag for the author** (possible paper change,
item 7).

**Paper reference:** P1 eq. (halting): "𝐁^{k+1}E ≃ τ_{≤k+1}ΠÊ_ω". P1 Def reg-inter (text of
2 December): "The composite assignment just described --- extract by the long exact sequence the
invariant $E$ (the lowest homotopy group of the fiber of the comparison, whose identity is the
class in $\pi_0\hofib(\Gamma\eta_X)\cong\mathrm{Hom}(E,E)$, \S\ref{sec:deloop_detect}) for the
cell $\eta$ seeding level $\omega_{n+1}$ at its test object $X$ (Definition~\ref{def:mech-obs-gen}),
which for a relational cell is built from the spectral data $\sigma_{\le n}$ the tower has
accumulated, select the minimal resolving classifier, and deloop until \eqref{eq:halting} holds ---
is the \emph{inter-node regulator} … It is an assignment between levels rather than a morphism in a
single topos: it carries the discrete output of one tower level to the topological input of the
next." CohesivePlan §8, items 6 and 7. Step 1 of 3 December (quote sync).

**Agda file:** `agda/SRFormal/Cohesion/TowerRegulator.agda` (exports added to `ShapeBU1.agda`)

## Agda statements

```agda
-- item 6: card 97 (`halting`) applied to the shape, at U(1)
halting-U1 : EM∙ ℤAbGroup 2 ≃∙ hLevelTrunc∙ 4 ʃBU∙       -- K(ℤ,2) ≃∙ τ≤2 ʃBU(1); k = 1, E = ℤ
-- item 7, for a relational cell: X a family over the product context A₁ × A₂, σ accumulated
record Extraction σ : E : AbGroup ; k : ℕ
                     π₀≃Hom : ∥ promotion-datum X σ ∥₂ ≃ AbGroupHom E E
                     cls : ∥ promotion-datum X σ ∥₂ ; cls↦id : π₀≃Hom cls ≡ idGroupHom
regInter : (σ : Γ/ (q* s X)) → Extraction σ → Pointed      regInter σ ext = K(E, k+1)
regInter-halts : (card 97's hypotheses for the next corner Ŝ) → regInter σ ext ≃∙ τ≤k+1 Ŝ
```

## How the formal object relates to "an assignment between levels rather than a morphism in a single topos"

Formally, reg^inter is **one function**: from the data of the product context (a family X over
A_{ω₁} × A_{ω₂} and the accumulated section σ, with the extraction) into the universe of pointed
types. In the internal language that is a morphism into the object classifier, defined over the
product context. That is, a morphism in a single topos, over A_{ω₁} × A_{ω₂}.

**Flag (possible paper change), awaiting the author.**

P1's exact sentence (Def reg-inter):

> It is an assignment between levels rather than a morphism in a single topos: it carries the
> discrete output of one tower level to the topological input of the next.

Candidate rewording (from the Stage 16 review), **awaiting the author**:

> It is a morphism over the next level's classifier, into the universe of pointed objects: it
> carries the discrete output of one tower level to the topological input of the next.

How the candidate matches the formal object: `regInter` takes data over A_{ω₁} × A_{ω₂}, the
classifier of the next level, and returns a pointed type. That is, it is a function into the
universe of pointed types, over the next level's classifier. Nothing in the paper or elsewhere in
the repository is changed.

## Fidelity audit (Stage 16 review)

Classes:
- **(a) content:** proves something beyond unfolding definitions.
- **(b) specification:** defines the paper's object faithfully but proves nothing about it.
- **(c) restatement:** true by definition, or by a generic library fact.

| Formal statement | Class | Paper sentence (P1) |
|---|---|---|
| `halting-U1` | (c): card 97 instantiated with card 108's hypotheses | eq. (halting): "𝐁^{k+1}E ≃ τ_{≤k+1}ΠÊ_ω" |
| `Extraction` | (b) | Def reg-inter: "extract by the long exact sequence the invariant $E$ (the lowest homotopy group of the fiber of the comparison, whose identity is the class in $\pi_0\hofib(\Gamma\eta_X)\cong\mathrm{Hom}(E,E)$ …)" |
| `regInter` | (b): K(E, k+1) by definition | Def reg-inter: "… and deloop until (halting) holds — is the inter-node regulator reg^inter : Γ(♭Ê_{ω_n}) ↦ ΠÊ_{ω_{n+1}}" |
| `regInter-halts` | (c): card 97 | Def reg-inter: "deloop until (halting) holds" |
| `U1-level` | (b) | (packaging for card 126) |

**Verdict:** **specification.** reg^inter is a definition in P1, and the card defines it
faithfully. Nothing is proved beyond card 97 (eq. (halting), its own row) and card 108. The flag
on P1's "assignment between levels" sentence stands; it is about the form of the definition, not
a theorem.

## Differences from the paper

1. **E is supplied with its identification.** Since 2 December, E is the lowest homotopy group of
   the fiber of the comparison, and π₀hofib ≅ Hom(E, E) with the class the identity. The record
   carries E, k, the identification π₀ ≅ Hom(E, E) and the class going to id_E, as P1's LES
   produces them. Before 2 December the record had E ≃ π₀ directly; that is the cyclic case
   (Hom(E, E) ≅ E for cyclic E). At U(1), E ≅ ℤ is proved (card 124, Stage 16 review); the
   general E is Step 2 (task of 3 December).
2. **"Select the minimal resolving classifier"** is external input (the model's choice): a
   parameter, as in `TowerSpec` (card 123).
3. **Halting at U(1)** applies card 97 to ʃBU(1), with card 108's hypotheses (1-connected, π₂ ≅ ℤ).
   For BU(1)_conn the same holds through card 111's ʃBU(1)_conn ≃ ʃBU(1).
4. **Axioms used:** those of card 108 (item 6); none beyond HoTT for the generic regInter.

The flag on "an assignment between levels" stays as a note: the 2 December text keeps the
sentence, and the formal object is as described above.

**Sign-off:** ☒ approved — 2026-12-02
