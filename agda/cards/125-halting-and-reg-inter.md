# Card 125 — Phase (d), items 6 and 7: halting via card 97 on ʃ, and the inter-node regulator

**Status:** specified (Stage 16 audit: classes (b) and (c) only). Checked with `--cubical --safe
--guardedness --cohesion`. No postulates. **One flag for the author** (possible paper change,
item 7).

**Paper reference:** P1 eq. (halting): "𝐁^{k+1}E ≃ τ_{≤k+1}ΠÊ_ω". P1 Def reg-inter: "The composite
assignment just described — extract E := π₀(hofib(Γη_X)) by the long exact sequence for the cell
η seeding level ω_{n+1} at its test object X (…), which for a relational cell is built from the
spectral data σ_{≤n} the tower has accumulated, select the minimal resolving classifier, and
deloop until (halting) holds — is the inter-node regulator reg^inter : Γ(♭Ê_{ω_n}) ↦
ΠÊ_{ω_{n+1}}. It is an assignment between levels rather than a morphism in a single topos: it
carries the discrete output of one tower level to the topological input of the next."
CohesivePlan §8, items 6 and 7.

**Agda file:** `agda/SRFormal/Cohesion/TowerRegulator.agda` (exports added to `ShapeBU1.agda`)

## Agda statements

```agda
-- item 6: card 97 (`halting`) applied to the shape, at U(1)
halting-U1 : EM∙ ℤAbGroup 2 ≃∙ hLevelTrunc∙ 4 ʃBU∙       -- K(ℤ,2) ≃∙ τ≤2 ʃBU(1); k = 1, E = ℤ
-- item 7, for a relational cell: X a family over the product context A₁ × A₂, σ accumulated
record Extraction σ : E : AbGroup ; k : ℕ ; E≃π₀ : ∥ promotion-datum X σ ∥₂ ≃ fst E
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
| `Extraction` | (b) | Def reg-inter: "extract E := π₀(hofib(Γη_X)) by the long exact sequence for the cell η seeding level ω_{n+1} at its test object X" |
| `regInter` | (b): K(E, k+1) by definition | Def reg-inter: "… and deloop until (halting) holds — is the inter-node regulator reg^inter : Γ(♭Ê_{ω_n}) ↦ ΠÊ_{ω_{n+1}}" |
| `regInter-halts` | (c): card 97 | Def reg-inter: "deloop until (halting) holds" |
| `U1-level` | (b) | (packaging for card 126) |

**Verdict:** **specification.** reg^inter is a definition in P1, and the card defines it
faithfully. Nothing is proved beyond card 97 (eq. (halting), its own row) and card 108. The flag
on P1's "assignment between levels" sentence stands; it is about the form of the definition, not
a theorem.

## Differences from the paper

1. **E is supplied with its identification.** π₀ of the promotion datum is a set. Its group
   structure, and the degree k, are part of the extraction record, as P1's LES produces them.
   At U(1), E ≅ ℤ is proved (card 124, Stage 16 review).
2. **"Select the minimal resolving classifier"** is external input (the model's choice): a
   parameter, as in `TowerSpec` (card 123).
3. **Halting at U(1)** applies card 97 to ʃBU(1), with card 108's hypotheses (1-connected, π₂ ≅ ℤ).
   For BU(1)_conn the same holds through card 111's ʃBU(1)_conn ≃ ʃBU(1).
4. **Axioms used:** those of card 108 (item 6); none beyond HoTT for the generic regInter.

**Sign-off:** ☐ approved ☐ changes requested
(Not ticked: the Stage 16 audit classes this card as a specification; see the audit section.)
