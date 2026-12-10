# P3 statements: rows and plain-language lines

Input to `scripts/blueprint.py`, which writes the blueprint's P3 page (`site/p3.html`). The
statements, their numbers and their text come from `papers/CausalTopologicalQuantumFieldTheory.tex`
(the published text, doi:10.5281/zenodo.25067027; its numbered statements are those of the text
of 9 December); the status, cards and ledger group of each row come from
`docs/PaperMap.md` and `docs/Ledger.md`. This file gives, per statement, only what the sources do
not: which PaperMap rows formalize it (`rows`, exact locations, separated by ` ;; `), for a remark
without a row its status from `docs/RemarkAudit.md` (`status`, `cards`), and one line in plain
language (`plain`). `blueprint.py --check` fails if a statement of P3 is missing here, if a row
named here does not exist, or if a PaperMap row that mentions P3 is assigned to no statement.

The lead entries come first on the page.

## lead: The directed cobordism category: End(x) ≅ ℕ and the syntax category (Prop 5.3)
key: prop:no-caps-cups
rows: P3 Prop 5.3(i), first clause ;; P3 Prop 5.3(i), second half ;; P3 Prop 5.3(ii); Cor 5.5(i)
plain: In the directed bordism category the endomorphisms of the point are the powers of one causal step, a copy of (ℕ, +, 0), and this monoid is the syntax category of P1; the step has no inverse.

## lead: The point is not dualizable, so the Cobordism Hypothesis does not determine the CTQFT (Prop 5.3(iii), card 148)
key: prop:no-caps-cups
rows: P3 Prop 5.3(iii) ;; P3 Prop 5.3(iii), second sentence ;; P3 Cor 5.5(iii)
plain: Evaluation and coevaluation do not exist, so the point has no dual; the Cobordism Hypothesis, which classifies theories by a fully dualizable value at the point, therefore says nothing about the CTQFT functor.

## lead: Completeness of the causal syntax (Rem 6.3, card 142)
key: rem:relative-rezk-nerve
rows: P3 Rem 6.3 (rem:relative-rezk-nerve), 1-categorical form
plain: The one-object category of (ℕ, +, 0) is Rezk-complete: its only invertible morphism is the identity, so directedness and completeness coexist for 1-morphisms.

## lead: Bidirectional Stability at U(1) (Thm 3.5)
key: thm:bidirectional
rows: P3 Thm 3.5 (thm:bidirectional) at U(1)
plain: At the U(1) level the forward arrow's obstruction has class n in π₂ of the shape corner, and Spectral Realization constructs a return 2-cell of class −n, so the roundtrip is the identity.

## lead: Charge-as-Witness at U(1) (Thm 4.1)
key: thm:charge-witness
rows: P3 Thm 4.1 (thm:charge-witness) at U(1)
plain: The semantic function Φ sends a charge n to the n-fold concatenation of the generating 2-loop of K(ℤ, 2); it is a group isomorphism ℤ ≅ π₂(K(ℤ, 2)).

## lead: Charge-as-Witness at SU(2) (Thm 4.6)
key: thm:charge-witness-general
rows: P1 §2.3.1 and P3 Rem postnikov-staging, Thm 4.6 and Cor 4.8 at SU(2) ;; P1 §2.3.1 ("precisely when π₁(G)=0") for G a closed manifold; P3 at SU(2)
plain: For SU(2), whose first nontrivial homotopy group is π₃ ≅ ℤ, the shape corner truncates to K(ℤ, 4) and Φ is a group isomorphism onto π₄; this uses the cited shape of closed manifolds (ʃ S³ ≃ S³).

## lead: The k = 0 case (card 186)
key: thm:charge-witness-general
rows: P3 Thm 4.6 (thm:charge-witness-general), EM part ;; P3 Lem 3.1 (lem:delooping-id)
plain: For k = 0, any group E, abelian or not: the first delooping BE has π₁ ≅ E, and Φ₀(e) is the based loop emloop(e), which cancels with emloop(e⁻¹). For k ≥ 1 the group must be abelian. (At U(1), k = 1 and E = ℤ, Φ(n) is the n-fold concatenation of the degree-one 2-loop.)

## def:identity-type
rows: P3 Def identity-type (Semantic Identity Type in DCCT)
plain: The identity type Id_A(a, b) means the space of paths from a to b; for the discrete shape corner it is the ordinary path space.

## def:inhabited
rows: P3 Def inhabited (Inhabited Identity Type)
plain: An identity type is inhabited when it has a term; loop types always are, so what matters below is which class a term carries.

## def:spec
rows: P3 Def spec (The charge of a level)
plain: The charge of a level is the group of large gauge transformations modulo small ones, π₀ of the gauge group.

## rem:spec-correction
status: remark; claim covered (remark audit)
cards: 27, 81, 128, 129
plain: The charge is not the holonomy: holonomy is a continuous phase, the charge is the integer lattice in its kernel.

## def:forward-arrow
rows: P3 Def forward-arrow (Causal Forward Arrow)
plain: Appending a slice to the tower is a directed transition between vacua, and the obstruction it must discharge is the Beck–Chevalley 2-cell η.

## prop:defect
rows: P3 Prop 2.6 (prop:defect)
plain: The second-order identity type at the shape corner is a group ≅ ℤ at U(1); the state's class is n, refl has class 0, and the class cancelling n is −n.

## rem:inhabited-vs-null
status: remark; claim covered (remark audit)
cards: 84
plain: The defect is about the class of a term, not about whether the type has one.

## rem:tension
status: remark; claim covered (remark audit)
cards: 85
plain: The roundtrip is the identity only if the return path carries −[η], so the framework must supply a term of that class.

## lem:delooping-id
rows: P3 Lem 3.1 (lem:delooping-id)
plain: The shape corner truncates to the (k+1)-fold delooping of the obstruction group, and the delooping isomorphism puts the obstruction class in π_{k+1}.

## lem:roundtrip
rows: P3 Lem "Synthesis–Analysis Roundtrip"; P1 Rem "Why A is the shape unit"
plain: Synthesis followed by Analysis returns the shape datum it started from: the pass loses nothing at the corner that seeds it.

## rem:loop-application
status: remark; claim covered (remark audit)
cards: 129
plain: The roundtrip is about the shape component, not about transporting the charge; looping it does not move the charge.

## rem:flatness-holds
status: remark; claim covered (remark audit)
cards: 23, 36, 55, 56, 168
plain: On the one-dimensional base C_N curvature vanishes, and the winding connections have trivial holonomy.

## thm:bidirectional
rows: P3 Thm 3.5 (thm:bidirectional) at U(1)
plain: At U(1) the return 2-cell σ⁻¹ of class −n is constructed from the extracted charge and cancels the obstruction.

## cor:DCCT-suffices
rows: P3 Cor "Constructive Sufficiency", at U(1); every level specified (card 126)
plain: Standard (undirected) cohesive HoTT suffices: the cancelling 2-cell is computed from the charge, not posited.

## rem:inductive-maintenance
status: not a target (metatheoretic; remark audit)
plain: The hexagon is internal to each slice; the directed transition is external, so there is no circularity.

## rem:physical-meaning
status: not a target (interpretive; remark audit)
plain: Measurement is the inverse path: the measured charge determines the cancelling class.

## thm:charge-witness
rows: P3 Thm 4.1 (thm:charge-witness) at U(1)
plain: At U(1), Φ: ℤ → π₂(K(ℤ, 2)) is an explicit group isomorphism, Φ(n) the degree-n class.

## rem:ayala-scope
status: cited (Ayala 2025 Thm 1.0.1); not a target (interpretive)
plain: Via Ayala's theorem the maps into K(ℤ, 2) can be read as moduli of charged points in the cell.

## rem:not-chern
status: remark; claim covered (remark audit)
cards: 102, 81
plain: Over a one-dimensional base every U(1)-bundle is trivial; the charge is a winding number, one suspension below the degree-2 class.

## rem:compactification-halting
rows: P3 Rem compactification-halting
plain: Without compact support the maps from the open disk to K(ℤ, 2) have one component, so there is no invariant to report.

## cor:phi-vs-reg
rows: P3 Cor "Φ and the regulator close the pass on different data" (cor:phi-vs-reg), at U(1)
plain: The regulator returns the flat output and moves nothing in degree two; Φ moves the charge. Neither replaces the other.

## thm:charge-witness-general
rows: P3 Thm 4.6 (thm:charge-witness-general), EM part ;; P3 Thm 4.6, G a connected H-space ;; P1 §2.3.1 ("precisely when π₁(G)=0") for G a closed manifold; P3 at SU(2) ;; P1 §2.3.1 and P3 Rem postnikov-staging, Thm 4.6 and Cor 4.8 at SU(2)
plain: For a connected group G with first homotopy group E = π_k(G) over a base with shape S^k, Φ is a group isomorphism from E to π_{k+1}(K(E, k+1)).

## rem:postnikov-staging
rows: P3 Rem postnikov-staging ;; P1 §2.3.1 and P3 Rem postnikov-staging, Thm 4.6 and Cor 4.8 at SU(2)
plain: Each tower node extracts one Postnikov layer of the structure group; SU(2) is treated one layer at a time.

## cor:tower-verification
rows: P3 Cor 4.8 (Structural Verification of the Tower), at U(1); every level specified (card 126)
plain: At every level satisfying the halting condition, Φ carries the extracted charge to the class that cancels the obstruction.

## thm:type-evaluation
rows: P3 Thm 4.9, proof at U(1)
plain: The class of the witness σ is computed explicitly as a specific element of π_{k+1}, not inferred to exist; at U(1) the charge is the computed winding number.

## cor:spectrum-as-witness-resolution
rows: P3 Cor "Resolution of the Witness Claim" (cor:spectrum-as-witness-resolution) at U(1)
plain: The extracted charge is the witness that cancels the obstruction at each step of the tower.

## def:bord-dir
rows: P3 Def 5.1
plain: The directed cobordism category: points, and directed paths of k edges between them, with the subdivision kept as data.

## rem:why-combinatorial
status: not a target (interpretive; remark audit)
plain: A path of k edges is k interactions, so the subdivision is kept rather than divided out.

## prop:no-caps-cups
rows: P3 Prop 5.3(i), first clause ;; P3 Prop 5.3(i), second half ;; P3 Prop 5.3 (⊗ of 𝒟 is composition), applied to runs ;; P3 Prop 5.3(ii); Cor 5.5(i) ;; P3 Prop 5.3(iii) ;; P3 Prop 5.3(iii), second sentence
plain: End(x) ≅ (ℕ, +, 0), monoidally equivalent to the syntax category; f is not invertible; x is not dualizable, so the Cobordism Hypothesis does not determine the CTQFT.

## prop:bord-free
rows: P3 Prop 5.4; Cor 5.6, first sentence
plain: The directed cobordism category is the free symmetric monoidal category on one object and one endomorphism.

## cor:no-inverse
rows: P3 Prop 5.3(ii); Cor 5.5(i) ;; P3 Cor 5.5(ii) ;; P3 Cor 5.5(iii) ;; P3 Cor 5.5(iv)
plain: End(x) is not a group, there is no closed causal curve, x is not dualizable, and the category is not closed under orientation reversal: all for one reason, no morphism runs backward in time.

## cor:ctqft-automaton
rows: P3 Prop 5.4; Cor 5.6, first sentence ;; P3 Cor 5.6, eq. (automaton) ;; P2 Cor "Causal time is the valuation"; P3 Cor 5.6
plain: A CTQFT is exactly a state space with one endomorphism, the pass; the theory is the iteration of the pass, a deterministic automaton.

## rem:dagger-2cells
status: remark; claim covered (remark audit)
cards: 85, 3
plain: On 2-cells there is an involution, σ ↦ σ⁻¹, which is inversion in π₂; it needs no dualizability.

## rem:automata-duality
status: not a target (interpretive; remark audit)
plain: Reversing a cobordism corresponds to the dual automaton; evolution and observation are dual at both scales.

## thm:caps-as-types
rows: P3 Cor "The computed return path" (thm:caps-as-types) at U(1)
plain: The return 2-cell is Φ(−n) = −Φ(n), computed, and Φ(n) + Φ(−n) = 0.

## rem:no-ctc
status: remark; claim covered (remark audit)
cards: 2, 3, 7
plain: Invertibility is restored for 2-cells only; the step f stays non-invertible.

## rem:kp-group-completion
status: cited (Kenig–Pavlov Cor 4.2.11); not a target
plain: In the Grady–Pavlov geometric framework the analogous monoid is (ℝ≥0, +), and the directedness hypothesis can fail there.

## prop:distinction
rows: P3 §6, the directed HoTT comparison, apart from Rem 6.3 (card 142)
plain: Directed HoTT puts asymmetry inside the type theory; here it is carried outside, by the syntax category.

## rem:directed-univalence
rows: P3 §6, the directed HoTT comparison, apart from Rem 6.3 (card 142)
plain: Rezk completeness, not directed univalence, is what is at issue; Spectral Realization supplies inverses at the level of 2-cells.

## rem:relative-rezk-nerve
rows: P3 Rem 6.3 (rem:relative-rezk-nerve), 1-categorical form
plain: The one-object category of (ℕ, +, 0) is Rezk-complete.

## rem:bhk-interpretation
rows: P3 §6, the directed HoTT comparison, apart from Rem 6.3 (card 142)
plain: The inverse 2-cell is constructed, not merely shown to exist, and the charge is a computable winding number; certified constructively by the Agda rows of Thm 3.5, Thm 4.1, Constructive Sufficiency and, for the winding number, Thm 4.9 (card 196) (README, "Where constructivity is certified"; ledger column *constructive (Agda)*).
