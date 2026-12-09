# Fidelity audit of the cards, and the remaining work

*Survey after Stage 16, requested in the Stage 16 review:* "Apply the same content /
specification / restatement audit to all earlier cards (1–117), and add the class as a column in
the PaperMap. After that, list the P1–P3 theorems, propositions and lemmas (per the P1–P3 claim
ledgers' 'theorem' entries) that have no card classed as content. That list is the remaining work."

No code. Nothing in the formalization changes. PaperMap gains a Class column and is recounted.

## Classes

- **(a) content:** proves something beyond unfolding definitions.
- **(b) specification:** defines the paper's object faithfully, but proves nothing about it.
- **(c) restatement:** true by definition, or by a generic library fact (Mathlib, agda/cubical,
  or a generic earlier card applied without new argument).

A card's class is that of its strongest statement for the paper statement it is cited for. A card
whose content statements are supporting lemmas only, with the paper's own sentence matched by (b)
or (c), counts as (b) or (c) for that sentence (as cards 121–126 were judged).

**How strict.** "Generic library fact" was read literally:
- a product associating, functoriality, currying, Yoneda, `mul_assoc` and `Fin m ≃ Fin n → m = n`
  are (c);
- a short argument that combines several earlier results is (a);
- a construction with a proof obligation (e.g. coherence isomorphisms built by hand, card 15) is
  (a).

**Definitions are (b)** by this rule, even when faithful. That moves P3 Def 5.1, P2 Def SDR, P2 Def
HDA and the P1 definitions of §2.1–§2.4 out of the formalized count. *Decision for the author:*
whether faithful definitions should be counted separately (e.g. "defined as stated"), rather than
with the restatements.

## Cards 0–117

Cards 118–126 have their own audit sections (Stage 16 review): 118–120 and 124 are (a); 121, 122,
123, 125 and 126 are (b)/(c).

| Card | Title | Class | Basis |
|---|---|---|---|
| [0](../cards/00-definition-BordDir.md) | The definition of Bord^dir_1 | (b) | definition of Bord^dir_1 and its monoidal structure (P3 Def 5.1) |
| [1](../cards/01-End-x-is-N.md) | End(x) ≅ (ℕ, +, 0) | (a) | main results: `endEquiv_f_pow`, `end_x_eq_f_pow` |
| [2](../cards/02-f-not-invertible.md) | f has no inverse; End(x) is not a group | (a) | main results: `f_not_isIso`, `isUnit_end_x_iff`, `end_x_not_group` |
| [3](../cards/03-no-duals.md) | No morphisms change the number of points; x has no duals | (a/c) | mixed: `isEmpty_hom_xPow` is (c), from Fin m ≃ Fin n → m = n; the no-duals statements are (a) |
| [4](../cards/04-freeness.md) | Freeness: evaluation at (x, f) is an equivalence | (a) | main results: `ev_isEquivalence`, `extension_exists`, `extension_unique`, `extensions_iso` |
| [5](../cards/05-Z-f-pow.md) | Z(fⁿ) = Z(f)ⁿ | (c) | Z(fⁿ) = Z(f)ⁿ holds for every functor (functoriality) |
| [6](../cards/06-syntax-category.md) | The syntax category 𝒟 ≃ End(x), as monoidal categories | (a) | main results: `EndDisc.tensorObj_asHom`, `syntaxEquiv_functor_obj`, `syntaxEquiv_isMonoidal` |
| [7](../cards/07-no-closed-curves.md) | No closed causal curves | (c) | End(𝟙) = {id} and no maps between 𝟙 and x^{⊗n}: immediate from the definition (Fin 0) |
| [8](../cards/08-dagger.md) | The dagger: it exists, and every dagger fixes the causal step | (a) | main results: `dagger_f`, `dagger_perm`, `dagger_tensor`, `dagger_braiding` |
| [9](../cards/09-lambda.md) | Λ : 𝒟 ⥤ V, strong monoidal, fixed by Λ(x) | (a) | main results: `Lambda_obj`, `lambda_exists`, `lambda_unique` |
| [10](../cards/10-step-input.md) | The input: a step map for every step | (b) | `StepSpec` is a definition; the Yoneda equivalences are Mathlib's |
| [11](../cards/11-runs-indices.md) | Runs, their indices, and their lengths | (c) | word concatenation and length additivity: list and arithmetic identities |
| [12](../cards/12-classifier.md) | The classifier of a word; active classifier; compatible steps; validity | (b) | `cls`, `active`, `CompatibleSteps` are definitions; the laxator is invertible because finite products associate |
| [13](../cards/13-tower-maps.md) | Tower maps | (b) | the tower maps are definitions; their functoriality and the projection form are unfolding |
| [14](../cards/14-tower-of-slices.md) | The tower of slices | (b) | Mathlib's `Over.map ⊣ Over.pullback` and the iterated-slice equivalence, applied |
| [15](../cards/15-lax-evaluation.md) | The lax evaluation, and why it is not strong | (a) | main results: `Tot.tensorObj_X`, `Tot.associator_hom_top`, `Tot.associator_hom_base`, `Tot.pentagon` |
| [16](../cards/16-pass-graph.md) | The pass graph C_N, its incidence matrix and its Laplacians | (a) | main results: `incidence_apply_of_two_le`, `incidence_mulVec`, `incidence_transpose_mulVec`, `lap0_mulVec` |
| [17](../cards/17-cohomology.md) | Cohomology of C_N: b₀ = b₁ = 1 | (a) | main results: `incidence_mulVec_eq_zero_iff`, `incidence_transpose_mulVec_eq_zero_iff`, `sum_incidence_mulVec`, `ker_incidence` |
| [18](../cards/18-hodge-decomposition.md) | The Hodge decomposition and the Coulomb gauge on C_N | (a) | main results: `exact_dotProduct_harmonic`, `isCompl_range_ker`, `exact_iff_orthogonal_harmonic`, `harmonicProj_harmonic` |
| [19](../cards/19-spectrum.md) | The spectrum of Δ₀ on C_N | (a) | main results: `lap0_psi`, `psi_modEq`, `herm_psi`, `herm_psi_fin` |
| [20](../cards/20-continuum-limit.md) | The continuum limit of the spectrum | (a) | main results: `tendsto_eigenvalue_rescaled` |
| [21](../cards/21-dec-action.md) | The DEC action and the vanishing cross term | (a) | main results: `sum_sq_eq_lap0`, `actionDEC_eq`, `lap0_nonneg`, `windingConn_harmonic` |
| [22](../cards/22-pairing-action.md) | The action of the winding sectors (P1 Lem pairing (ii)) | (a) | main results: `action_windingConn`, `action_windingConn_lattice`, `backgroundField_action` |
| [23](../cards/23-background-holonomy.md) | The background field and the holonomy of the winding sectors | (a) | main results: `hol_add`, `hol_const`, `hol_windingConn`, `backgroundField_increment` |
| [24](../cards/24-winding-complete.md) | Lifted gauge transformations and the winding number | (a) | main results: `periodicity_unique`, `winding_spec`, `winding_eq_div`, `gauge_add_mul` |
| [25](../cards/25-holonomy-invariant.md) | Holonomy is fully gauge invariant | (a) | main results: `sum_incr`, `sum_incr_gauge`, `hol_gaugeAct`, `incr_small` |
| [26](../cards/26-harmonic-preserving.md) | Harmonic-preserving gauge transformations | (a) | main results: `harmonic_preserving_iff`, `harmonic_preserving_delta`, `harmonic_preserving_act`, `thetaM_harmonic_preserving` |
| [27](../cards/27-large-gauge-exact.md) | The large gauge exact sequence | (a) | main results: `sectorHom_apply`, `const_sectorHom`, `holHom_eq_hol`, `large_gauge_exact` |
| [28](../cards/28-discretization.md) | Discretization by large gauge equivalence | (a) | main results: `ker_holHom`, `same_orbit_iff_hol`, `orbit_zero_iff` |
| [29](../cards/29-pairing-gauge-mode.md) | The winding-m gauge transformation is the m-th eigenmode (P1 Lem pairing (i)) | (a) | main results: `gM_eq_sqrt_mul_psi`, `gM_eq_iff`, `gM_injective_of_abs_lt` |
| [30](../cards/30-constructive-winding.md) | The winding is computable (P3 Thm 4.9 at U(1)) | (a) | main results: `winding_eq_windingTurns`, `windingTurns_thetaM`, `thetaM_eq_turns` |
| [31](../cards/31-circle-fundamental-group.md) | π₁(U(1)) ≅ ℤ by the winding number (P1 §4.1) | (a) | main results: `encode_eq_lift`, `encode_decode`, `decode_encode` |
| [32](../cards/32-sdr-definition.md) | Strong deformation retracts | (b) | the SDR and grading structures are definitions |
| [33](../cards/33-discrete-hodge.md) | Discrete Hodge theory on a finite directed graph | (a) | main results: `d_apply`, `dstar_eq_transpose`, `dstar_apply`, `ker_lap0` |
| [34](../cards/34-green-operators.md) | Finite Green's operators | (a) | main results: `green_lap`, `lap_green`, `green_isSymmetric`, `ker_lap` |
| [35](../cards/35-commutation.md) | Commutation of d with the Green's operators | (a) | main results: `T_green`, `adjoint_green`, `d_G0`, `dstar_G1` |
| [36](../cards/36-curvature-vanishes.md) | The curvature sector vanishes on a graph | (c) | Ω² is the zero space (no 2-cells), so d₁ = 0 |
| [37](../cards/37-bv-complex.md) | The doubled BV complex and its nilpotency | (a) | main results: `QBV_sq`, `dRed_adjoint_apply`, `hodge_QBV` |
| [38](../cards/38-bv-cohomology.md) | The cohomology of the BV complex | (a) | main results: `QBV_degree_components`, `ker_d`, `ker_adjd`, `H2_subsingleton` |
| [39](../cards/39-gauge-fixing-laplacian.md) | The gauge-fixing operator gives the Hodge Laplacian, and K^BV = G ∘ Q^GF | (a) | main results: `QBV_QGF_anticomm`, `hodge_QBV_QGF`, `homotBV_eq_green_QGF` |
| [40](../cards/40-hodge-sdr.md) | The antifield-doubled DEC-level SDR, and the un-doubled SDR | (a) | main results: `sdrBV_isGraded`, `sdr_isGraded`, `restrict_Q`, `restrict_homot` |
| [41](../cards/41-forward-propagator.md) | The forward propagator on C_N | (a) | main results: `fwdK_apply`, `cycle_pr1`, `d_fwdK`, `fwdK_d` |
| [42](../cards/42-hamiltonian.md) | Q_BV is Hamiltonian | (a) | main results: `gradC_SBV`, `gradA_SBV`, `gradA'_SBV`, `gradC'_SBV` |
| [43](../cards/43-linearity.md) | Linearity of the inclusion and the vanishing additivity defect | (a) | main results: `H0Equiv_mk`, `gaugeFix_mk`, `gaugeFix_section`, `additivityDefect_eq_zero` |
| [44](../cards/44-hpl.md) | The Homological Perturbation Lemma | (a) | main results: `key`, `iδ_inverse_form`, `invKδ_left`, `pδ_eq` |
| [45](../cards/45-hpl-series.md) | The HPL as geometric series: nilpotent and complete filtered cases | (a) | main results: `Kδ_pow_eq_zero`, `ofNilpotent_iδ`, `ofNilpotent_pδ`, `ofNilpotent_Kδ` |
| [46](../cards/46-interaction-filtration.md) | The interaction filtration, and the perturbation raises filtration degree | (a) | main results: `eq_zero_of_forall_Fil`, `ext_raises`, `kappa_mem_Fil_iff`, `kappa_ext_raises` |
| [47](../cards/47-pass-filtration.md) | The n-th pass contributes at filtration degree n | (a) | main results: `T_sub`, `increment`, `iLin_closed`, `iLin_increment` |
| [48](../cards/48-ell2-alone.md) | The leading coefficient of each pass is built from ℓ₂ alone | (a) | main results: `raises1_bilin_add`, `ell2_alone`, `cauchyKappa_raises` |
| [49](../cards/49-valuation-automaton.md) | Causal time is the valuation: the action of the passes and the automaton | (c) | the pass action is iteration by definition; the automaton is card 4 applied, and its fⁿ law is card 5 |
| [50](../cards/50-convergence.md) | Convergence of the intra-node chain (= P1 Prop 2.5) | (a) | main results: `coeff_stable`, `cauchy`, `tendsto`, `Olim_fixed` |
| [51](../cards/51-causality.md) | "Pass n finishes edge n", and the forward propagator | (a) | main results: `Tc_forward`, `Oc_agree`, `Oc_stationary`, `fwdK_not_strictlyForward` |
| [52](../cards/52-dictionary.md) | The HPL dictionary and Spectral Realization as the geometric HPL | (a) | main results: `interactingSDR_data`, `SR_is_HPL` |
| [53](../cards/53-tensor-lift.md) | Lifting the SDR to tensor powers | (a) | main results: `pow_succ_K_tmul` |
| [54](../cards/54-realization-maps.md) | The class-level setting and the Realization maps | (b) | the class-level hexagon, J, sections and Synthesis maps are definitions |
| [55](../cards/55-unit.md) | Analysis retracts Synthesis | (a) | main results: `mem_J_iff`, `J_eq`, `gaugeFixed_coset`, `synthesis_exists` |
| [56](../cards/56-residual.md) | The residual carries the obstruction | (a) | main results: `residual_eq`, `residual_mem`, `residual_determines`, `residual_eq_zero_iff` |
| [57](../cards/57-coreflection.md) | The split idempotent and the gauge-fixed sector | (a) | main results: `SA_idem`, `SA_range`, `GF_eq`, `J_subset_GF` |
| [58](../cards/58-total-space.md) | The total space and the split idempotent | (a) | main results: `total_split`, `kerA_extension` |
| [59](../cards/59-additivity-defect.md) | The additivity defect | (a) | main results: `addDefect_mem`, `delta_vanishes` |
| [60](../cards/60-section-torsor.md) | The sections of q form a torsor | (a) | main results: `section_torsor`, `section_torsor_free`, `additive_section_torsor` |
| [61](../cards/61-u1-instance.md) | The U(1) instance at X = C_N | (a) | main results: `u1_Bc_trivial`, `u1_residual_zero`, `u1_GF_univ`, `u1_J_top` |
| [62](../cards/62-roundtrip.md) | The Synthesis–Analysis roundtrip on classes | (a) | main results: `S_flat_iff`, `roundtrip` |
| [63](../cards/63-causal-domain.md) | The causal domain and no spacelike separation | (a) | main results: `no_perp`, `no_perp_Ioo`, `CI.le_def`, `CI.toSet_nonempty` |
| [64](../cards/64-causal-covers.md) | Causal covers; the local-to-global axiom for finite covers | (a) | main results: `example_not_causal_cover`, `finite_causal_cover_mem` |
| [65](../cards/65-discrete-cfa.md) | The discrete causal factorization algebra: unit and associativity | (c) | k[G] on every interval; ι and ν are algebra maps and multiplication; associativity is `mul_assoc` |
| [66](../cards/66-cfa-local-constancy.md) | Local constancy of the discrete CFA | (c) | ι is the identity of k[G] between nonempty intervals, so it is bijective |
| [67](../cards/67-cfa-commutativity.md) | The product is commutative exactly when G is abelian | (a) | main results: `ν_comm_iff` |
| [68](../cards/68-e1-discrete.md) | The discrete content of the E₁ proposition | (c) | ν is the product of k[G] by definition |
| [69](../cards/69-precubical-hda.md) | Precubical sets, HDAs, pass graphs and C_N | (b) | precubical sets, one-dimensional HDAs and C_N are definitions |
| [70](../cards/70-tensor-pass-graphs.md) | The tensor product of pass graphs | (c) | the tensor of pass graphs is a definition; its cube sets are computed by unfolding (`rfl`) |
| [71](../cards/71-cubical-chains.md) | The cubical chain complex and ∂_□² = 0 | (a) | main results: `bdGen_eq`, `bd_bdGen`, `bd_bd` |
| [72](../cards/72-brackets-i.md) | Cochains, the Serre-diagonal cup, ℓ₁ and ℓ₂; Thm "The brackets" (i) | (a) | main results: `src_ea`, `d1_d0`, `l00_antisymm`, `l11_symm` |
| [73](../cards/73-brackets-ii.md) | Thm "The brackets" (ii): the abelian case | (a) | main results: `l2_abelian` |
| [74](../cards/74-brackets-iii.md) | Thm "The brackets" (iii): the Jacobiator on an edge | (a) | main results: `jacobiator_edge`, `jacobiator_ne_zero` |
| [75](../cards/75-plaquette-bch.md) | Plaquette holonomy and the discrete Maurer–Cartan expression | (a) | main results: `expT_four`, `q4_mul`, `logT_one_add`, `logT_four` |
| [76](../cards/76-flat-square.md) | Flatness ⇔ vanishing bracket | (a) | main results: `flat_log`, `flat_square` |
| [77](../cards/77-curvature.md) | Obstruction ⇔ curvature | (a) | main results: `curvature` |
| [78](../cards/78-interaction-vertices.md) | The interaction vertices | (c) | δ = ½ℓ₂ is the definition of mc; the quadratic scaling is bilinearity |
| [79](../cards/79-abelian-sector.md) | The abelian sector | (a) | main results: `abelian_sector` |
| [80](../agda/cards/80-circle-encode-decode.md) | ΩS¹ ≃ ℤ by encode–decode | (a) | main results: `cover-fibre`, `cover-loop`, `decode-zero`, `decode-pos` |
| [81](../agda/cards/81-two-Z.md) | The suspension identification of the two integer groups | (a) | main results: `susp-H̃`, `susp-iso`, `Σ₁-explicit`, `χ₁` |
| [82](../agda/cards/82-large-gauge-homotopy.md) | π₀(S¹ → K(ℤ,1)) ≅ H¹(S¹; ℤ) ≅ ℤ, with the winding reading | (a) | main results: `K₁≃S¹`, `H¹-is-π₀Map`, `π₀Map-S¹≅H¹`, `charge` |
| [83](../agda/cards/83-delooping-iso.md) | The iterated-delooping isomorphism E ≅ π_{k+1}(K(E, k+1)) | (a) | main results: `πDeloop`, `ΩDeloop`, `EM≃∙ΩEM+1`, `π₁EM` |
| [84](../agda/cards/84-identity-type-defect.md) | The pre-spectral identity type defect: its type-theoretic content | (a) | main results: `Id²-is-Ω²`, `Id²≃ℤ`, `isSetId²`, `class` |
| [85](../agda/cards/85-bidirectional-stability.md) | Bidirectional Stability at U(1): the class equation | (a) | main results: `ε`, `ε*ι≡Σu`, `class-equation`, `class-is-charge` |
| [86](../agda/cards/86-charge-as-witness.md) | Charge-as-Witness at U(1) | (a) | main results: `Φ`, `Φ-maps`, `Φ-maps-type`, `Φ-hom` |
| [87](../agda/cards/87-charge-as-witness-general.md) | Charge-as-Witness, general stage: the Eilenberg–MacLane part | (a) | main results: `ΩK≃E`, `isSetΩK`, `Φ`, `Φ-loop-class` |
| [88](../agda/cards/88-charge-as-witness-hspace.md) | Charge-as-Witness, general stage, with G an H-space | (a) | main results: `free≅based`, `charge≅π`, `Φ-G`, `Φ-G-hom` |
| [89](../agda/cards/89-delooping-nonabelian.md) | The delooping isomorphism at k = 0, for any group | (c) | ΩBE ≅ E is agda/cubical's `ΩEM₁Iso` |
| [90](../cards/90-rfold-cubes.md) | The n-cubes of 𝒢₁ ⊗ ⋯ ⊗ 𝒢_r, for every r | (a) | main results: `tensorN_no_higher` |
| [91](../agda/cards/91-cycle-graph-pi1.md) | The pass graph C_N is the circle: π₁(C_N) ≅ ℤ | (a) | main results: `e`, `close`, `pathTo`, `Cyc≅S¹` |
| [92](../agda/cards/92-charge-group.md) | The charge group at k = 1: Φ_G is a group isomorphism | (a) | main results: `conj`, `conj-∙`, `conj-natural`, `EH-H` |
| [93](../agda/cards/93-charge-without-hypothesis.md) | Φ_G with E = π_k(G): π_k of a connected H-space is abelian | (a) | main results: `cong₂Funct'`, `EH-H'`, `loop-comm`, `π-ab-iso` |
| [94](../cards/94-bch-banach.md) | Plaquette holonomy with an O(t³) remainder in a Banach algebra | (a) | main results: `exp_taylor2`, `Expands.mul`, `expands_exp`, `expands_exp_smul` |
| [95](../agda/cards/95-em1-recognition.md) | Eilenberg–MacLane recognition at n = 1 | (a) | main results: `Conn`, `connected-ΩEquiv→Equiv`, `φ`, `φ-hom` |
| [96](../agda/cards/96-em-recognition.md) | Eilenberg–MacLane recognition for every n | (a) | main results: `F-raw`, `F`, `cong-F`, `F-Ω` |
| [97](../agda/cards/97-halting-form.md) | The halting form: τ_{≤k+1} X ≃∙ K(E, k+1) | (a) | main results: `halting`, `τ₂S²≃∙K₂` |
| [98](../agda/cards/98-postnikov-map.md) | The Postnikov map G → τ_{≤k} G ≃∙ K(π_k G, k) | (a) | main results: `postnikov₁` |
| [99](../agda/cards/99-u1-em.md) | At U(1): S¹ ≃∙ K(ℤ,1), and the two models of K(ℤ,2) agree | (a) | main results: `S¹≃∙K₁`, `K₂-models`, `τ₂S²≃∙K₂`, `ʃU1≃∙S¹` |
| [100](../agda/cards/100-charge-group-all-k.md) | The charge group for every k: Φ_G is a group isomorphism | (a) | main results: `conj-2loop`, `K`, `Ωμ`, `Ωμ∙` |
| [101](../cards/101-wreath-product.md) | The hom-sets of Bord^dir_1: End(x^{⊗n}) ≅ ℕ ≀ Sₙ | (a) | main results: `Wreath.eq_ofLen_mul_ofPerm`, `BordDir.endWreath_f`, `FreeSym.end_decomp`, `FreeSym.end_decomp_unique` |
| [102](../cards/102-flat-holonomy-CN.md) | The flat holonomy J(C_N) at the U(1) level | (a) | main results: `incidence_partialSum`, `range_d_eq_ker_sum`, `H1Equiv_mk`, `H2_eq_zero` |
| [103](../agda/cards/103-sphere-J.md) | The X = S² case: H¹(S²; G) = 0 and J(S²) = 0 | (a) | main results: `S²→K₁-const`, `H¹S²≡0`, `isContr-H¹S²`, `H¹S²≅0` |
| [104](../agda/cards/104-cohesion-axioms.md) | The synthetic cohesive layer: ♭ and the axioms | (b) | the ♭ modality and the axioms are definitions and types (parameters) |
| [105](../agda/cards/105-flat-discrete.md) | Identifications in ♭, and discreteness of S¹ | (a) | main results: `con≡`, `con≡-refl`, `flat-path`, `cong-ε-is-ε` |
| [106](../agda/cards/106-shape-circle.md) | ʃU(1) ≃ S¹, with the coequalizer R/ℤ identified with U(1) ([Sh] Thm 9.2) | (a) | main results: `shiftPow`, `substP`, `isSetΣP`, `ua→-glue` |
| [107](../agda/cards/107-u1-fibre.md) | Nullification lemmas, U(1) = R/ℤ, and the fibre of BR → BU(1) | (a) | main results: `conn-const`, `precomp-equiv`, `null-yoneda`, `descent` |
| [108](../agda/cards/108-shape-BU1.md) | ʃBU(1) ≃∙ K(ℤ,2) | (a) | main results: `BAut`, `ʃBU≃∙K₂`, `ʃBU1≃∙K₂`, `ʃforget` |
| [109](../agda/cards/109-form-classifiers.md) | The form classifiers (Myers' Assumption 1), and ʃΛᵏ = ∗ | (b) | the form classifiers are a cited hypothesis (a type); `Λ-contractible` ([My] Lemma 3.1.5) is (a) but supporting |
| [110](../agda/cards/110-modal-fracture-hexagon.md) | The modal fracture hexagon (Myers Thm 2.4.2) | (a) | main results: `♭-discrete`, `flat-fib`, `flat-fib-triangle`, `flat-pullback` |
| [111](../agda/cards/111-BU1-conn.md) | BU(1)_conn → BU(1) is a ʃ-equivalence; ʃBU(1)_conn ≃∙ K(ℤ,2) | (a) | main results: `ʃforget`, `ʃBU1conn≃∙K₂` |
| [112](../agda/cards/112-no-section.md) | q has no section as a morphism (P1 §3.3.2); the hexagon at U(1) | (a) | main results: `♭g-contr`, `no-crisp-section`, `Ωʃg≃♭G∞`, `isSet-g` |
| [113](../agda/cards/113-class-sequences.md) | Exactness of the class sequences from the fracture squares | (a) | main results: `square`, `exact-right`, `ker-q→`, `ker-q←` |
| [114](../agda/cards/114-flat-holonomy-J.md) | J(X), the image of the left corner | (a) | main results: `J-ker`, `ker-J` |
| [115](../agda/cards/115-delooped-hexagon.md) | The delooped hexagon and the class groups | (a) | main results: `Ωfib≃`, `LoopClasses.β`, `Cl-loop-comm`, `shape-fibre-φ` |
| [116](../agda/cards/116-class-groups-U1.md) | The class sequences at U(1) as exact sequences of abelian groups | (a) | main results: `ΩY`, `Y₁≃BU1conn`, `Ω³Y₄≃BU1conn`, `Being≃Be` |
| [117](../agda/cards/117-flat-holonomy-n1.md) | J(X) = H¹(X; ℝ)/H¹(X; ℤ) at n = 1: the first step, and what is missing | (a) | main results: `ΩBU1conn≃ker`, `ker≃♭U`, `ΩBU1conn≃♭U` |

**Totals (cards 0–117):** 96 content (a), 10 specification (b), 11 restatement (c), and card 3
mixed. Of the (a) cards, 109's content is supporting only; the hypothesis itself is (b).

**Effect on the PaperMap** (Class column, recount):
- 22 rows leave the formalized count. They stay in their tables, marked (b) or (c).
- Counts: **P1 31, P2 40, P3 14; total 85** (67 Lean, 18 Agda); 27 specified.
- Before the full audit, after the Stage 16 review: 107.

## The remaining work

Source: no "claim ledger" files exist in the repository. The list below takes every `theorem`,
`proposition`, `lemma` and `corollary` environment of the three papers in `papers/*.tex`: 18 in P1,
35 in P2, 16 in P3; 69 in all. Definitions and remarks are not included. Each environment was
matched to its PaperMap rows and cards.

**Covered by a content card:** 44 of the 69. Card 86's `Φ-neg` is P3 Cor "The computed return
path" (Φ(−n) = −Φ(n)), which has no row of its own; a row should be added.

**No content card, or content for part only (25):**

| # | Paper | Statement | Cards now | What content would need |
|---|---|---|---|---|
| 1 | P1 | Prop "The relational obstruction is carried by the data" (prop:mu-eta) | 121 (μ), 123 (cells), both (b)/(c) | the mate along μ, and "non-invertible exactly where the data do not extend": a theorem about a cell at given test data, e.g. at U(1) with card 124's test object |
| 2 | P1 | Prop "Stability is a property of the seeding mechanism" | none | Mechanisms 1 and 2 (Def mech-obs-gen) as data of a tower, and the pass-independence of a Mechanism 1 class; a TowerSpec with passes (card 123 has no pass dynamics) |
| 3 | P1 | Lem "Failure modes of the compactness condition" | none | spectral theory on non-compact bases (continuous spectrum, compact resolvent): analysis out of reach in both systems |
| 4 | P1 | Lem "The extracted coefficient object is 1-truncated" | none as stated | at n = 1 nearly in hand: ♭BU(1)_conn ≃ ♭BU(1) ≃ K(♭U(1),1) (card 118's `♭fstU`, `♭EM₁`). Estimate: 1 day for the n = 1 statement |
| 5 | P1 | Thm 5.1 "Lie Differentiation of the Synthesized State" | none | Lie algebroids and Lie differentiation of groupoids; the Atiyah sequence. Out of reach (Roadmap) |
| 6 | P1 | Cor "Emergence of the BRST Operator" | none | depends on Thm 5.1 |
| 7 | P1 | Cor "Emergence of the Ghost Field" | none | depends on Thm 5.1 |
| 8 | P1 | Cor "The Russian Formula" | none | depends on Thm 5.1 |
| 9 | P2 | Thm "Lurie" | none | cited theorem (phase E, docs/SurveyEF.md §1) |
| 10 | P2 | Prop "Unitality and Associativity" | 65 (c) | in the discrete model it is `mul_assoc`; content needs the homotopy-level F(I) = C_•(ΩΓ(♭Ê\|_I); k) |
| 11 | P2 | Prop "Local Constancy" | 66 (c) | the same: in the discrete model ι is the identity |
| 12 | P2 | Thm "Cubical Dold–Kan" | none | cited theorem (phase E) |
| 13 | P2 | Cor "The interaction vertices" | 78 (c) | the k ≥ 3 vertices (ℓ_k); through second order it is a definition |
| 14 | P2 | Prop "The causal slice is an E₁-algebra" | 68 (c) | Lurie (phase E), or a proved 1-categorical form (phase E, E1) |
| 15 | P2 | Prop "Vanishing of the Curvature Sector on a Graph" | 36 (c) | none possible: the statement is true by definition on a graph. Recommend recording it as such, not as work |
| 16 | P2 | Cor "Causal time is the valuation" | 49 (c) | it is card 4 (a) applied with card 5 (c); a content form would state the valuation v(O_n) = n on the filtration, which cards 47 and 50 nearly give |
| 17 | P2 | Main Theorem (thm:main) | parts | (ii) and (iv) content, restricted; (i) restatement in the discrete model; (iii) out of reach |
| 18 | P2 | Cor "Analysis Projection = HPL Projection π_int; the BV Pushforward" | 52 (a), part | the classical pushforward is content; the quantum BV pushforward is out of reach |
| 19 | P3 | Cor "Constructive Sufficiency" | 126 (b)/(c) | per level: σ_SR = (obstruction)⁻¹ is card 85 at U(1); "every level" needs a hexagon per level |
| 20 | P3 | Cor "Φ and the regulator close the pass on different data" | none | ΓÊ_ω ≃ BU(1)^disc 1-truncated (item 4), so reg^intra carries nothing in degree 2, against Φ landing in π₂. At U(1) reachable after item 4 (about 2 days) |
| 21 | P3 | Cor "Structural Verification of the Tower" (Cor 4.8) | 126 (b)/(c) | as item 19 |
| 22 | P3 | Cor "Resolution of the Witness Claim" | none | assembles Thm 4.9 (card 30) and Charge-as-Witness (cards 86, 87): a restatement at best |
| 23 | P3 | Prop 5.3 (endomorphism monoid, syntax category) | 1, 2, 6 (a); 3 (c) for (iii) | (iii) by the causal-geometry argument rather than counting points |
| 24 | P3 | Cor 5.5 (directedness, dualizability, closed causal curves) | 2, 3, 8 (a); 7 (c) for (ii) | (ii) is true by definition in the combinatorial model; a content form needs the geometric bordisms |
| 25 | P3 | Cor 5.6 (the CTQFT is a deterministic automaton) | 4 (a); 5 (c) for eq. (automaton) | eq. (automaton) holds for every functor; nothing further to prove |

**Reading the list.**
- **Reachable soon:** items 4 and 20 (U(1), 1–3 days); item 16 (a valuation statement from cards
  47 and 50, 1–2 days); item 1 at U(1) (about a week).
- **Reachable with a decision:** item 14 through a proved 1-categorical Lurie (phase E, E1), 1–2
  weeks; item 2 needs a pass dynamics for TowerSpec.
- **True by definition, nothing to do:** items 15, 24 (ii), 25.
- **Out of reach:** items 3, 5–8; items 9 and 12 are cited theorems; the remaining parts of 17
  and 18.

## Stage 17: status of the 25

Stage 17 worked the list easiest first. Every new card is class (a) and has a non-vacuity note.

| # | Statement | Stage 17 |
|---|---|---|
| 1 | P1 Prop "The relational obstruction is carried by the data" | **specification only.** Its clauses are formal consequences of definitions: μ is an equivalence (products associate), cells of equivalences are invertible (univalence), and "non-invertible exactly where the data do not extend" is the definition of isEquiv (cards 121, 123). Moved on |
| 2 | P1 Prop "Stability is a property of the seeding mechanism" | **out of reach** (no formal statement): Mechanisms 1 and 2 as tower data and a dynamics of obstruction classes over passes are missing. Done at U(1) in Stage 19 (card 134) |
| 3 | P1 Lem "Failure modes of the compactness condition" | out of reach (spectral analysis on non-compact bases); part (iii) done in Stage 19 (card 135) |
| 4 | P1 Lem "The extracted coefficient object is 1-truncated" | **done at n = 1**, card 128 |
| 5–8 | P1 Thm 5.1 and Cors BRST, ghost, Russian formula | out of reach (Lie algebroids, Lie differentiation of groupoids) |
| 9 | P2 Thm "Lurie" | not cited (author decision). **Flagged:** the 1-categorical form was to serve "P2's B_ω ≅ k[G^δ]", which does not occur in P2 as in the repository (21 Nov 2026). The nearest sentence, line 274: "For contractible I one has ΩΓ(♭Ê\|_I) ≃ ΩΓÊ_ω, which for Ê_ω = BG_conn is the group G^disc of holonomies". Not done, pending the author |
| 9′ | (Stage 18) the 1-categorical Lurie form for P2 Prop prop:directed-LE | **restatement, skipped**: in cards 65–68 the multiplication ν is defined as the product of k[G], ι is the identity, and `E1_discrete` is `rfl`; the extension to finite disjoint unions does not change the algebra on an interval |
| 10 | P2 Prop "Unitality and Associativity" | (c) in the discrete model; content needs the homotopy-level F(I) = C_•(ΩΓ(♭Ê\|_I); k). Out of reach in Lean |
| 11 | P2 Prop "Local Constancy" | as 10 |
| 12 | P2 Thm "Cubical Dold–Kan" | not cited (author decision); no consumer in the formalization |
| 13 | P2 Cor "The interaction vertices" | **done through ℓ₃** on C_N, card 133 (the lattice gauge generator, with P2's ℓ₂-restriction claim proved) |
| 14 | P2 Prop "The causal slice is an E₁-algebra" | as 10; the 1-categorical Lurie (item 9) would give it on underlying objects |
| 15 | P2 Prop "Vanishing of the Curvature Sector on a Graph" | true by definition (no 2-cells); nothing to prove |
| 16 | P2 Cor "Causal time is the valuation" | **done**, card 132 (the exact order of each increment, decided by ℓ₂ alone) |
| 17 | P2 Main Theorem | parts: (ii) gains ℓ₃ (card 133); (iii) out of reach; (i) discrete model |
| 18 | P2 Cor "Analysis Projection = π_int; the BV Pushforward" | classical part card 52; quantum part out of reach. Phase E's "master equation ⇔ Q_BV² = 0" cannot be stated non-vacuously in the repository's even model: **card 42's `master_equation` holds for every S** (audit correction: (c)). Needs Grassmann-odd ghosts (3–4 weeks) |
| 19 | P3 Cor "Constructive Sufficiency" | **done at U(1)** (cards 127, 85): the inverse 2-cell is built from the computed class. "Every level" stays specified (card 126) |
| 20 | P3 Cor "Φ and the regulator close the pass on different data" | **done at U(1)**, card 129 |
| 21 | P3 Cor 4.8 | **done at U(1)** (cards 131, 125, 108). "Every level" stays specified (card 126) |
| 22 | P3 Cor "Resolution of the Witness Claim" | **done at U(1)**, card 131 |
| 23 | P3 Prop 5.3(iii) | true by a generic fact in the combinatorial model; nothing to prove |
| 24 | P3 Cor 5.5(ii) | true by definition; nothing to prove |
| 25 | P3 Cor 5.6, eq. (automaton) | true for every functor; nothing to prove |

Also in Stage 17:
- the computed return path (card 127);
- J(X) ≅ H¹(X;♭ℝ)/H¹(X;ℤ) as groups with Be(X)'s structure (card 130).

**Still remaining:**
- out of reach: items 3, 5–8, 10, 11 and the quantum part of 18;
- the Grassmann model (18);
- item 9, which waits for the author's target sentence;
- items 1 and 2, which are specification only;
- "every level" in 19 and 21, which needs a hexagon per level (non-abelian levels).

## Stage 19: the last three items

Each item was timeboxed. All three landed as class (a); one sub-item is recorded as blocked.

| # | Statement | Stage 19 |
|---|---|---|
| 2 | P1 Prop "Stability is a property of the seeding mechanism" | **done at U(1)**, card 134. With passes indexed by any type D, the intrinsic cell's class set is D → ℤ and the shape cell's class is the constant 1: it depends only on the classifier. The relational half varies: one family over S¹ and two pass data, one with a contractible promotion datum and one with an empty one |
| 3 | P1 Lem "Failure modes of the compactness condition" | **part (iii) done**, card 135: ʃRᵐ ≃ 1, every map to Rᵐ has a constant shape, the projection's cell is invertible, and Rᵐ carries no class and no charge. Parts (i) and (ii) stay out of reach (spectral analysis on non-compact bases) |
| 13 | P2 Cor "The interaction vertices" | **all orders in the gauge generator**, card 136 (Lean): the generator as the Bernoulli series in ad_A, with dexp = e^A φ̃(ad_A), proved to solve the gauge equation for every nilpotent A, and equal to card 133's through ℓ₃. **Blocked:** the L∞ relations on C_N. With Grassmann-even ghosts the ghost bracket ½[c,c] vanishes, so the relations hold trivially and say nothing; a non-vacuous form needs Grassmann-odd ghosts (the Deferred item, 3–4 weeks) |

**Still remaining after Stage 19:**
- out of reach: items 3 (i)–(ii), 5–8, 10, 11, the quantum part of 18, and the L∞ relations of
  13;
- the Grassmann model (18, 13), deferred;
- items 1, 9, 12, 14, 15, 23–25: specification only, cited, or true by definition, as recorded
  above;
- "every level" in 19 and 21.

## Stage 21: Grassmann-odd ghosts (Deferred item 11)

Milestones M1–M6 of [`SurveyStage20.md`](SurveyStage20.md), all class (a), each with a non-vacuity
note.

| Card | Content | Class |
|---|---|---|
| 137 | super functions `Λ ⊗ P`: supercommutativity, odd and even derivatives, vector fields, superderivations fixed by generators | (a) |
| 138 | the BV antibracket with P2's pairing signs; `Q_S² = ½ Q_{(S,S)}` | (a) |
| 139 | P2 Prop "Q_BV is Hamiltonian" in the odd model: the four formulas, and `{S,S} = 0 ⇔ Q_BV² = 0` for every quadratic action; replaces card 42's (c) `master_equation` | (a) |
| 140 | the lattice gauge algebra closes with odd ghosts (gl_n, based ghosts, Bernoulli generator); `D(e^A) = e^A φ̃(ad_A) DA` at all orders; with even ghosts it does not close | (a) |
| 141 | the lattice master action: `(S, −) = V` on fields, the master equation and `Q_S² = 0` order by order in ϰ; the homotopy Jacobi identity on P2's inputs, which pins the Bernoulli coefficient 1/12 | (a) |

**Removed from "out of reach":** P2's master equation ⇔ Q_BV² = 0, and the L∞-relations of the
structure extending ℓ₁.

**Paper finding (awaiting the author), card 141:** P2 §sec:sdr-lift (line 978) puts the ghosts in
Ω⁰_red ⊗ 𝔤, which is not closed under the ghost bracket for non-abelian 𝔤. The formalization uses
based ghosts, P2's convention for the forward propagator.


## Stages 23 and 25: Agda cards 142, 143

| Card | Content | Class |
|---|---|---|
| 142 | P3 Rem 6.3: B(ℕ,+,0) is univalent (Rezk-complete), B(ℤ/2) is not; univalence of B(M) ⇔ the unit is the only invertible element | (a) |
| 143 | P1 §3.1.2's U(1) clause: classes at a circle test object into Π♭_dR Ê_ω (Ê_ω = BU(1)_conn) are trivial, with no de Rham hypothesis; the general lemma for a discrete, simply connected target; non-vacuity: the corner is not contractible, and Z = S¹ shows the loop hypothesis is needed | (a) |

## Stage 25: P1 §5 on a local patch (Lean cards 144–147)

| Card | Content | Class |
|---|---|---|
| 144 | the local Atiyah algebroid (Lie algebroid laws, abelian isotropy, δ_f b = −df); its CE differential with odd ghosts: d̂ = d + s, d̂² = d² = s² = 0, ds + sd = 0 | (a) |
| 145 | the ghost ϖ is the Maurer–Cartan form of the isotropy and the isotropy component of ω̂ = b − ϖ; [N_gh, s] = s, [N_gh, d] = 0 | (a) |
| 146 | s b = dϖ and s ϖ = 0 computed from d̂; (d + s)(b − ϖ) = db; horizontality; non-vacuity: s b ≠ 0, F ≠ 0, the wrong ghost sign fails | (a) |
| 147 | P1 Thm 5.1's patching computation: compatibility with the gluing ⇔ f_i − f_j = i_v d ln g_ij; L_{g_ij} closed under the bracket. Cited-dependent (Atiyah 1957), not counted | (a), cited |

## Stage 26: card 148

| Card | Content | Class |
|---|---|---|
| 148 | P3 Prop 5.3(iii), second sentence: the CH does not determine Z_CTQFT — x is not dualizable, and some strong symmetric monoidal Z sends x to a non-dualizable object (Bool in (Type, ×)); the CH cited, its conclusion's form only | (a) |

## Step 1: cards 149–154, and updates to 139, 143

| Card | Content | Class |
|---|---|---|
| 149 | P3 Def inhabited (Agda): ∥a ≡ b∥₁; loop types inhabited; two inhabitants with different classes | (b) |
| 150 | P3 Rem compactification-halting: Map(R×R, K(ℤ,2)) ≃ K(ℤ,2), components a point | (a) |
| 151 | P1 Rem flat-vs-charge: ∥S¹ → K(A,1)∥₂ ≅ A; the flat output's classes ≅ ♭U(1) | (a) |
| 152 | P2 Rems: ∂_□ x ≠ 0 for distinct edges; C²(HDA) ≠ 0 for two processes, 0 on C_N | (a) |
| 153 | P1 Rem no-strict-adjunction: no counit S_hA ⇒ id when ker A ≠ 0; at U(1) over C_N | (a) |
| 154 | P2 Def complex-B: H ⊕ H with ∂_free = Q_BV restricted, which vanishes | (b) |
| 139 (update) | the ghost-number derivation N; [N, s] = s | (a) |
| 143 (update) | q surjective on classes at circle test objects; Π♭_dR Ê_ω ≃∙ K(♭ℝ, 2) | (a) |

## Step 2: cards 155–159

| Card | Content | Class |
|---|---|---|
| 155 | P1 Def mech-obs-gen: the cell of q as the unit of q* ⊣ Π_q; on sections it is restriction; ηcov, ηrel on the object of comparisons, the three kinds of q, the test object, the class | (b) |
| 156 | P1 §2.3.1: the intrinsic cell (unit whiskered by π*) is invertible exactly when q is an equivalence; not invertible for 1 → S¹ | (a) |
| 157 | P1 Prop mu-eta internally: μ, the Cartesian square, the mate along μ; non-vacuity: the relational cell between the helix and constant ℤ is not invertible | (c) |
| 158 | P1 §2 tower internally: runs and indices (concatenate), inForce, μrun, towerMap, Tower (input typed), base change strictly functorial, iterated slice, TowerObstructions (obstruction computed) | (b) |
| 159 | P3 Def forward-arrow: the vacua, the slicing transition carrying one to the other, the cell of the node | (b) |

## Step 3: cards 160–164

| Card | Content | Class |
|---|---|---|
| 160 | Ω-spectra, toSpectrum (ℤ-indexed), shifts, H A, Σ²Hℤ, SpEquiv; the classes π₀(X → E₀) form an abelian group | (b); (a) generic |
| 161 | ♭ and ʃ on crisp spectra, levelwise (ʃ needs connected levels); the zero spectrum is in Becoming | (b) |
| 162 | P1 Def being-becoming: Being = spectra, Becoming = ♭-modal crisp spectra, Being(X), Becoming(X) | (b) |
| 163 | P1 eq. (u1-shape): ΠÊ_U(1) ≃ Σ²Hℤ as spectra; the hexagon at every level of Ê_U(1) | (a) |
| 164 | P1 §3.1.2 closed-manifold clause, conditional on DeRham and [My] §3.3's identification | (a), cited-dependent |

## Step 4: cards 165–168

| Card | Content | Class |
|---|---|---|
| 165 | universal covers through a shape map; the cover is an equivalence iff π₁(ΩX) is trivial | (a), generic |
| 166 | the intrinsic cell of every crisp G is invertible iff π₁(ʃG) is trivial; Rem classifying-objects-status; Rem shape-corner-identification; U(1) not silent, R silent | (a) |
| 167 | cited: the shape of a closed manifold is its homotopy type (spheres); a G with the 3-sphere as manifold is silent | cited |
| 168 | Stage 6's choice-free class-level theorems in Agda; Rem no-curvature-detection | (a), (c) |

## Step 5: card 169

| Card | Content | Class |
|---|---|---|
| 169 | P1 Thm 5.1 on the chart model: invariant derivations are exactly v + f ∂_θ (Atiyah, proved); gluing-compatible families are exactly L_{g_ij} | (a) |

## Step 6: card 170

| Card | Content | Class |
|---|---|---|
| 170 | P2 Def SDR on `HomologicalComplex V c` with a Mathlib `Homotopy`; an SDR is a homotopy equivalence; the identity SDR | (b) |

## Step 7: card 171

| Card | Content | Class |
|---|---|---|
| 171 | cubical sets with connections (concrete site); HDA^Γ as the left adjoint of the forgetful functor; Cubical Dold–Kan stated (cited) | (b); cited |

## Step 8: card 172

| Card | Content | Class |
|---|---|---|
| 172 | P2 Main Theorem (iii) at U(1) stated; zero on homotopy groups; since the decisions of 3 December the null-homotopy is proved on every finitely generated subgroup by explicit division in ℚ (no choice; `QInjective` removed) | (a), restricted form; (c) for the homotopy-group part |

## Axiom ledger (item 1 after Step 7 of 3 December)

Generated by `scripts/ledger.py`; see [`Ledger.md`](Ledger.md). Findings that bear on the audit:

- Every file under `agda/SRFormal` is `--safe` (its own OPTIONS or the library flags), with no
  `TERMINATING`, `NON_TERMINATING`, `NO_POSITIVITY_CHECK` or `NO_UNIVERSE_CHECK` pragma, no
  postulate and no `--rewriting`, and every one is reached from `All.agda` or `AllCohesion.agda`.
  The exceptions are the seven files of `agda/cohesion-test` (Stage 12's flag survey, outside the
  library; six have no OPTIONS because `flagtest.sh` passes the flags, some deliberately without
  `--safe`). `CycleGraph.agda` adds the warning option `-WnoUnsupportedIndexedMatch`, and so does
  `Cohesion/LiftU1.agda` (card 210, added later).
- Agda dependencies are what a result is *stated under*: Agda abstracts every parameter of the
  enclosing module, so a parameter the proof never uses is still recorded.
- Counted rows in (d) at that time: seven through Myers' form classifiers, two only through SU(2)/SO(3) names. (Superseded; the current groups are in `Ledger.md` and in the section on the audit of 82a1779 below.)
- One Lean counted row (P1 §2.1, the definition of 𝒟, card 6) has propext only; the other 79
  show all three standard axioms. (Superseded: since the counting rule of the audit of 82a1779
  there were 72 counted Lean rows, and since item 5 of the audit of 98034d8 there are 71; all
  show propext, Quot.sound and Classical.choice; `Ledger.md`.)

## Wording check after Step 7 of 3 December (drafted paper fixes; papers not edited)

| Draft | Verdict | Basis |
|---|---|---|
| (a) P2 §6.6 (sec:sdr-lift): "Without K̂²=0 the perturbed i_δ and p_δ are still chain maps, ∂_B^δ still squares to zero and K_δ is still a homotopy; the identity p_δ i_δ=1 uses K̂²=0, which the replacement supplies." | correct as far as it goes; incomplete: the side conditions (SDR3) of the perturbed data also use K̂² = 0 | `HEData.Perturbation.perturbed` (the four "still" facts, in general); `pδ_iδ_of_noKK`, `pδ_iδ_ne_one`; `Kδ_iδ_ne_zero`, `pδ_Kδ_ne_zero`, `Kδ_sq_ne_zero` (card 185) |
| (b) P1 §2.4.4: drop "E =" from π₀hofib(Γη_{X_G}) ≅ H²(ΠBG;π₁G) ≅ Hom(π₁G,π₁G); add "The invariant is E = π₁G, with which this group coincides when π₁(G) is cyclic." | correct; "coincides" is an isomorphism fixed by a choice of generator. Other places that put [η] in E or deloop π₀hofib: P1 line "the obstruction class [η] ∈ π₀(hofib(Γη_X)), an element of the discrete group E" (sec:slice_stab, with S_N among "the groups of this series", which is not cyclic); P3 Lem delooping-id (display and proof); P3 Thm bidirectional Step 1 ("[η] ∈ π₀(hofib(Γη_X)) ≃ ℤ", fine at U(1)); P3 §3 intro ("a discrete topological invariant in the homotopy fiber … shifted into … [η]", loose) | cards 124 (U(1), id ↦ 1), 177, 188 (k = 1, general G with ʃBG̃ 2-connected, discrete test object) |
| (c) P3 Lem 3.1: τ_{≤k+1}ΠÊ ≃ B^{k+1}E; E ≅ π_{k+1}(ΠÊ); class id_E in π₀hofib ≅ Hom(E,E); for cyclic E evaluation at a generator carries id_E to that generator, written [η] | correct as worded (generator-relative). Formalized: k = 0 (card 186, any group, pointed maps), k = 1 (cards 177, 188), U(1) (card 124: Hom(ℤ,ℤ) ≅ ℤ by evaluation at 1, id ↦ 1). The hofib identification for k ≥ 2: card 202 (round of 9 December). **The generator is not the one fixed by the causal orientation in the formalization**: it is 1 ∈ ℤ through ʃ(ℝ/ℤ) ≃ S¹ (orientation of the line ℝ, card 106); the causal orientation fixes the generator of π₁(C_N) (card 91, once round ↦ 1); no formal statement relates the two | cards 86, 91, 106, 124, 177, 186, 188 |
| lem:dcart (card 187) | out of reach: the author's lemma verifying the conditions of Schreiber Prop 4.4.8, plus an Assumption; not exactly a cited result | card 187 |

Only P1–P3 are in the repository; P0 and P4–P9 were not searched.

## Item 2 after the review of #55–#58: constructivity on the Agda side

The ledger showed two constructive claims certified only in Lean, where `Classical.choice`
appears by design. Both are now proved in `--safe` Cubical Agda with no choice principle and no
module parameter.

| Claim | Lean (choice present) | Agda (no choice) | How choice is avoided |
|---|---|---|---|
| P3 Thm 4.9 at U(1): w(θ) = (θ_N − θ_0)/2π, n on A⁽ⁿ⁾ | card 30, `winding` via `.choose` | card 196, `winding`, `winding-θ⁽ⁿ⁾` (`refl`) | the w with τ_N = τ_0 + w is unique (cancel in ℚ, ℤ ↪ ℚ), so it is extracted from the mere lift by unique choice |
| P1 Thm 3.3 (i), π₀Becoming finitely generated | card 183, `Classical.choice` in every proof | card 197, `additive-synthesis`, `explicitSynthesis-exists` | J ↪ G ↠ Bc splits by `fincyc-splits` (card 172's extension, with mere division in J); the lifts and the divisions are mere and the conclusions are propositions or sets with a constancy proof |

Non-vacuity of card 197: a hexagon with π₀Becoming = ℤ/2 (`torsionHexagon`), with ℤ/2 shown
cyclic (`Z2-cyclic`). Fidelity: (a) for both. The differences from the paper are listed in the
cards. Lifts are in rational turns, the hexagon is a record of abelian groups, and L, D have
division.

**The ledger column.** `scripts/ledger.py` now has a column *constructive (Agda)* for the rows
whose paper statement claims constructivity: the statement itself, its proof, or a remark about
it. The list is kept by hand in `CONSTRUCTIVE_CLAIMS`, with the claim quoted:

| Row | Claim | Constructive (Agda) |
|---|---|---|
| P1 Thm "Analysis retracts Synthesis" | "which holds constructively when π₀Becoming_ω(X) is free" (finitely generated) | yes (card 197) |
| P3 Thm 3.5 at U(1) | Thm 4.9 proof: "the proof of Theorem bidirectional is constructive, not classical" | yes (card 85) |
| P3 Thm 4.1 at U(1) | "Construction of Φ"; Rem bhk-interpretation | yes (card 86) |
| P3 Cor caps-as-types at U(1) | "computed rather than posited" | yes (cards 127, 85, 86) |
| P3 Cor Constructive Sufficiency | "constructs the term whose class cancels" the obstruction | yes (cards 127, 85) |
| P3 Thm 4.9 at U(1) | "The pass is a computation, not an existence claim"; w(θ) "computable" | yes (card 196) |

"Yes" means the row has Agda results, all in `--safe` files, and no binder of their types names
a choice principle (the script searches the full types for `Choice`, `QInjective`, `Baer`, `LEM`,
`ExcludedMiddle`, `WLPO`, `LPO`). The general descriptions of Spectral Realization as
"constructive" (the abstracts and conclusions of P1–P3, P1's "composite constructive process")
have no row of their own; they are carried by these six rows. P3 Rem bhk-interpretation is
covered by the P3 §6 remark audit and by the rows of Thm 3.5, Thm 4.1 and Thm 4.9.

## Item 3 after the review of #55–#58: the nine (d) rows

For each counted row of ledger group (d), the table says whether the cited hypothesis is
essential or only on the current proof path. "Essential" means the statement as formalized
fails for some data violating the hypothesis, or the only proof found needs it. Four rows move
to (c); five stay (d). Groups then: (a) 80, (b) 11, (c) 17, (d) 5 (superseded: since the audit of 82a1779 `FormData` counts as cited, (b) is split, and the counting rule changed; see the last section).

| Row | Cited hypothesis | Where it enters | Essential? | Group now |
|---|---|---|---|---|
| r119 P1 §3.3.2 / §3.1.2, no section (card 112) | form classifiers: `LongExact`, exactness at ♭U(1) (ε : ♭U(1) → U(1) injective) | `isSet-gU`, `no-sectionU`: the generic `no-section` needs the remainder g to be a set, which at U(1) is that injectivity (`ε-inj-U1`, HexagonU1.agda:94). `♭G∞-not-prop` does not use it; it is (d) only as a module parameter. | Essential to this proof. Not derivable from the (b)/(c) axioms as they stand: it would need crisp equalities in R/ℤ to be ♭-modal, which no axiom here gives. Another route to "no section" was not found. | (d) |
| r120 P1 §3.1.2, U(1) clause (card 143) | form classifiers: `Infinitesimal` (♭Λ¹ = ∗) | through HexagonLink → FlatHolonomyJ, step (B) of card 118: ♭G∞ ≃ ♭BR_conn ≃ K(♭ℝ,1); then `ΩΠdR≃K♭R` | Essential to that step: without ♭Λ¹ = ∗, ♭ of the connection data keeps a ♭Λ¹ factor. Since card 199 a theorem: ♭BR_conn ≃ K(H,1) implies ♭Λ¹ = ∗ given d₀ ∘ ε = 0 (`flatΛ¹-of-B`). Whether the U(1) clause can be reached without the step was not determined. | (d) |
| r122 P1 §3.3.1, J(X) (cards 114–119, 130) | `Infinitesimal` | `link`, `Transfer`, `J-link` (HexagonLink → FlatHolonomyJ (B)). The generic part (`ClassSequences.agda`) is (b). | Essential to the U(1) link as built (same step (B); card 199, `flatΛ¹-of-B`). Not determined otherwise. | (d) |
| r123 P1 §2.3.1, the intrinsic cell | shape of closed manifolds | only in `manifold-cell≃π₁`, `S³-silent` and `SO3-E≅ℤ/2`, instances already listed under the cited rows (closed manifolds; SO(3)) | Not essential: the row is stated with π₁(ʃG); the instances were duplicates. Removed from the counted row. | **(c)** |
| r124 P1 Rem classifying-objects-status | shape of closed manifolds | only in `S³-silent`, an instance (a simply connected classifier is silent), not part of the remark's claim | Not essential. Removed from the counted row (it stays under the cited row). | **(c)** |
| r126 P1 Lem coefficient-truncated (card 128) | `Infinitesimal` | `ΓÊ≃B♭U` : ♭BU(1)_conn ≃ K(♭U(1),1) | Essential for "≃ 𝐁U(1)^disc": the conclusion implies ♭Λ¹ = ∗ given d₀ ∘ ε = 0, and the form data Λᵏ = ℝ, d₀ = d = 0 refute it (card 199, `flatΛ¹-of-ΓÊ`, `no-ΓÊ-D₀`; formalized since the review of #59–#63). The 1-truncation, π_{≥2} = 0 and π₂(reg) = 0 no longer use it (`RegIntraU1.agda`). | (d) |
| r129 P3 Cor phi-vs-reg (card 129) | none needed | module parameter only (CoefficientTruncated) | Path only. Moved to `RegIntraU1.agda`; the 1-truncation from the h-level of BU(1)_conn. | **(c)** |
| r131 P1 Rem flat-vs-charge (card 151) | `Infinitesimal` | `flat-output-classes` : ∥S¹ → ΓÊ∥₂ ≅ ♭U(1), via `ΓÊ≃B♭U` | Essential for the holonomy reading: if all constant loops lie in one class, ♭Λ¹ = ∗ (card 199, `flatΛ¹-of-constant-classes`). A bare bijection with ♭U(1) would not force it. | (d) |
| r132 P2 Main Thm (iii) at U(1) (cards 172, 174) | none needed | module parameter only: reg^intra was imported from CoefficientTruncated | **Path only. Myers' form classifiers are not needed**: the proof uses ʃBU(1) ≃ K(ℤ,2), ʃBℝ ≃ ∗ (card 108), ♭-naturality and the forgetful map ♭BU(1)_conn → ♭BU(1), for every form data. Only the remark that the f.g. restrictions are restrictions on the source Γ(♭Ê) ≃ K(♭U(1),1) uses the resolution. | **(c)** |

New file: `agda/SRFormal/Cohesion/RegIntraU1.agda` (ΓÊ∙, reg∙, isGroupoid-ΓÊ from the h-level of
BU(1)_conn, π-vanish, reg-π₂-zero, Φʃ, no-factorization; no form resolution).
`CoefficientTruncated.agda` re-exports it. `RationalRegulator.agda` and
`RationalRegulatorProof.agda` drop the `res` parameter.

## Item 4 after the review of #55–#58: cards 194, 195

| Card | Content | Class |
|---|---|---|
| 194 | P3 Def identity-type: the path object A^I → A × A (the constant-path map is an equivalence); {a} ×^h_A {b} ≃ (a ≡ b); the fiber of the endpoint map over (a, b) ≃ (a ≡ b); identity types of a set are propositions | (b) definition, specified; the Disc S clause (topological path space) concerns the model, not formalized |
| 195 | P3 Def spec: Spec = π₀ of the sections of a group-bundle family Ad over X; [X, G] for the constant family; H¹ at G = K(ℤ,1); ≅ ℤ at U(1) on S¹ (card 82) | (b) definition, specified; P, smoothness, the general group structure not formalized |

## Item 1 after the review of #55–#58: P2's L∞-morphism claim

| Statement | Status | Where |
|---|---|---|
| P2 §6.6: i_δ, p_δ are L∞-morphisms (coalgebra maps) and ∂_B^δ is a coderivation, for P2's K̂ | proved on paper, all arities; in Lean since card 198 (Lemma 1 and corollaries on Sym^m for every arity; Props A–C for an abstract coalgebra with a number operator, hypotheses proved componentwise for P2's data; the assembly and δ from the ℓ_k not formalized) | [`HPLCoalgebra.md`](HPLCoalgebra.md) §3–§5 |
| the same, from a published source | Berglund, AGT 14 (2014), Thm 1.5 with Def. 5.1/Prop. 5.2/Thm 5.4 (checked against arXiv v2) | `HPLCoalgebra.md` §7 |
| P2's "replacing K̂ by K̂∂K̂ if necessary" | never necessary under Def SDR: K̂² = 0 and K̂∂K̂ = K̂ | `HPLCoalgebra.md` §3 |
| P2's "K_δ … are the L∞-morphisms" | K_δ is the perturbed homotopy, not a morphism (card 193) | — |

No row moves; the classification of the row "P2 §6.6, the HPL on Ŝ(A[1])" stays (a), restricted.
The finding sent back to the paper is a missing justification, not a false sentence: P2 cites
Cattaneo2026 where Berglund's Thm 1.5 (or the argument of the note) is needed.

## Item 3 after Step 7 of 3 December: card 193

| Card | Content | Class |
|---|---|---|
| 193 | block permutations τ ⊕ 1, 1 ⊕ τ: Koszul signs and deconcatenation; the coproduct on Sym (deconcatenation of symmetric tensors lands in Sym^p ⊗ Sym^q); the symmetrized coalgebra-homotopy condition, true for K = 0, false for P2's K̂ on Sym³ (card 191's ℚ example, 1/3 against 1/2) | (a) for the coproduct, restricted (no C(p+q, p) identity with the unshuffle formula); (b), observation, for the condition; added to the "HPL on Ŝ(A[1])" row |

- Step 6's open question is settled: K̂ is not a coalgebra homotopy in the symmetrized sense
  either. By exact computation (not formalized), i_δ and p_δ are coalgebra maps anyway in the
  examples tried. P2's L∞-morphism claim therefore looks true, but it needs an argument or a
  source beyond the Cattaneo–Mnev citation. Also, P2's sentence lists K_δ among "the
  L∞-morphisms"; K_δ is a homotopy.

## Step 7 of 3 December: card 192

| Card | Content | Class |
|---|---|---|
| 192 | every relation of Grandis–Mauri (5) and (16) for the concrete faces, degeneracies and connections; P2's precubical identity as (5) dualized; every presheaf on `BoxP` is a `Precubical`; Grandis–Mauri (16), case j = i − 1, α ≠ β, refuted as printed and proved corrected | (a); added to the Def HDA row (stays (b)); finding about the printed source, not about P2 |

## Step 6 of 3 December: cards 190, 191

| Card | Content | Class |
|---|---|---|
| 190 | the Koszul-signed S_m action on A^{⊗m} (group homomorphism, `kz_mul`); ∂_m, i^{⊗m}, p^{⊗m} equivariant; the SDR on A^{⊗m} (telescoping), Sym^m (K̂∂̂K̂) and Π_m Sym^m; the filtered HPL on Ŝ(A[1]) for an abstract δ | (a), restricted; new counted row (leaves the out-of-reach table) |
| 191 | ∂_m a coderivation and K_m a coalgebra homotopy of the tensor coalgebra; K∂K = K − K²∂; the coalgebra-homotopy defect of K∂K; P2's K̂ on Sym² is not a one-sided coalgebra homotopy (ℚ example, K² = 0) | (a) for the coderivation of ∂; (b) for the coalgebra-homotopy question (P2 makes no explicit claim); observation, not a false sentence |

## Step 2 of 3 December: cards 188, 189

| Card | Content | Class |
|---|---|---|
| 188 | beyond U(1): for q with ʃBG̃ 2-connected, ʃBG 1-connected, fib Πq connected with π₁ ≅ π₂ΠBG (new E, k = 1); π₀hofib at a discrete K(A,2) ≅ pointed maps ʃBG →∙ K(A,2) ≅ H²(ΠBG; A) ≅ Hom(π₂ΠBG, A), class ↦ id; U(1) instance without hypothesis | (a); updates the counted intrinsic-cell row (still restricted: k = 1, discrete test object by hypothesis) |
| 189 | π₁(ℝP³) ≅ ℤ/2 at every base point (no hypothesis); π₁(ʃSO(3)) ≅ ℤ/2 and E ≅ ℤ/2 with the cited shape | (a), cited-dependent at SO(3); in the SO(3) cited row |

## Step 1 of 3 December: cards 184–187; cards 41, 57, 125, 127 updated

| Card | Content | Class |
|---|---|---|
| 184 | P2 Prop 6.31(v), Maurer–Cartan clause: the fixed point's residual dA x + δx = i(dB a + pδx) + K(dA δx); (⇒) from p i = 1, p K = 0; (⇐) from the curvature identity with D_x raising the filtration, by separatedness; non-vacuous for linear δ | (a); updates the counted Convergence row |
| 185 | P2 §6.6: p_δ i_δ = 1 + p𝒜K²𝒜i without K² = 0, and a 6-dimensional counterexample over ℚ with p_δ i_δ = ½ (chain maps, (∂_B^δ)² = 0 and SDR2 hold) | (a), refutes a paper sentence; in the sdr-lift row |
| 186 | P3 Φ(n) = f₁ⁿ with class n, the class determines the term; Thm 4.6 at k = 0 for any group (Φ₀-cancel content, Φ₀-identity restatement); k ≥ 1 forces abelian (Eckmann–Hilton) | (a) (Φ₀, Φ₀-loop (c)); in the Thm 4.1, 4.6, Lem 3.1, halting rows |
| 187 | P1 Lem dcart: cited (Layer 2), not formalized | cited hypothesis |
| 41 | the transpose of the forward propagator, explicit; it runs backward | supporting |
| 57 | P1 Thm 3.5(2) as a bijection of sets for every h | (a) |
| 125 | `Extraction` carries E, π₀ ≅ Hom(E, E) and the class ↦ id_E (the 2 December definition); signed off | (b) |
| 127 | the Rem 6.1 finding resolved by the 2 December text | (a), unchanged |

## Decisions of 3 December: card 183; cards 172, 174 revised

| Card | Content | Class |
|---|---|---|
| 183 | P1 Thm 3.3(i) for finitely generated π₀Becoming(X): the splitting on cyclic generators by explicit division in J (a quotient of a real vector space), additive Synthesis maps; the explicit non-additive Synthesis map S₀ + a∘K∘(h∘ch − θ∘S₀) from the hexagon's diagonal and a Hodge section of d; a torsion hexagon for non-vacuity | (a), restricted (finitely generated); updates the counted Thm "Analysis retracts Synthesis" row |
| 172 | the null-homotopy of P2 Main Theorem (iii) on every finitely generated subgroup of ♭U(1) (torus ℤ² as the case with content); `QInjective` removed | (a), restricted form; the case of all of ♭U(1) is not a target |
| 174 | the null criterion; non-vacuity now through `fincyc-extends` | (a), supporting |

## Step 10a (c): cards 181, 182

| Card | Content | Class |
|---|---|---|
| 181 | P2 Def FA on the causal interval site in k-modules: the Čech simplicial module, its alternating face map complex, the local-to-global axiom as `QuasiIso`; an extra degeneracy for covers containing V, so every finite causal cover | (b) for the definition (specified row); (a) for the finite-cover theorem |
| 182 | Every locally constant prefactorization algebra satisfies the local-to-global axiom for every causal cover (Weiss condition, local cones; no nerve theorem); the discrete model is a factorization algebra | (a); extends the counted Prop CFA-ltg row (card 64). P2 Rem concat-is-product is pending again until Step 10 (decision of 3 December) |

## Step 10a (b): cards 178–180

| Card | Content | Class |
|---|---|---|
| 178 | P2's δ = Σ_{k≥2} κ^{k−1}/k! ℓ_k(x, …, x) for multilinear ℓ_k of every arity; card 48's estimates proved for it; Thm pass-filtration and "built from ℓ₂ alone" for this δ | (a); completes the counted rows of cards 47 and 48 (no new row) |
| 179 | Conjugating an SDR by retractions whose idempotents commute with ∂, i, p, then K ↦ K∂K; averaging over a finite group with \|G\| invertible | (a); extends the counted sdr-lift row (card 53), still restricted (no Koszul-signed S_m action, no Sym^m, no coderivations) |
| 180 | The BV Laplacian on the odd model: Δ² = 0, the BV relation with the antibracket, Berezin integration, odd Stokes, ∫ΔF = 0 | (a) as mathematics, supporting only: the quantum BV pushforward row stays out of reach |

## Step 10a (a): cards 175–177

| Card | Content | Class |
|---|---|---|
| 175 | SU(2) as unit quaternions (no hypothesis); SU(2) silent, τ_{≤4}ΠBSU(2) ≃∙ K(ℤ,4), P3 Thm 4.6's Φ at SU(2) | (b) for the group; (a) cited-dependent, not counted |
| 176 | SO(3) = SU(2)/±1, ℝP³ connected with π₁ ≠ 0 (no hypothesis); SO(3) not silent, E at SO(3) | (b) for the group; (a) for RP3; (a) cited-dependent, not counted |
| 177 | K(A,2)-maps ≅ Hom, H²(X;A) ≅ Hom(π₂X, A), obstruction ↦ id; at ΠBG for every crisp G with connected shape | (a); extends the counted row P1 §2.3.1 / §2.4.4, still restricted (E = π₀ hofib ≅ H² is U(1) only) |

## Review of Steps 1–9: cards 172 (proof), 174; card 171 (Grandis–Mauri)

| Card | Content | Class |
|---|---|---|
| 172 | the null-homotopy of P2 Main Theorem (iii) at U(1), from `QInjective` (decision 1; superseded on 3 December by the finitely generated proof) | (a), extra hypothesis at the time |
| 174 | the null criterion for maps out of K(A,1) (generic; supporting, not counted) | (a), supporting |
| 171 | the concrete site compared with Grandis–Mauri Thm 5.2 (decision 2): it is their description (a) | (b); unchanged |

## Step 9: card 173

| Card | Content | Class |
|---|---|---|
| 173 | P2 Defs preFA and lcFA on the causal interval site, in k-modules; the discrete model is an instance | (b) |

## Audit of 82a1779 (9 December): an outside read-only audit, verified line by line

The audit's lines were verified, not taken as instructions. What changed (pull requests #67–#70):

- **Ledger (item 1).** `FormClassifiers.FormData` counts as a cited hypothesis, so r117, r118,
  r121, r129 and r132 are (d); group (b) is split into (b1) plain Cubical Agda and (b2)
  `--cohesion`; the constructive column says, per result, explicit term or mere existence;
  every PaperMap name group carries its file, and `blueprint.py --check` fails otherwise.
- **Counting (item 2).** One row per paper statement; definitions and restatements are
  specified; "as stated" only when the formal statement is the paper's. 113 counted became
  102, with four second rows (class (a′)) and seven rows moved to specified. Item 4 moved four
  further rows from as stated to restricted by the same rule (r014, Λ as an ∞-operad map; r105,
  only π₁(C_N) ≅ ℤ; r117, Ê not compared with Myers' Def 3.2.1; r124, π₁(G) read as π₁(ʃG)):
  39 as stated, 63 restricted. Current groups are in `Ledger.md`.
- **Substance (item 3).** r132 covers P2's composite only through ♭BU(1) (card 172 Difference 6);
  card 200 (`LineNotDiscrete.agda`) shows char 0 and R♭ exclude a discrete line, and r131 is
  restricted because its axioms do not exclude ♭R ≅ ℤ; card 199 is restated as necessity
  theorems given d₀ ∘ ε = 0; cards 197, 198, 85, 127, 131 and 125 say what they do not prove.
- **Documents (item 4).** README, PaperMap, Roadmap, ReleaseNote, P3 page, HPLCoalgebra and the
  stale cards listed by the audit. `ledger.py` now tags a card's ledger line with a row's group
  only when the row's Card column cites it; a link in other columns reads "(mentioned)".
- **Disputed, with reasons recorded in the cards and the PaperMap.** r100 stays as stated (U(1)
  is the synthetic R/ℤ, and P1 §4.1 is about U(1)); r055/r056 keep 1/k!, the pass-filtration
  theorem's own formula (P2 line 1016), which is the coderivation of eq. (delta-def) evaluated on
  x; in r132 the regulator r is universally quantified, so the canonical map is an instance, not
  a hypothesis; r010 was already disclosed as combinatorial and counted restricted; card 125's
  internal reg^inter is a difference of presentation, not a paper error; cards 121–123 and 126
  stay unticked (Stage 16 specifications), and the PaperMap header now says so.
- **Deferred.** [η]_O linked to the tower cell (cards 124, 159); card 198's `CoalgNumber` on Sym
  with the unshuffle coproduct; card 197's `Hexagon` record connected to the hexagon of cards
  116 and 168; re-basing the plain-HoTT cards (`Defect`, `ReturnPath`, `ChargeConcat`, on
  `coHomK`) on ʃBU(1)_conn; a direct comparison of χ₂ and π₂K₂ (r101); `σʃ⁻¹-class` stated in
  π₀(S¹ → ʃU(1)) rather than `coHomK`; ℓ_k = 0 for k ≥ 3 at abelian 𝔤 (r094).

## Round of 9 December

Requested: five items in order, with a full check before each merge.

- **Item 1: [η]_O and the tower's cell at U(1) (card 201).** The intrinsic cell is card 124's
  concrete restriction along Bπ at K = ʃBU(1). `obs-e₁` proves that card 85's [η]_O = (ε ∘ Σg)*ι
  is the value on the state of the cell's class e₁. `bidirectional-cell` states η̄ · σ⁻¹ = refl
  on the cell's 2-loop, not only through suspension naturality. `witness-cell`,
  `witness-corner` and `halting-corner` put r112's witness and `halting-U1` on one pointed type.
  `σʃ⁻¹-class` is restated with its right side in π₀(S¹ → ʃU(1)) (item 5, second part).
- **Item 2: P3 Lem 3.1 and Thm 4.6 for every k ≥ 1 (cards 202, 203).** `EMMapsAll` classifies
  pointed maps K(A, n) →∙ K(B, n) by Hom(A, B) for every n ≥ 1 (agda/cubical's EM spaces).
  `ExtractEAll` takes a comparison q with ʃBG̃ (k+2)-connected and ʃBG (k+1)-connected, proves
  P1's E (π_k of the fibre, its lowest homotopy group) abelian with τ_{≤k+1}ʃBG ≃∙ K(E, k+1),
  π₀ hofib ≅ Hom(E, A) at an S-null K(A, k+1), and the obstruction class id_E. `ChargeGeneral`
  states [η]_O = [σ ∘ Σ(pmap ∘ g)] with pmap the Postnikov map, and proves it is the charge
  (`ηO-is-charge`); the charge is a bijection π'_k G ≃ E. `Cohesion/SU2General` instantiates both
  at SU(2) (k + 1 = 4 and k = 3, E = ℤ, under 𝒞). Paper finding (Lem 3.1, now in every degree):
  the lemma deloops π₀(hofib) ≅ Hom(E, E), which is E only for cyclic E.
- **Item 3: P2's L∞ claim on Π_m Sym^m: stalled (card 198, Differences 5; `docs/HPLCoalgebra.md`
  §6).** No code. (i) On Π_m Sym^m the unshuffle coproduct does not land in the algebraic tensor
  product that card 198's `CoalgNumber` uses: for one even generator, Σ_m x^m has the Pascal
  matrix C(p+q, p) as coproduct coefficients, of infinite rank. (ii) δ at ϰ = 1 is not locally
  nilpotent on Π_m. (iii) On ⊕_m Sym^m, or coefficientwise in ϰ, an instance is possible but
  needs the arity assembly, the coderivation extension of each ℓ_k with Koszul signs (open since
  Step 6), and the hypotheses re-verified for the unshuffle coproduct (they are verified for
  deconcatenation, which differs by C(p+q, p)). Paper observation: P2 does not state the
  completed or ϰ-coefficientwise convention under which its coalgebra claim holds.
- **Item 4: re-basing on ʃBU(1)_conn; the shared hexagon (card 204).** `Cohesion/RebaseConn.agda`
  restates Defect (card 84), ReturnPath (cards 127, 131) and ChargeConcat (card 186) on
  ʃBU(1)_conn, P3's Ê_ω at the U(1) level, along e : K(ℤ,2) ≃∙ ʃBU(1)_conn (card 111):
  Id²conn ≃ ℤ, Φ(n) = f₁ⁿ with class n, the return 2-cell of class −charge and the witness. This
  is cited-dependent through the form classifiers, so the names are listed in card 111's row
  r163 and the counted rows keep their `coHomK` versions and groups. `HexagonBridge.agda` converts
  card 197's `Hexagon` to and from the shared `Stage6Hexagon` (same groups and maps), and
  `Cohesion/HexagonU1Bridge.agda` applies card 197's `gaugeFixed-exists` to card 116's U(1)
  hexagon. The additive Synthesis maps at U(1) still need π₀Becoming finitely generated (card 197,
  Differences 4).
- **Item 5: the small deferred items.** (a) r101 (card 206): H²(S²) ≅ π₂(K(ℤ,2)) proved directly,
  the paper's π₂(K(ℤ,2)) ≅ [S², K(ℤ,2)]_* ≅ H̃²(S²). K(ℤ,2) is a connected H-space, and card 100's
  Eckmann–Hilton comparison is a group iso since +ₕ is pointwise. Compared with card 81's route
  through ℤ, it is that route composed with −ₕ (`direct≡ℤroute∘-`): on the generator ∣_∣ₕ the
  direct iso gives flipSquare Q₀ = Q₀⁻¹ and the ℤ route gives Q₀. This is a sign convention (the
  meridian of S² is the outer loop for one, the inner for the other), not a paper error.
  (b) `σʃ⁻¹-class` is stated in π₀(S¹ → ʃU(1)) (done with item 1). (c) r094 (card 205): the
  vertices of every order of the gauge generator vanish for commutative R (`vertexB_comm`,
  `genB_comm`), so ℓ_k = 0 for every k ≥ 2 in that component (Lean).

## Re-sync to the paper text of 9 December (item 1 of the round after the paper pass)

The papers under `papers/` are the texts of 9 December (Digest §28). No paper file was edited;
the three uploaded texts replace the 2 December ones, as at the decisions of 3 December.

- **(a) P1 §2.2 (option C), card 187.** The base is E_dSt = Sh_∞(Cart_ℑ), with its cohesion cited
  to DCCT Prop 4.4.8, §4.5, Def 3.4.17 and Prop 3.4.18. The Lemma "The site dCart" and the
  Assumption are gone; the derived site appears only in E^der = Sh_∞(dCart), into which E_dSt
  embeds fully faithfully (Stacks 00XT; Alfonsi–Young Prop 3.24), with no cohesion claimed.
  Card 187 is a cited fact; its row moves from "Out of reach" to the cited rows, with P1 §3.1.3
  (dCrit in E^der) and P2 §1 as further locations. Out of reach 3 → 2, cited 7 → 8. No formal
  statement uses E^der; the formal disk is an object of Cart_ℑ, and the rows on Λ and the input
  are unaffected.
- **(b) Rows checked against the new quotes.** A script compared every 7-word window of the
  changed lines of the 2 December text against the PaperMap and all cards; the rows that quoted
  changed text are re-quoted: P1 Thm 3.3 (i), P1 §2.4.4, P2 §6.6 (two rows), P3 Lem 3.1, P3 Thm 4.1
  (Φ into Ω²K(ℤ,2)), and the lemma dcart row. Cards 179, 183, 185, 189, 190, 191, 193, 198 and 202
  carry a "Re-sync of 9 December" note. The paper findings on these sentences (P1 §2.4.4, P1 Thm
  3.3 (i), P2 §6.6's K̂² sentence and L∞ clause, P3 Lem 3.1, P2's coefficientwise convention) are
  addressed by the new text. Changed sentences with no row (P1 §2.1's freeness of ℕ, P1 §3.4's
  η_O · σ⁻¹ : refl_A ⇒ refl_A, P3's abstract and §1.1, P3 Thm 3.5's "on 2-cells") are consistent
  with the cards (cards 201, 204 state the 2-loop form).
- **(c) Lem two-Z (r101).** The lemma's chain is the direct route: `two-Z-direct` = Σ followed by
  card 206's χ-iso, re-based on ʃBU(1) (`two-Z-direct-ʃ`). Card 81's route through ℤ is
  auxiliary: `two-Z-direct≡two-Z∘-`, and in card 81's ℤ-coordinate the direct chain sends charge
  n to −n (`two-Z-direct-charge`, `two-Z-direct-ʃ-charge`).

## Item 2 after the paper pass of 9 December: χ is a group isomorphism (card 207)

P3 Thm 4.6 says Φ "is an isomorphism of groups", with the proof "both are isomorphisms of groups, as
is the identification of the charge with π_k(G)". Card 203 had χ : πₖG → E (the charge read
through the Postnikov map) as a bijection only. `ChargeGeneralHom.agda` proves χ a group
homomorphism for every k ≥ 1: χ factors as π'ₖ(pmap), then forgetting the base point
π'ₖK(E,k) → Hᵏ(Sᵏ;E), then Hᵏ(Sᵏ;E) ≅ E; the middle map is card 100's Eckmann–Hilton iso χ⁻¹ for
the connected H-space K(E,k) after π'ₖ ≅ πₖ (`forget≡`). So πₖG ≅ E (`χ-GroupIso`) and
Φ = χ ⨾ πEM : πₖG ≅ π_{k+1}K(E,k+1) (`Φ-general`) are group isos, with Φ on a charge the
delooped E-value of [η]_O (`Φ-general-ηO`) and the trivial bidirectionality composite
(`Φ-general-cancel`). SU(2) instance (k = 3, E = ℤ, under 𝒞): `SU2-χ-GroupIso`, `SU2-Φ-general`.
Not proved: that χ equals card 100's `Φ-G-grp` composite for a connected H-space G (both are
group isos).

## Item 3 after the paper pass of 9 December: the HPL coefficientwise in ϰ (card 208)

- **The sentence.** P2 §6.6.1 (9 December): "Each coefficient is a finite computation: the
  component of δ extending ℓ_k lowers arity by k−1 and carries ϰ^{k−1}, while K̂, Ŝ(i) and Ŝ(p)
  preserve arity, so at a fixed power of ϰ only finitely many terms of the perturbation series
  contribute to each Sym^m."
  - Proved as stated on card 190's retract on Π_m Sym^m (`hat_hpl_coneLocal`). The HPL outputs
    are cone-local: at (ϰ^n, m) they read only the n + 1 components (n′, n + m − n′), n′ ≤ n,
    through the series terms k ≤ n.
  - The sentence is folded into the existing row r062, whose quote now includes it, so no row
    id moves and the counts and groups are unchanged.
- **δ from the ℓ_k.**
  - `coder` is the arity-m component Σ_r ε^{⊗r} ⊗ f ⊗ 1^{⊗s} of the coderivation of
    f : V^{⊗(j+1)} → V. It is an odd coderivation of deconcatenation (`coder_deconcat`).
  - `deltaL` assembles the components on Π_n Π_m V^{⊗m}. `deltaL_coder` is the
    odd-coderivation identity for the ϰ-graded coproduct, valued in Π_n Π_{p,q}.
- **Card 198's hypotheses.** With δ = ϰ • δ′ (`deltaK_eq_kappa`) and ϰ nilpotent in the base
  ring, both nilpotence hypotheses hold, and Props A–C hold with only the coderivation hypothesis
  (`iδ_coalg_ϰ`, `pδ_coalg_ϰ`, `dBδ_coder_ϰ`).
- **Missing for Π_m Sym^m** (card 208, Differences 4):
  - a completed tensor product, since `CoalgNumber` uses Mathlib's algebraic ⊗ and Mathlib has
    no ⊗̂ of product or ϰ-adic modules;
  - the assembly of card 198's componentwise fields;
  - `NumberOp` over a ℚ-algebra, since it assumes `[Field R]` and k[ϰ]/ϰ^{J+1} is not a field;
  - the restriction of `coder` to Sym with the unshuffle coproduct.
- **Paper sentences.** None contradicted. "coefficientwise in ϰ" for Berglund's Thm 1.5 remains
  cited.


## Item 4 after the paper pass of 9 December: one U(1) pass on C_N, end to end (card 209)

- **The statement.** `pass-U1 m n : PassU1 m n` (Agda, `--cohesion`, `Cohesion/PassU1.agda`).
  It is one product type over C_N = `Cyc m` and winding n, chaining:
  1. the test datum (card 196);
  2. the discrete→cohesive bridge: the winding is the class of θʃ n ∘ (C_N ≃ S¹) in
     π₀(C_N → ʃU(1)) and the charge of the based map on S¹ (`gN-class`, new);
  3. the Synthesis lift on card 116's hexagon at X = C_N, with every gauge-fixed lift flat;
  4. the cell's [η]_O (card 201);
  5. [η]_O = n;
  6. Φ(−n) cancelling it on 2-cells (P3 Thm 3.5);
  7. reg^intra(σ♭) = p, together with p admitting a gauge-fixed lift again (`reg-A`, new, from
     card 120's `A-eq-U1` and card 116's `β-A`, `β-θ`).
- **Built, not assumed.** The section of q. Over C_N the corner P is contractible (card 143,
  with ʃ C_N ≃ S¹ by univalence), so h = 0 is a section. Flatness of a gauge-fixed lift follows
  from P = 0 and h(0) = 0, for any section.
- **Hypotheses.** The module parameters: the six crisp/real-cohesion axioms (b2), characteristic
  0 of R (c), and Myers' `FormData` and `FormResolution` (d). The row r129 was already (d), so the
  groups are unchanged. Of (c), only characteristic 0 is used. No cited de Rham, `Conj-3-3-8`,
  `GaugeFixingLink` or `ClosedManifoldShape` is used.
- **The missing link.** The chain is a conjunction of links over the same n, not one composite.
  Nothing formal says that the gauge transformation g whose charge is read is the lifted gauge
  transformation of the Synthesis output O. In the hexagon, O is a class in
  π₀(C_N → BU(1)_conn), and the winding sectors all give the same (holonomy-trivial) class. The
  link needs the type of R-valued lifts of a gauge-fixed O along the cover BR → BU(1), and a map
  from it to π₀(C_N → ʃU(1)) reading off the winding: the cohesive form of P2 Def 6.9 and Lean
  cards 27, 28. Card 209 says this.
- **Technical.** `PassU1` is a product, not a record. Agda's checks on a record declaration
  whose fields mention the hexagon's groups did not finish in 8 minutes; the product checks in
  about 10 seconds.
- **Paper sentences.** None contradicted. Unsupported formally, as stated: Thm 4.9's proof, "The
  charge n is then read off the lift" (the missing link above), and Rem flatness-holds' "♭_dR Ê
  evaluated there vanishes identically" (F(C_N) = 0 is not proved; θ O = 0 for the gauge-fixed O
  is).

## Item 1 of the round after the paper pass of 9 December: the missing link of pass-U1 (cards 210, 209)

- **The statements.** Card 210 (`Cohesion/LiftU1.agda`): P2 Def 6.9 with values in the line R
  (`GaugeR`, `windingR` by unique choice); the type `LiftR f` of lifts of a state
  f : X → BU(1)_conn along Bπ : BR → BU(1); the winding map `wind : LiftR f₀ → π₀(X → ʃU(1))`
  through F₀ ≃ Bℤ ≃ S¹ ≃ ʃU(1); `liftθ m Θ`, the lift of f₀ over C_N given by Θ, with
  `wind-liftθ : windℤ m (liftθ m Θ) ≡ windingR N Θ`; `π₀Lift≅ℤ`. Card 209: `PassU1 m Θ` restated,
  with the Synthesis map `synth` (S p = [f₀]) built from Bc(C_N) and P(C_N) contractible, and the
  integer n read off `liftθ m Θ`.
- **One composite.** Part (3) gives Synth p = [f₀] for every p (by `refl`); part (1) lifts f₀ and
  reads n; part (5) says the charge [η]_O read off the cell is `windℤ m ℓ`; part (7) returns from
  Synth p. The parts are linked through the same state and the same lift, by name.
- **Hypotheses.** Card 210: crisp J♭, ∥∥, S¹, R♭ (→), R♭ (←) (b2); char 0 (c); `FormData` (d);
  `HarmonicR` alone adds ℚ-algebra (c). Card 209's parameters are unchanged. r129 stays (d).
- **Technical.** Instantiating `PassU1 m Θ` at the harmonic θR⁽ⁿ⁾ (which depends on the ℚ-algebra
  inverse) did not typecheck in reasonable time in any packaging tried; the instance is stated in
  card 210 as `HarmonicR.wind-θR⁽ⁿ⁾` (the integer read off its lift is n) and `pass-U1` holds for
  every Θ. `pass-U1` is assembled from fifteen named, typed parts; with metas left in
  `isContr→isProp` the check did not finish.
- **Paper sentences.** None contradicted. P3 Thm 4.9's proof, "The charge n is then read off the
  lift, as the winding w(θ) … [P2, Def 6.9]", is now formal at U(1) on C_N, with R for ℝ and with
  the lift taken of the state's representative f₀ (the winding labels lifts, not states). The
  harmonic θ⁽ⁿ⁾ of A⁽ⁿ⁾ needs 1/N in R, which P2's ℝ has.

## Item 2 of the round after the paper pass of 9 December: the curvature corner over C_N (card 211)

- **The statements** (`Cohesion/CurvatureU1.agda`): ♭g = ∗ for the hexagon of any crisp pointed
  connected BG (`♭g-contr`); crisp maps S¹ → g and C_N → g are constant; at U(1) over C_N, every
  crisp curvature datum has class 0 in F(C_N) (`curvature-zero`), every crisp state is flat
  (`flat-crisp`), and its residual ε_O = θ O − h(ch(A O)) is 0 for every section (`residual-zero`);
  F(C_N) contractible implies π₀(g) contractible (`F-retract`).
- **What is missing for "F(C_N) = 0".** The type F(C_N) = π₀(C_N → g) has π₀(g) as a retract, and
  π₀(g) is the closed 2-forms under Myers' long exact sequence, non-zero in the intended model.
  The formal C_N is discrete, so its dimension plays no part; the paper's dimensional argument
  needs a smooth 1-dimensional base and an axiom that 2-forms on it vanish (e.g. ♭(U(1) → Λ²)
  contractible). `FormData` and `FormResolution` have no such axiom, and even with it only crisp
  points would vanish.
- **Hypotheses.** (b2), char 0 (c), `FormData` (d); no `FormResolution`. Names added to r129,
  which stays (d).
- **Paper sentences.** P3 Rem flatness-holds, "♭_dR Ê_ω evaluated there vanishes identically,
  independent of n", and "it vanishes identically over the one-dimensional base" (ε_O): supported
  for crisp (global) states only; as internal statements they are not provable here and fail in
  the intended model.

## Item 3 of the round after the paper pass of 9 December: the cyclic clause; χ against card 100's Φ (cards 212, 213)

- **(a) The cyclic clause** (`CyclicClause.agda`, plain cubical): for an abelian E generated by
  one element, evaluation at the generator is a group iso Hom(E,E) ≅ E carrying id_E to the
  generator (`ev≅`, `ev≅-id`); the inverse is defined on the mere existence of a coefficient, with
  no choice. ℤ/(n+2) is generated by 1 (`spanℤ/`). On card 202's obstruction class, every k ≥ 1:
  `obstruction↦1-ℤ/2`, `obstruction↦1-ℤ/3`, `obstruction↦1-ℤ`, and `obstruction↦gen` for any
  cyclic target. SO(3) instance (`Cohesion/SO3Cyclic.agda`, under 𝒞): H²(ΠBSO(3); E) ≅ ℤ/2 with
  the fundamental class ↦ 1. No group of P1–P3 has E ≅ ℤ/3; S_N is not abelian.
- **(b) χ against card 100's Φ** (`ChargeCompare.agda`, plain cubical): card 207's Φ is card 100's
  Φ_G followed by an automorphism u of E (`Φ-twist`, `Φ-G-based`); they agree iff u = id
  (`agree→u≡id`, `u≡id→agree`); at ℤ, u = ±id (`u-sign`). Whether u = id compares the library's
  Hᵏ(Sᵏ;E) ≅ E (suspension) with the iterated loop identification in `halting`; a computation at
  k = 1 did not normalize in the time allowed. Not decided.
- **Hypotheses.** (b1) for both files (plain cubical); the SO(3) instance (b2) and 𝒞 (d), in
  r166. No group changes.
- **Paper sentences.** P3 Thm 4.6 "constructed as in Theorem 4.1": the two formal constructions
  agree up to u ∈ Aut(E), a possible sign at ℤ; the identification is not supported beyond that.

## Item 4 of the round after the paper pass of 9 December: the two-level tower run (card 214)

- **The statement** (`Cohesion/TwoLevel.agda`, `two-level m Θ X₂ : TwoLevel m Θ X₂`, under 𝒞):
  (1) level 1 is `pass-U1 m Θ`; (2) SU(2)'s intrinsic cell is silent; (3) the minimal resolving
  classifier is the product; (4) the fibre of s : ʃBU(1) → ʃBU(1) × ʃBSU(2) is ΩʃBSU(2),
  3-connected with π₃ ≅ ℤ (E = ℤ, k = 3), and τ_{≤4}ʃBSU(2) ≃ K(ℤ,4); (5) the promotion datum
  at the comparison object of level 1's accumulated datum (the charge n) with any SU(2)-side data
  is contractible; (6) no extraction with E = ℤ exists there.
- **Generic part** (`Cohesion/PromotionPassive.agda`, plain cubical): on families of n-types with
  A₂ (n+1)-connected, the cell of s is invertible (`cell-s-invertible`, `passive`,
  `passive-Cmp`).
- **Where it stops.** P1's promotion needs accumulated data on which the relational cell of s is
  not invertible (Def minimal-resolving: "the homotopy fiber of the relational cell at the data
  the tower has accumulated"; Def mech-obs-gen: "spectral test data accumulated across the
  existing nodes of the tower"). Level 1's data are 2-types and ʃBSU(2) is 4-connected, so the
  datum is trivial and the second pass is not seeded. P1–P3 do not construct the data that would
  seed it; P1 points to [P5 §4.2] and [P5 Prop 6.1]. A relative extraction for s
  (H⁴(Π(BU(1) × BSU(2)), ΠBU(1)) ≅ Hom(ℤ, ℤ)) is also missing.
- **Hypotheses.** (b1) for the generic part; (b2), char 0 (c), `FormData`/`FormResolution` (d) via
  level 1, and 𝒞 (d) for SU(2). Names in r141 and the SU(2) row; no group changes.
- **Paper sentences.** P1 §2 describes every promotion as seeding the next level from the data
  accumulated so far ("This class is what triggers the next step of the framework"; Def
  reg-inter). For U(1) → SU(2) on the data P1–P3 produce, the promotion is passive and seeds
  nothing; the non-passive case rests on [P5], which is not formalized. P1 says as much in §2.3.1
  ("it is the arrival of asymmetric test data that exposes the obstruction [P5 §4.2]").

## Last round before release, item 1: dynamics (card 215)

- **(a) The statement** (`HPL/Dynamics.lean`, `u1_dynamics`): for one family ℓ_k (k ≥ 2) of zero
  brackets, card 208's coderivation δ and card 178's chain δ (any weights, 1/k! included) are
  zero; the coefficientwise HPL returns the free SDR (i_δ = i, p_δ = p, K_δ = K, ∂_B^δ = ∂_B); the
  chain and its limit are i(a). Generic lemma: `SDR.Perturbation.of_delta_zero`. At abelian 𝔤 the
  hypothesis is supplied by cards 73, 79, 205 for the components constructed; the full
  multilinear ℓ_k is not one constructed family (card 205).
- **(b) Order by order** (linking card): finiteness of each coefficient (card 208), pass
  filtration and ℓ₂-leading increments (card 178), exact order (card 132), coefficient
  stabilization, coefficientwise limit, unique fixed point, gauge-fixing, MC (cards 50, 184), the
  linear closed form converging to i_δ (card 50). Beyond them in P2: the completion (modelled by
  ℕ → V; A ⊗ k[[ϰ]] ≅ ℕ → A not formalized) and ϰ = 1 (not formalized; unsupported as a statement
  about the chain or the HPL).
- **(c) Lean–Agda link**: rows r094 and r129, matched through P2 Rem DK-summary and Cor
  synthesis-iint; not a formal bridge (README seam section).
- **Hypotheses.** (a): no new hypotheses beyond Mathlib (`propext, Classical.choice, Quot.sound`).
  Names folded into r094; no group changes.
- **Paper sentences.** P2 §6.7, "Interaction needs $2$-cells. On $C_N$ there are none …: $\delta(x)=0$
  for every field $x$, and the chain is constant". So the chain on fields over C_N is not
  interacting at any 𝔤; the round's framing "at non-abelian 𝔤 on C_N, the interacting chain" is
  narrower in P2 than the request: on C_N only the ghost-sector vertices are non-zero (card 133),
  and the interacting chain needs the HDA's 2-cells or [P5]'s promoted base. P2 eq. (delta-def),
  "setting $\varkappa=1$ recovers the unweighted form": unsupported (card 215 (b) 2).

## The audit of 98034d8: pre-release cleanup (documentation only)

A second reviewer audited 98034d8. Each finding was checked against the repository before it was
applied. Findings applied are listed by item; a finding declined, or applied differently, says
why.

**Item 1 (README first screen, ReleaseNote §0).** All seven points verified and applied (#88):
pass-U1 stated as its content (Bc = H²(S¹; ℤ) and P(C_N) trivial over C_N, Synth constant,
reg∘Synth = id in a one-point set on π₀ classes; the charge in π₀ Gau ≅ ℤ, read off the lift
selected by Θ, as P2 Def 6.9 and P3 Thm 4.9); Bord^dir_1 as the free symmetric monoidal
1-category (r011 restricted); the HPL claim at its level (cochain/SDR; abstract coalgebra with a
number operator; ℓ_k = 0 for k ≥ 2 as a hypothesis of `u1_dynamics`, supplied by cards 73, 79,
205); module parameters in the `--cohesion` files; the Lean–Agda dynamics as a matching (r094,
r129); P3 Lem 3.1 and Thm 4.6 named, with card 213's twist u; scope (P0, P4–P9 outside the
repository, 3 uncounted P4 rows; card 214's SU(2) step uses the cited ClosedManifoldShape).

**Item 2 (stale and wrong text).** Verified and applied:
- README seam list: Agda cards 194, 195 and the cubical-identities card 192 removed from the BV/L∞
  list; cards 205, 208, 215 added.
- Caveat 1: all counted Lean rows (72 then, 71 after item 5) show `Classical.choice` (Ledger.md); the old "79 of the 80"
  predates the counting rule. The same figure in this file (Stage 16 section) is marked
  superseded rather than rewritten, as a historical record.
- The (b) prose in the README's ledger introduction and its constructivity paragraph now uses
  (b1)/(b2); the BHK rows are in (c), (c) and (b1).
- The "higher category theory" paragraph: [η]_O equals the value on the state of the tower cell's
  class at U(1) (card 201), the mate reading is still not formalized; P3 Lem 3.1 and Thm 4.6 for
  every k use only the first Postnikov stage (cards 202, 203, 207).
- Stage 50 of the README and ReleaseNote §4 and §5: δ from the ℓ_k is built since card 208
  (`deltaK`, `deltaL` for deconcatenation); what remains open is the completed tensor product,
  the assembly, and Sym with the unshuffle coproduct.
- The Lean file table: `HDA/AbelianVertices.lean` (card 205) and `HPL/Coefficientwise.lean`
  (card 208) added; no other Lean file was missing (the `Free/` files are under `Free/*.lean`).
- "Every formalized statement has a signed statement card": the four specification cards 121–123
  and 126 have an open sign-off line. The sentence now says every card behind a counted row is
  signed and names the four. They were not signed here: signing is the author's. Card 0's
  sign-off line was already signed (2026-11-21); its status line still said "Needs your sign-off"
  and is corrected.
- PaperMap summary: 922 results in `Axioms.lean` (was 915); the Agda card list now includes
  199–204, 206, 207, 209–214, with which of them use `--cohesion`.
- PaperMap "What is not formalized" and card 85: [η]_O is linked to the tower's cell at U(1)
  (card 201); only the mate reading is open.
- r143 (P1 Def reg-inter): "Flagged … awaiting the author" replaced by the resolution already on
  card 125 (a difference of presentation, no paper change). The Stage 16 changes log keeps the
  flag with a note that it was resolved.
- Card 150 said "the standing cohesion axioms only"; its row r130 is (c), through card 108's
  `char0` parameter. Corrected.
- The `-WnoUnsupportedIndexedMatch` note (here and in `agda/README.md`) now names
  `Cohesion/LiftU1.agda` as well as `CycleGraph.agda`.
- A status note at the top of `Roadmap.md` points to the PaperMap and the ReleaseNote; the
  ReleaseNote banner names this round.

**Item 3 (`docs/HeadlineHypotheses.md`).** Verified and applied:
- R♭ (→, ←) and `char0` enter parts (1)–(7), not (2)–(7). Part (1)'s `windingR` is unique because
  ℤ → R is injective (`char0`), and `windℤ` reads the lift's class through
  `π₀Map-Cyc-ʃU1≅ℤ` (`Rebase`, ʃU(1) ≃ S¹, which uses R♭ and `S¹Crisp`). The same correction is
  made for `J♭Crisp`, `∥∥Crisp` and `S¹Crisp`, which reach (1) by the same route, and recorded as
  a note on card 209, whose hypothesis table had the same omission.
- Option 2: ε is defined on ♭(R/ℤ); ♭R ↪ R gives injectivity of ♭R/ℤ → R/ℤ only, so
  ε-injectivity also needs ♭R/ℤ ≃ ♭(R/ℤ) (♭ commuting with the quotient by the discrete ℤ). The
  option now lists both steps.

**Item 4 (`site/p3.html`, `scripts/blueprint.py`).** Verified and applied. The page's statement
texts were already read from the 9 December P3 in `papers/`; only the labels said "text of
2 December" (page header, each statement's text box, `docs/P3Statements.md`). They now say
9 December. The macro expansion produced, e.g., `\Gammaη^cov_X` (the control word ran into the
expansion, and the subscript attached to "cov"). Each expansion is now a braced group
(`\Gamma{η^{cov}}_X`), and `\reginter`, `\Being`, `\Becoming`, defined in P3's preamble, are
expanded too. The two remaining mentions of "2 December" on the page are in a row's history note
(the paper finding of Step 1, addressed in the 9 December text) and are correct.

**Item 5 (counting).** The rule for multi-clause statements is now stated in the PaperMap ("What a
paper statement is, and when a statement has several rows"). Against it:
- r026 (P1 eq. continuum-limit-spectrum): applied. The equation is proved as stated, but its
  sentence also identifies the limit with the Hodge spectrum of S¹ (multiplicity two), which is
  not formalized: restricted. The reviewer's "P1 §4.8 out of scope" was a wording error on our
  side: the README, ReleaseNote and Roadmap said "the continuum limit of P1 §4.8" was out of scope,
  but its eigenvalue form is card 20. They now name what is out of scope: the operator form
  (strong resolvent convergence, §4.3), the Hodge-spectrum identification, and Lem
  compactness-failure (i), (ii).
- r085 (P2 Thm "The brackets" (ii)): applied. Restricted, the same degree ≤ 2 truncation as r084.
- r072 vs r043 (both "no 2-cells"): applied differently from a reclassification. The Lean part of
  r072 (H²(C_N) = 0) is indeed (c) on its own, like r043. But r072's sentence,
  π₀Becoming_ω(C_N) = H²(S¹; ℤ) = 0, is proved with content in Agda by `Bc-contr` (card 209,
  round after the paper pass of 9 December), and the row's note "π₀Becoming = H² is out of reach"
  was stale. `Bc-contr` is folded into r072, which stays counted (restricted, U(1)) and moves
  from (a) to (a+d): its proof goes through ʃBU(1)_conn ≃ K(ℤ,2), built from `FormData`. r043
  stays (c).
- r087 + r088 (two models of P2 Prop bch): applied. r088 is a second row (a′) of r087, counted
  once.
- Net: counted 102 → 101 (as stated 39 → 37, restricted 63 → 64), second rows 4 → 5; groups by
  letter (a) 71, (b1) 8, (b2) 2, (c) 12, (d) 11. The scan for other statements with several
  counted rows found P3 Prop 5.3(i), P2 Thm "HPL", P2 Cor 6.14 and P3 Cor 5.5; each splits into
  separately asserted clauses (or, for Cor 6.14, a different clause in a cross-listed location),
  so the rule keeps them.
- Earlier sections of this file (102 counted rows, 72 Lean rows) describe the state at their
  date and are not rewritten.

**Item 6 (the P1 text).** The author's P1 with one added sentence (item 90) is copied into
`papers/`: the end of Rem "Relation to the classical Atiyah sequence", "For higher principal
bundles, the same differentiation of the automorphisms yields a higher Atiyah sequence, whose
sections are the higher connections [Borsten2026]", and the bibitem Borsten2026
(arXiv:2612.13370). No other line changed, so no location moves. The remark has no PaperMap row of
its own (class C in `RemarkAudit.md`); the sentence is quoted in the P1 Thm 5.1 row (r099) that the
remark follows, and recorded in `RemarkAudit.md`. It cites a result for higher principal bundles,
which the formalization (a U(1) bundle on polynomial charts, cards 147, 169) does not reach: not
formalized and not a target. No formal statement contradicts it.

**Findings of the audit of 98034d8 not applied as proposed** (each verified above):
- r072 was not moved to (c) next to r043. Its paper sentence is proved with content in Agda
  (`Bc-contr`), so the row stays counted, now (a+d); only its Lean part is (c).
- "P1 §4.8 out of scope" was not adopted for r026: the eigenvalue limit of §4.8 is proved (card
  20). The scope wording was corrected instead, and r026 is restricted for the clause it misses.
- Agda cards 121–123 and 126 were not signed: sign-off is the author's. The README sentence was
  corrected to say they are unsigned.

After this round: 101 counted rows (37 as stated, 64 restricted), 5 second rows, 43 specified,
2 out of reach, 5 pending, 3 not targets, 8 cited; ledger groups by letter (a) 71, (b1) 8,
(b2) 2, (c) 12, (d) 11.
