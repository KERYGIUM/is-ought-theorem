/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.AxiomCheck
import HumesLaw.Core
import HumesLaw.OughtImpliesCan
import HumesLaw.Barrier.Gallery
import HumesLaw.Barrier.SDLInstance
import HumesLaw.Barrier.Formality
import HumesLaw.Barrier.FormalityGeneral
import HumesLaw.ProofSystem
import HumesLaw.Completeness

/-!
# Axiom audit

`lake build` prints, for each main theorem, the axioms it depends on (`#print axioms`).
It also *checks* them (`#assert_standard_axioms`): the build fails if any listed theorem
depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), in particular on `sorryAx`.
-/

-- SDL results (HumesLaw.Core)
#print axioms HumesLaw.locality
#assert_standard_axioms HumesLaw.locality
#print axioms HumesLaw.humes_law
#assert_standard_axioms HumesLaw.humes_law
#print axioms HumesLaw.ought_atom_normative
#assert_standard_axioms HumesLaw.ought_atom_normative
#print axioms HumesLaw.prior_valid
#assert_standard_axioms HumesLaw.prior_valid
#print axioms HumesLaw.prior_not_descriptive
#assert_standard_axioms HumesLaw.prior_not_descriptive
#print axioms HumesLaw.prior_not_normative
#assert_standard_axioms HumesLaw.prior_not_normative
#print axioms HumesLaw.prior_mixed
#assert_standard_axioms HumesLaw.prior_mixed
#print axioms HumesLaw.normative_iff_not_entailed
#assert_standard_axioms HumesLaw.normative_iff_not_entailed
#print axioms HumesLaw.bot_descriptive_and_normative
#assert_standard_axioms HumesLaw.bot_descriptive_and_normative

-- "Ought implies can" results (HumesLaw.OughtImpliesCan)
#print axioms HumesLaw.Bridge.ought_implies_can_valid
#assert_standard_axioms HumesLaw.Bridge.ought_implies_can_valid
#print axioms HumesLaw.Bridge.cannot_entails_not_ought
#assert_standard_axioms HumesLaw.Bridge.cannot_entails_not_ought
#print axioms HumesLaw.Bridge.naive_humes_law_fails
#assert_standard_axioms HumesLaw.Bridge.naive_humes_law_fails
#print axioms HumesLaw.Bridge.narrow_locality_fails
#assert_standard_axioms HumesLaw.Bridge.narrow_locality_fails
#print axioms HumesLaw.Bridge.humes_law
#assert_standard_axioms HumesLaw.Bridge.humes_law
#print axioms HumesLaw.Bridge.neg_ought_atom_mixed
#assert_standard_axioms HumesLaw.Bridge.neg_ought_atom_mixed
#print axioms HumesLaw.Bridge.ought_atom_normative
#assert_standard_axioms HumesLaw.Bridge.ought_atom_normative

-- Abstract core (HumesLaw.Barrier.Core)
#print axioms HumesLaw.Barrier.valid_iff_no_counterexample
#assert_standard_axioms HumesLaw.Barrier.valid_iff_no_counterexample
#print axioms HumesLaw.Barrier.doesWorkAt_iff_not_settled
#assert_standard_axioms HumesLaw.Barrier.doesWorkAt_iff_not_settled
#print axioms HumesLaw.Barrier.factual_iff_settled_everywhere
#assert_standard_axioms HumesLaw.Barrier.factual_iff_settled_everywhere
#print axioms HumesLaw.Barrier.induced_factual
#assert_standard_axioms HumesLaw.Barrier.induced_factual
#print axioms HumesLaw.Barrier.induced_largest
#assert_standard_axioms HumesLaw.Barrier.induced_largest
#print axioms HumesLaw.Barrier.induced_equivalence
#assert_standard_axioms HumesLaw.Barrier.induced_equivalence
#print axioms HumesLaw.Barrier.settled_of_settled_induced
#assert_standard_axioms HumesLaw.Barrier.settled_of_settled_induced
#print axioms HumesLaw.Barrier.doesWorkAt_induced
#assert_standard_axioms HumesLaw.Barrier.doesWorkAt_induced
#print axioms HumesLaw.Barrier.master_of_class
#assert_standard_axioms HumesLaw.Barrier.master_of_class
#print axioms HumesLaw.Barrier.master
#assert_standard_axioms HumesLaw.Barrier.master
#print axioms HumesLaw.Barrier.master'
#assert_standard_axioms HumesLaw.Barrier.master'
#print axioms HumesLaw.Barrier.master_true
#assert_standard_axioms HumesLaw.Barrier.master_true
#print axioms HumesLaw.Barrier.classification
#assert_standard_axioms HumesLaw.Barrier.classification
#print axioms HumesLaw.Barrier.classification_of_class
#assert_standard_axioms HumesLaw.Barrier.classification_of_class
#print axioms HumesLaw.Barrier.settled_iff_decided
#assert_standard_axioms HumesLaw.Barrier.settled_iff_decided
#print axioms HumesLaw.Barrier.doesWorkAt_iff_undecided
#assert_standard_axioms HumesLaw.Barrier.doesWorkAt_iff_undecided
#print axioms HumesLaw.Barrier.jointlyFactual_of_factual
#assert_standard_axioms HumesLaw.Barrier.jointlyFactual_of_factual
#print axioms HumesLaw.Barrier.master_joint
#assert_standard_axioms HumesLaw.Barrier.master_joint
#print axioms HumesLaw.Barrier.classification_joint
#assert_standard_axioms HumesLaw.Barrier.classification_joint
#print axioms HumesLaw.Barrier.no_fourth_bin
#assert_standard_axioms HumesLaw.Barrier.no_fourth_bin
#print axioms HumesLaw.Barrier.repair_needs_bridge
#assert_standard_axioms HumesLaw.Barrier.repair_needs_bridge
#print axioms HumesLaw.Barrier.factual_iff_preserved
#assert_standard_axioms HumesLaw.Barrier.factual_iff_preserved
#print axioms HumesLaw.Barrier.master_of_preserved
#assert_standard_axioms HumesLaw.Barrier.master_of_preserved
#print axioms HumesLaw.Barrier.general_barrier
#assert_standard_axioms HumesLaw.Barrier.general_barrier
#print axioms HumesLaw.Barrier.Fragile.doesWorkAt
#assert_standard_axioms HumesLaw.Barrier.Fragile.doesWorkAt

-- Supporting results (HumesLaw.Barrier.Supporting)
#print axioms HumesLaw.Barrier.factual_premises_needed
#assert_standard_axioms HumesLaw.Barrier.factual_premises_needed
#print axioms HumesLaw.Barrier.validity_needed
#assert_standard_axioms HumesLaw.Barrier.validity_needed
#print axioms HumesLaw.Barrier.locality_needed
#assert_standard_axioms HumesLaw.Barrier.locality_needed
#print axioms HumesLaw.Barrier.global_version_false
#assert_standard_axioms HumesLaw.Barrier.global_version_false
#print axioms HumesLaw.Barrier.decided_needs_equivalence
#assert_standard_axioms HumesLaw.Barrier.decided_needs_equivalence
#print axioms HumesLaw.Barrier.bins_overlap
#assert_standard_axioms HumesLaw.Barrier.bins_overlap
#print axioms HumesLaw.Barrier.jointlyFactual_strictly_weaker
#assert_standard_axioms HumesLaw.Barrier.jointlyFactual_strictly_weaker
#print axioms HumesLaw.Barrier.validOn_iff_valid_insert
#assert_standard_axioms HumesLaw.Barrier.validOn_iff_valid_insert
#print axioms HumesLaw.Barrier.restrict_valid_iff
#assert_standard_axioms HumesLaw.Barrier.restrict_valid_iff
#print axioms HumesLaw.Barrier.narrowing_not_factual
#assert_standard_axioms HumesLaw.Barrier.narrowing_not_factual
#print axioms HumesLaw.Barrier.nonvacuous
#assert_standard_axioms HumesLaw.Barrier.nonvacuous
#print axioms HumesLaw.Barrier.moral_does_work_everywhere
#assert_standard_axioms HumesLaw.Barrier.moral_does_work_everywhere
#print axioms HumesLaw.Barrier.idle_of_definition
#assert_standard_axioms HumesLaw.Barrier.idle_of_definition
#print axioms HumesLaw.Barrier.idle_of_no_moral_variation
#assert_standard_axioms HumesLaw.Barrier.idle_of_no_moral_variation
#print axioms HumesLaw.Barrier.idle_of_supervenient_restriction
#assert_standard_axioms HumesLaw.Barrier.idle_of_supervenient_restriction

-- Gallery (HumesLaw.Barrier.Gallery)
#print axioms HumesLaw.Barrier.Gallery.missing_bridge
#assert_standard_axioms HumesLaw.Barrier.Gallery.missing_bridge
#print axioms HumesLaw.Barrier.Gallery.idle_of_factual
#assert_standard_axioms HumesLaw.Barrier.Gallery.idle_of_factual
#print axioms HumesLaw.Barrier.Gallery.working_verdict
#assert_standard_axioms HumesLaw.Barrier.Gallery.working_verdict
#print axioms HumesLaw.Barrier.Gallery.readings_exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.readings_exhaustive
#print axioms HumesLaw.Barrier.Gallery.valid_exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.valid_exhaustive
#print axioms HumesLaw.Barrier.Gallery.Prior.valid
#assert_standard_axioms HumesLaw.Barrier.Gallery.Prior.valid
#print axioms HumesLaw.Barrier.Gallery.Prior.idle
#assert_standard_axioms HumesLaw.Barrier.Gallery.Prior.idle
#print axioms HumesLaw.Barrier.Gallery.Prior.works_only_where_premise_false
#assert_standard_axioms HumesLaw.Barrier.Gallery.Prior.works_only_where_premise_false
#print axioms HumesLaw.Barrier.Gallery.Prior.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.Prior.exhaustive
#print axioms HumesLaw.Barrier.Gallery.Prior.witness
#assert_standard_axioms HumesLaw.Barrier.Gallery.Prior.witness
#print axioms HumesLaw.Barrier.Gallery.ContradictoryPremises.idle
#assert_standard_axioms HumesLaw.Barrier.Gallery.ContradictoryPremises.idle
#print axioms HumesLaw.Barrier.Gallery.ContradictoryPremises.witness
#assert_standard_axioms HumesLaw.Barrier.Gallery.ContradictoryPremises.witness
#print axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.with_oic_valid
#assert_standard_axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.with_oic_valid
#print axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.as_premise
#assert_standard_axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.as_premise
#print axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.oic_not_factual
#assert_standard_axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.oic_not_factual
#print axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.as_logic
#assert_standard_axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.as_logic
#print axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.exhaustive
#print axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.Witness.hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.OughtImpliesCan.Witness.hypotheses
#print axioms HumesLaw.Barrier.Gallery.BlackChess.readingA
#assert_standard_axioms HumesLaw.Barrier.Gallery.BlackChess.readingA
#print axioms HumesLaw.Barrier.Gallery.BlackChess.readingB
#assert_standard_axioms HumesLaw.Barrier.Gallery.BlackChess.readingB
#print axioms HumesLaw.Barrier.Gallery.BlackChess.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.BlackChess.exhaustive
#print axioms HumesLaw.Barrier.Gallery.BlackChess.Witness.readingA_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.BlackChess.Witness.readingA_hypotheses
#print axioms HumesLaw.Barrier.Gallery.BlackChess.Witness.readingB_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.BlackChess.Witness.readingB_hypotheses
#print axioms HumesLaw.Barrier.Gallery.Searle.readingA
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.readingA
#print axioms HumesLaw.Barrier.Gallery.Searle.readingB
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.readingB
#print axioms HumesLaw.Barrier.Gallery.Searle.readingC
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.readingC
#print axioms HumesLaw.Barrier.Gallery.Searle.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.exhaustive
#print axioms HumesLaw.Barrier.Gallery.Searle.Witness.readingA_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.Witness.readingA_hypotheses
#print axioms HumesLaw.Barrier.Gallery.Searle.Witness.readingB_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.Witness.readingB_hypotheses
#print axioms HumesLaw.Barrier.Gallery.Searle.Witness.readingC_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.Searle.Witness.readingC_hypotheses
#print axioms HumesLaw.Barrier.Gallery.FunctionalGood.readingA
#assert_standard_axioms HumesLaw.Barrier.Gallery.FunctionalGood.readingA
#print axioms HumesLaw.Barrier.Gallery.FunctionalGood.readingB
#assert_standard_axioms HumesLaw.Barrier.Gallery.FunctionalGood.readingB
#print axioms HumesLaw.Barrier.Gallery.FunctionalGood.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.FunctionalGood.exhaustive
#print axioms HumesLaw.Barrier.Gallery.FunctionalGood.Witness.readingA_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.FunctionalGood.Witness.readingA_hypotheses
#print axioms HumesLaw.Barrier.Gallery.FunctionalGood.Witness.readingB_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.FunctionalGood.Witness.readingB_hypotheses
#print axioms HumesLaw.Barrier.Gallery.AnalyticDefinition.idle
#assert_standard_axioms HumesLaw.Barrier.Gallery.AnalyticDefinition.idle
#print axioms HumesLaw.Barrier.Gallery.AnalyticDefinition.never_works
#assert_standard_axioms HumesLaw.Barrier.Gallery.AnalyticDefinition.never_works
#print axioms HumesLaw.Barrier.Gallery.AnalyticDefinition.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.AnalyticDefinition.exhaustive
#print axioms HumesLaw.Barrier.Gallery.Supervenience.as_premise
#assert_standard_axioms HumesLaw.Barrier.Gallery.Supervenience.as_premise
#print axioms HumesLaw.Barrier.Gallery.Supervenience.built_in
#assert_standard_axioms HumesLaw.Barrier.Gallery.Supervenience.built_in
#print axioms HumesLaw.Barrier.Gallery.Supervenience.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.Supervenience.exhaustive
#print axioms HumesLaw.Barrier.Gallery.Supervenience.Witness.as_premise_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.Supervenience.Witness.as_premise_hypotheses
#print axioms HumesLaw.Barrier.Gallery.Supervenience.Witness.built_in_hypotheses
#assert_standard_axioms HumesLaw.Barrier.Gallery.Supervenience.Witness.built_in_hypotheses
#print axioms HumesLaw.Barrier.Gallery.Neuroscience.readingA
#assert_standard_axioms HumesLaw.Barrier.Gallery.Neuroscience.readingA
#print axioms HumesLaw.Barrier.Gallery.Neuroscience.readingB
#assert_standard_axioms HumesLaw.Barrier.Gallery.Neuroscience.readingB
#print axioms HumesLaw.Barrier.Gallery.Neuroscience.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.Neuroscience.exhaustive
#print axioms HumesLaw.Barrier.Gallery.Neuroscience.witness
#assert_standard_axioms HumesLaw.Barrier.Gallery.Neuroscience.witness
#print axioms HumesLaw.Barrier.Gallery.DivineCommand.readingA
#assert_standard_axioms HumesLaw.Barrier.Gallery.DivineCommand.readingA
#print axioms HumesLaw.Barrier.Gallery.DivineCommand.readingB
#assert_standard_axioms HumesLaw.Barrier.Gallery.DivineCommand.readingB
#print axioms HumesLaw.Barrier.Gallery.DivineCommand.exhaustive
#assert_standard_axioms HumesLaw.Barrier.Gallery.DivineCommand.exhaustive
#print axioms HumesLaw.Barrier.Gallery.DivineCommand.witness
#assert_standard_axioms HumesLaw.Barrier.Gallery.DivineCommand.witness

-- SDL as an instance of the core (HumesLaw.Barrier.SDLInstance)
#print axioms HumesLaw.Barrier.SDLInstance.entails_iff_valid
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.entails_iff_valid
#print axioms HumesLaw.Barrier.SDLInstance.descriptive_factual
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.descriptive_factual
#print axioms HumesLaw.Barrier.SDLInstance.narrow_sameFacts_iff_induced
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.narrow_sameFacts_iff_induced
#print axioms HumesLaw.Barrier.SDLInstance.normative_iff_fragile
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.normative_iff_fragile
#print axioms HumesLaw.Barrier.SDLInstance.humes_law_via_barrier
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.humes_law_via_barrier
#print axioms HumesLaw.Barrier.SDLInstance.local_humes_law
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.local_humes_law
#print axioms HumesLaw.Barrier.SDLInstance.ought_atom_does_work_everywhere
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.ought_atom_does_work_everywhere
#print axioms HumesLaw.Barrier.SDLInstance.prior_idle
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.prior_idle
#print axioms HumesLaw.Barrier.SDLInstance.prior_does_work_somewhere
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.prior_does_work_somewhere
#print axioms HumesLaw.Barrier.SDLInstance.settled_invariant_under_reinterpretation
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.settled_invariant_under_reinterpretation
#print axioms HumesLaw.Barrier.SDLInstance.entailed_invariant_under_reinterpretation
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.entailed_invariant_under_reinterpretation
#print axioms HumesLaw.Barrier.SDLInstance.scope_replacement_counterexample
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.scope_replacement_counterexample
#print axioms HumesLaw.Barrier.SDLInstance.wide_sameFacts_iff_induced
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.wide_sameFacts_iff_induced
#print axioms HumesLaw.Barrier.SDLInstance.bridge_humes_law_via_barrier
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.bridge_humes_law_via_barrier
#print axioms HumesLaw.Barrier.SDLInstance.oic_idle_wide
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.oic_idle_wide
#print axioms HumesLaw.Barrier.SDLInstance.cannot_not_factual_narrow
#assert_standard_axioms HumesLaw.Barrier.SDLInstance.cannot_not_factual_narrow
-- Formality (HumesLaw.Barrier.Formality)
#print axioms HumesLaw.entails_subst
#assert_standard_axioms HumesLaw.entails_subst
#print axioms HumesLaw.Barrier.Formality.entailsOn_iff_validOn
#assert_standard_axioms HumesLaw.Barrier.Formality.entailsOn_iff_validOn
#print axioms HumesLaw.Barrier.Formality.substClosed_of_frameClass
#assert_standard_axioms HumesLaw.Barrier.Formality.substClosed_of_frameClass
#print axioms HumesLaw.Barrier.Formality.substClosed_all
#assert_standard_axioms HumesLaw.Barrier.Formality.substClosed_all
#print axioms HumesLaw.Barrier.Formality.formal_sound_for_collapse
#assert_standard_axioms HumesLaw.Barrier.Formality.formal_sound_for_collapse
#print axioms HumesLaw.Barrier.Formality.formal_ought_entailed
#assert_standard_axioms HumesLaw.Barrier.Formality.formal_ought_entailed
#print axioms HumesLaw.Barrier.Formality.no_formal_bridge
#assert_standard_axioms HumesLaw.Barrier.Formality.no_formal_bridge
#print axioms HumesLaw.Barrier.Formality.formal_ought_collapse
#assert_standard_axioms HumesLaw.Barrier.Formality.formal_ought_collapse
#print axioms HumesLaw.Barrier.Formality.collapse_ought_iff
#assert_standard_axioms HumesLaw.Barrier.Formality.collapse_ought_iff
#print axioms HumesLaw.Barrier.Formality.collapse_all_factual
#assert_standard_axioms HumesLaw.Barrier.Formality.collapse_all_factual
#print axioms HumesLaw.Barrier.Formality.collapse_nothing_works
#assert_standard_axioms HumesLaw.Barrier.Formality.collapse_nothing_works
#print axioms HumesLaw.Barrier.Formality.formality_dilemma
#assert_standard_axioms HumesLaw.Barrier.Formality.formality_dilemma
#print axioms HumesLaw.Barrier.Formality.formal_negative_ought_collapse
#assert_standard_axioms HumesLaw.Barrier.Formality.formal_negative_ought_collapse
#print axioms HumesLaw.Barrier.Formality.formality_dilemma_negative
#assert_standard_axioms HumesLaw.Barrier.Formality.formality_dilemma_negative
#print axioms HumesLaw.Barrier.Formality.bridgeNarrowing_not_formal
#assert_standard_axioms HumesLaw.Barrier.Formality.bridgeNarrowing_not_formal
#print axioms HumesLaw.Barrier.Formality.identityFrames_substClosed
#assert_standard_axioms HumesLaw.Barrier.Formality.identityFrames_substClosed
#print axioms HumesLaw.Barrier.Formality.identityFrames_bridge
#assert_standard_axioms HumesLaw.Barrier.Formality.identityFrames_bridge
#print axioms HumesLaw.Barrier.Formality.identityFrames_collapse
#assert_standard_axioms HumesLaw.Barrier.Formality.identityFrames_collapse
#print axioms HumesLaw.Barrier.Formality.reflexiveFrames_substClosed
#assert_standard_axioms HumesLaw.Barrier.Formality.reflexiveFrames_substClosed
#print axioms HumesLaw.Barrier.Formality.reflexiveFrames_bridge
#assert_standard_axioms HumesLaw.Barrier.Formality.reflexiveFrames_bridge
#print axioms HumesLaw.Barrier.Formality.reflexiveFrames_collapse
#assert_standard_axioms HumesLaw.Barrier.Formality.reflexiveFrames_collapse

-- Formality for every possible-situations reading of "ought" (HumesLaw.Barrier.FormalityGeneral)
#print axioms HumesLaw.Intensional.sat_boolean
#assert_standard_axioms HumesLaw.Intensional.sat_boolean
#print axioms HumesLaw.Intensional.sat_box_congr
#assert_standard_axioms HumesLaw.Intensional.sat_box_congr
#print axioms HumesLaw.Intensional.sat_ofSDL
#assert_standard_axioms HumesLaw.Intensional.sat_ofSDL
#print axioms HumesLaw.Intensional.sat_subst
#assert_standard_axioms HumesLaw.Intensional.sat_subst
#print axioms HumesLaw.Intensional.entailsOn_iff_validOn
#assert_standard_axioms HumesLaw.Intensional.entailsOn_iff_validOn
#print axioms HumesLaw.Intensional.substClosed_of_frameClass
#assert_standard_axioms HumesLaw.Intensional.substClosed_of_frameClass
#print axioms HumesLaw.Intensional.formal_ought_entailed
#assert_standard_axioms HumesLaw.Intensional.formal_ought_entailed
#print axioms HumesLaw.Intensional.no_formal_bridge
#assert_standard_axioms HumesLaw.Intensional.no_formal_bridge
#print axioms HumesLaw.Intensional.formality_trilemma
#assert_standard_axioms HumesLaw.Intensional.formality_trilemma
#print axioms HumesLaw.Intensional.collapse_ought_iff
#assert_standard_axioms HumesLaw.Intensional.collapse_ought_iff
#print axioms HumesLaw.Intensional.formality_trilemma_negative
#assert_standard_axioms HumesLaw.Intensional.formality_trilemma_negative
#print axioms HumesLaw.Intensional.bridgeNarrowing_not_formal
#assert_standard_axioms HumesLaw.Intensional.bridgeNarrowing_not_formal
#print axioms HumesLaw.Intensional.everythingOught_formal
#assert_standard_axioms HumesLaw.Intensional.everythingOught_formal
#print axioms HumesLaw.Intensional.everythingOught_horn
#assert_standard_axioms HumesLaw.Intensional.everythingOught_horn
#print axioms HumesLaw.Intensional.oughtIsIs_formal
#assert_standard_axioms HumesLaw.Intensional.oughtIsIs_formal
#print axioms HumesLaw.Intensional.oughtIsIs_horn
#assert_standard_axioms HumesLaw.Intensional.oughtIsIs_horn
#print axioms HumesLaw.Intensional.nothingOught_formal
#assert_standard_axioms HumesLaw.Intensional.nothingOught_formal
#print axioms HumesLaw.Intensional.nothingOught_horn
#assert_standard_axioms HumesLaw.Intensional.nothingOught_horn

-- Proof system (HumesLaw.ProofSystem)
#print axioms HumesLaw.ProofSystem.derives_sound
#assert_standard_axioms HumesLaw.ProofSystem.derives_sound
#print axioms HumesLaw.ProofSystem.no_derivation
#assert_standard_axioms HumesLaw.ProofSystem.no_derivation
#print axioms HumesLaw.ProofSystem.derivation_idle
#assert_standard_axioms HumesLaw.ProofSystem.derivation_idle
#print axioms HumesLaw.ProofSystem.prior_derivable
#assert_standard_axioms HumesLaw.ProofSystem.prior_derivable
#print axioms HumesLaw.ProofSystem.ought_not_derivable
#assert_standard_axioms HumesLaw.ProofSystem.ought_not_derivable

-- Completeness (HumesLaw.Completeness)
#print axioms HumesLaw.ProofSystem.deduction
#assert_standard_axioms HumesLaw.ProofSystem.deduction
#print axioms HumesLaw.ProofSystem.lindenbaum
#assert_standard_axioms HumesLaw.ProofSystem.lindenbaum
#print axioms HumesLaw.ProofSystem.tower_total
#assert_standard_axioms HumesLaw.ProofSystem.tower_total
#print axioms HumesLaw.ProofSystem.boxed_consistent
#assert_standard_axioms HumesLaw.ProofSystem.boxed_consistent
#print axioms HumesLaw.ProofSystem.truth_lemma
#assert_standard_axioms HumesLaw.ProofSystem.truth_lemma
#print axioms HumesLaw.ProofSystem.satisfiable_of_consistent
#assert_standard_axioms HumesLaw.ProofSystem.satisfiable_of_consistent
#print axioms HumesLaw.ProofSystem.completeness
#assert_standard_axioms HumesLaw.ProofSystem.completeness
#print axioms HumesLaw.ProofSystem.derives_iff_entails
#assert_standard_axioms HumesLaw.ProofSystem.derives_iff_entails
#print axioms HumesLaw.ProofSystem.consistent_iff_satisfiable
#assert_standard_axioms HumesLaw.ProofSystem.consistent_iff_satisfiable
#print axioms HumesLaw.ProofSystem.no_derivation_of_consistent
#assert_standard_axioms HumesLaw.ProofSystem.no_derivation_of_consistent
