import Vulnology.CWE.ParserModelCoverage
import Vulnology.CWE.ParserInteractionInterpretation

namespace VulnologyTests.Proofs.ParserModelCoverage__ParserInteractionInterpretation

theorem case_437_to_436_possible_dispatched_omission : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionInterpretation in ∀ (k : Known) (contracts : Contracts) (topology : ParserModelCoverage.Topology),
  IncompleteEndpointModel (ParserModelCoverage.model .unchecked topology k) () →
  ∃ input obs, let changed := { k with input := input }
    (runPair .unchecked changed ⟨[], []⟩).2 = .completed changed obs ∧
    InterpretationConflict (model changed obs contracts) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionInterpretation in fun k contracts topology incomplete => by
  obtain ⟨bound, _, _, different⟩ := (ParserModelCoverage.incomplete_iff _ _ _).mp incomplete
  obtain ⟨input, mismatch⟩ := ParserModelCoverage.different_algorithms_have_behavior_witness _ _ k.field different
  let changed := { k with input := input }
  exact ⟨input, ⟨some (receipts changed), agrees changed (receipts changed), true, none⟩, rfl,
    (conflict_iff _ _ _).mpr ⟨bound.2.2.2.2.2.1, rfl, rfl, mismatch⟩⟩

end VulnologyTests.Proofs.ParserModelCoverage__ParserInteractionInterpretation
