import Vulnology.CWE.LogRecordStructure
import VulnologyExamples.LineHeaderLogExamples

namespace VulnologyTests.Proofs.LogRecordStructure__LineHeaderLogExamples

theorem case_117_and_116_written_record_breaks_the_single_group_contract : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in let enc : OutputEncoding Input Wire (List (List Nat)) Nat :=
    ⟨logging.use.boundary.elements.flow, Option.map List.length, fun _ => 1⟩
  ImproperLogNeutralization logging crlfLog ∧ ImproperOutputEncoding enc crlfLog
) :=
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in by
  refine ⟨external_crlf_is_written_without_any_reader, LogNeutralization.writtenRecord_changesStructure
    (record := crlfRecordWire) (outcome := meaning crlfRecordWire) external_crlf_is_written_without_any_reader rfl ?_ rfl ?_⟩
  · intro wire _ produced _
    change (evaluate crlfLog).output = some wire at produced
    have recorded : (evaluate crlfLog).output = some crlfRecordWire := by decide
    exact Option.some.inj (produced.symm.trans recorded)
  · decide

theorem case_117_written_record_preserves_a_nonempty_batch_contract : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in let enc : OutputEncoding Input Wire (List (List Nat)) Bool :=
    ⟨logging.use.boundary.elements.flow, Option.map List.isEmpty, fun _ => false⟩
  ImproperLogNeutralization logging crlfLog ∧ ¬ ImproperOutputEncoding enc crlfLog
) :=
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in by
  refine ⟨external_crlf_is_written_without_any_reader, ?_⟩
  rintro ⟨_, wire, groups, produced, interpreted, wrong⟩
  change (evaluate crlfLog).output = some wire at produced
  have recorded : (evaluate crlfLog).output = some crlfRecordWire := by decide
  obtain rfl := Option.some.inj (produced.symm.trans recorded)
  change groups = meaning crlfRecordWire at interpreted
  subst groups
  exact wrong rfl

end VulnologyTests.Proofs.LogRecordStructure__LineHeaderLogExamples
