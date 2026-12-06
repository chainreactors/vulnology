import Vulnology.Mod.InputLeaders

namespace VulnologyTests.Proofs.InputLeaders

theorem leader_missing : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model raw) [7, 8]
) :=
CWE.InputLeaderExamples.missing_leader

theorem leader_empty_missing : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model raw) []
) :=
CWE.InputLeaderExamples.empty_input_missing_leader

theorem leader_malformed : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model raw) [1, 7, 8]
) :=
CWE.InputLeaderExamples.malformed_leader

theorem leader_multiple : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model raw) [1, 2, 1, 2, 7]
) :=
CWE.InputLeaderExamples.multiple_leaders

theorem leader_malformed_result : (
open CWE CWE.InputLeaderExamples in parse [1, 7, 8] = none
) :=
CWE.InputLeaderExamples.malformed_result_is_none

theorem leader_valid_header : (
open CWE CWE.InputLeaderExamples in ¬ ImproperInputLeaderNeutralization (model raw) [1, 2, 7, 1, 2]
) :=
CWE.InputLeaderExamples.valid_leader_safe

theorem leader_optional : (
open CWE CWE.InputLeaderExamples in ¬ ImproperInputLeaderNeutralization (model raw false true) [7, 8]
) :=
CWE.InputLeaderExamples.optional_missing_not_a_defect

theorem leader_permitted_multiple : (
open CWE CWE.InputLeaderExamples in ¬ ImproperInputLeaderNeutralization (model raw true false) [1, 2, 1, 2, 7]
) :=
CWE.InputLeaderExamples.permitted_multiple_not_a_defect

theorem leader_repaired_all : (
open CWE CWE.InputLeaderExamples in ∀ input required single, ¬ ImproperInputLeaderNeutralization (model repair required single) input
) :=
CWE.InputLeaderExamples.repaired_all_rules_safe

theorem leader_body_preserved : (
open CWE CWE.InputLeaderExamples in ∀ input, parse (repair input) = some (.message (body input))
) :=
CWE.InputLeaderExamples.repair_preserves_body

theorem leader_no_observation : (
open CWE CWE.InputLeaderExamples in ∀ input, ¬ ImproperInputLeaderNeutralization missingObservation input
) :=
CWE.InputLeaderExamples.missing_observation_safe

theorem leader_other_wire : (
open CWE CWE.InputLeaderExamples in ¬ ImproperInputLeaderNeutralization observationOnOtherWire [7, 8]
) :=
CWE.InputLeaderExamples.other_wire_not_a_binding

theorem leader_other_outcome : (
open CWE CWE.InputLeaderExamples in ¬ ImproperInputLeaderNeutralization observationOnOtherOutcome [7, 8]
) :=
CWE.InputLeaderExamples.other_outcome_not_a_binding

theorem leader_lifts_138 : (
open CWE CWE.InputLeaderExamples in ImproperSpecialElementNeutralization (model raw).observed.elements [7, 8]
) :=
CWE.inputLeaderNeutralization_implies_improperSpecialElementNeutralization CWE.InputLeaderExamples.missing_leader

theorem leader_nonempty_rule : (
∀ rule : CWE.LeaderRule Nat, rule.marker ≠ []
) :=
by intro rule; exact rule.nonempty

theorem case_148_to_138 : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : InputLeaders Input Wire Meaning Token} {input : Input}, ImproperInputLeaderNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.inputLeaderNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_148 : (
open CWE CWE.InputLeaderExamples in ImproperSpecialElementNeutralization (model raw true false).observed.elements [1, 2, 1, 2, 7] ∧ ¬ ImproperInputLeaderNeutralization (model raw true false) [1, 2, 1, 2, 7]
) :=
by
  have changed := CWE.inputLeaderNeutralization_implies_improperSpecialElementNeutralization CWE.InputLeaderExamples.multiple_leaders
  exact ⟨changed, CWE.InputLeaderExamples.permitted_multiple_not_a_defect⟩

end VulnologyTests.Proofs.InputLeaders
