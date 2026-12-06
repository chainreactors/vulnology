import Vulnology.Mod.PairedDelimiters

namespace VulnologyTests.Proofs.PairedDelimiters

theorem paired_balanced : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model raw) [0, 7, 1]
) :=
CWE.PairedDelimiterExamples.balanced_group_changes

theorem paired_nested : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model raw) [0, 7, 0, 8, 1, 9, 1]
) :=
CWE.PairedDelimiterExamples.nested_groups_change

theorem paired_unmatched_open : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model raw) [0, 7]
) :=
CWE.PairedDelimiterExamples.unmatched_open_changes

theorem paired_unmatched_close : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model raw) [7, 1]
) :=
CWE.PairedDelimiterExamples.unmatched_close_changes

theorem paired_nested_tree : (
open CWE CWE.PairedDelimiterExamples in parse (raw [0, 7, 0, 8, 1, 9, 1]) = some [.group [.datum 7, .group [.datum 8], .datum 9]]
) :=
CWE.PairedDelimiterExamples.nested_tree

theorem paired_quoted_all : (
open CWE CWE.PairedDelimiterExamples in ∀ input, ¬ PairedDelimiterNeutralization (model quoted) input
) :=
CWE.PairedDelimiterExamples.quoted_all_safe

theorem paired_ordinary_data : (
open CWE CWE.PairedDelimiterExamples in ¬ PairedDelimiterNeutralization (model raw) [7, 8]
) :=
CWE.PairedDelimiterExamples.ordinary_data_safe

theorem paired_permitted : (
open CWE CWE.PairedDelimiterExamples in ∀ input, ¬ PairedDelimiterNeutralization permitted input
) :=
CWE.PairedDelimiterExamples.permitted_group_not_a_failure

theorem paired_no_observation : (
open CWE CWE.PairedDelimiterExamples in ∀ input, ¬ PairedDelimiterNeutralization missingObservation input
) :=
CWE.PairedDelimiterExamples.missing_observation_safe

theorem paired_nonexistent : (
open CWE CWE.PairedDelimiterExamples in ¬ (GroupUse.mk none none : GroupUse Nat).Matches rule
) :=
CWE.PairedDelimiterExamples.nonexistent_group_not_matched

theorem paired_outside_end : (
open CWE CWE.PairedDelimiterExamples in ¬ (opening 3).Valid 3
) :=
CWE.PairedDelimiterExamples.outside_end_not_valid

theorem paired_lifts_138 : (
open CWE CWE.PairedDelimiterExamples in ImproperSpecialElementNeutralization (model raw).observed.elements [0, 7, 1]
) :=
CWE.pairedDelimiterNeutralization_implies_improperSpecialElementNeutralization CWE.PairedDelimiterExamples.balanced_group_changes

theorem case_157_to_138 : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PairedDelimiters Input Wire Meaning Token} {input : Input}, PairedDelimiterNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.pairedDelimiterNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_157 : (
open CWE CWE.PairedDelimiterExamples in ImproperSpecialElementNeutralization permitted.observed.elements [0, 7, 1] ∧ ¬ PairedDelimiterNeutralization permitted [0, 7, 1]
) :=
by
  have changed := CWE.pairedDelimiterNeutralization_implies_improperSpecialElementNeutralization CWE.PairedDelimiterExamples.balanced_group_changes
  exact ⟨changed, CWE.PairedDelimiterExamples.permitted_group_not_a_failure _⟩

end VulnologyTests.Proofs.PairedDelimiters
