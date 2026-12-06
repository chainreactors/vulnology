import VulnologyTests.Assert
import Vulnology.Mod.PairedDelimiters

namespace VulnologyTests.Rejections.PairedDelimiters

-- paired-balanced-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model quoted) [0, 7, 1]
) :=
CWE.PairedDelimiterExamples.balanced_group_changes

-- paired-nested-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model quoted) [0, 7, 0, 8, 1, 9, 1]
) :=
CWE.PairedDelimiterExamples.nested_groups_change

-- paired-unmatched-open-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model quoted) [0, 7]
) :=
CWE.PairedDelimiterExamples.unmatched_open_changes

-- paired-unmatched-close-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization (model quoted) [7, 1]
) :=
CWE.PairedDelimiterExamples.unmatched_close_changes

-- paired-permitted-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization permitted [0, 7, 1]
) :=
CWE.PairedDelimiterExamples.balanced_group_changes

-- paired-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in PairedDelimiterNeutralization missingObservation [0, 7, 1]
) :=
CWE.PairedDelimiterExamples.balanced_group_changes

-- paired-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in ¬ PairedDelimiterNeutralization (model raw) [0, 7, 1]
) :=
CWE.PairedDelimiterExamples.quoted_all_safe [0, 7, 1]

-- paired-outside-end-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in (opening 3).Valid 3
) :=
by exact (show (CWE.PairedDelimiterExamples.opening 2).Valid 3 from ⟨by decide, by decide⟩)

-- paired-no-end-overclaim
expect_proof_error
example : (
open CWE CWE.PairedDelimiterExamples in (GroupUse.mk none none : GroupUse Nat).Matches rule
) :=
by exact (show (CWE.GroupUse.mk (some (CWE.PairedDelimiterExamples.opening 0)) none).Matches CWE.PairedDelimiterExamples.rule from Or.inl ⟨_, rfl, rfl⟩)

end VulnologyTests.Rejections.PairedDelimiters
