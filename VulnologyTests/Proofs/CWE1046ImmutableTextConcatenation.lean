import Vulnology.CWE.CWE1046ImmutableTextConcatenation

namespace VulnologyTests.Proofs.CWE1046ImmutableTextConcatenation

theorem case_1046_concatenation : (
open CWE in CreationOfImmutableTextUsingConcatenation ⟨.concatenate, true⟩
) :=
open CWE in by decide

theorem case_1046_existing_text : (
open CWE in ¬ CreationOfImmutableTextUsingConcatenation ⟨.reuse, true⟩
) :=
open CWE in by decide

theorem case_1046_mutable_result : (
open CWE in ¬ CreationOfImmutableTextUsingConcatenation ⟨.concatenate, false⟩
) :=
open CWE in by decide

theorem case_1046_literal : (
open CWE in ¬ CreationOfImmutableTextUsingConcatenation ⟨.literal, true⟩
) :=
open CWE in by decide

end VulnologyTests.Proofs.CWE1046ImmutableTextConcatenation
