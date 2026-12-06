import VulnologyExamples.PasswordComparisonExamples

namespace VulnologyTests.Proofs.PasswordComparisonExamples

theorem case_836_joined_components : (
open CWE CWE.PasswordComparison CWE.PasswordComparison.Examples in UseOfPasswordHashInsteadOfPasswordForAuthentication checked ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication localCheck ∧ localCheck.pattern .verifier ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with verifier := false} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with sent := some (true,false,.candidate)} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with reference := some ⟨true,false,.reference⟩} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with compared := none}
) :=
CWE.PasswordComparison.Examples.boundaries

theorem case_836_operand_order_and_use : (
open CWE CWE.PasswordComparison CWE.PasswordComparison.Examples in UseOfPasswordHashInsteadOfPasswordForAuthentication (PasswordComparison.Examples.compare .reference .candidate false .inboundAuthentication) ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication (PasswordComparison.Examples.compare .word .reference true .inboundAuthentication) ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication (PasswordComparison.Examples.compare .candidate .reference true .cryptographicOperation)
) :=
CWE.PasswordComparison.Examples.actual_operands

theorem case_836_same_token_and_claim : (
open CWE CWE.PasswordComparison CWE.PasswordComparison.Examples in ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with derivations := [⟨false,.reference,.candidate⟩]} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with derivations := [⟨false,.word,.word⟩]} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with sent := none} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with reference := some ⟨false,true,.reference⟩} ∧ ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with compared := some ⟨true,false,.candidate,.reference,true,.inboundAuthentication⟩}
) :=
CWE.PasswordComparison.Examples.separate_origins

theorem case_836_refused_identity : (
open CWE CWE.PasswordComparison CWE.PasswordComparison.Examples in UseOfPasswordHashInsteadOfPasswordForAuthentication (PasswordComparison.Examples.compare .candidate .reference false .inboundAuthentication) ∧ ¬ WeakAuthentication rejected ()
) :=
CWE.PasswordComparison.Examples.refused_identity

theorem case_836_independent_gate : (
open CWE CWE.PasswordComparison CWE.PasswordComparison.Examples in ∀ {F V A : Type} (m : ClientTrust Unit F V A), (m.security.effect () (m.security.input.actual ()) → m.security.permitted () (m.security.input.actual ())) → UseOfPasswordHashInsteadOfPasswordForAuthentication checked ∧ ¬ ClientSideEnforcementOfServerSideSecurity m ()
) :=
@CWE.PasswordComparison.Examples.independent_gate

end VulnologyTests.Proofs.PasswordComparisonExamples
