import Vulnology.CWE.BlockControlProtocol

namespace VulnologyTests.Proofs.BlockControlProtocol

theorem case_483_to_670_misplaced_tail_changes_the_false_path : (
open CWE CWE.BlockControlProtocol in ∀ {source : Option (List Token)} {environment : Environment},
  (∀ parsed, sourceParse (.block source) = .ok parsed → parsed.body ++ parsed.tail = environment.intended →
    ∀ before, sequence parsed.tail before ≠ reference environment false before) →
  IncorrectBlockDelimitation (blockModel (.block source) environment) () →
  AlwaysIncorrectControlFlowImplementation (flowModel (.block source) environment)
) :=
@CWE.BlockControlProtocol.misplaced_tail_changes_false_path

end VulnologyTests.Proofs.BlockControlProtocol
