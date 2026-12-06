import Vulnology.CWE.SwitchControlProtocol

namespace VulnologyTests.Proofs.SwitchControlProtocol

theorem case_484_to_670_fallthrough_changes_every_result_on_its_path : (
open CWE CWE.SwitchControlProtocol in ∀ {source : Option (List Token)} {branches : List Branch} {environment : Environment},
  sourceParse (.switch source) = .ok branches →
  (∀ visited earlier first next suffix, codeTrace visited = earlier ++ first :: next :: suffix →
    first ≠ next → first.body ≠ [] → next.body ≠ [] → first.stop = .fallthrough → environment.singleBranch = true →
    ∀ selector before, admitted environment.domain selector = true →
      (run branches selector before).visited.map Branch.label = visited.map Branch.label →
      (run branches selector before).after ≠ reference environment branches selector before) →
  OmittedBreakInSwitch (switchModel environment (.switch source)) () →
  AlwaysIncorrectControlFlowImplementation (flowModel environment (.switch source))
) :=
@CWE.SwitchControlProtocol.fallthrough_changes_path_result

end VulnologyTests.Proofs.SwitchControlProtocol
