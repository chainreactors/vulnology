import Vulnology.CWE.SwitchComparisonFactors

namespace VulnologyTests.Proofs.SwitchComparisonFactors

theorem case_478_to_1023_unread_factor_at_reached_switch : (
open CWE CWE.SwitchControlProtocol in ∀ {Entity Result Factor : Type} {observations : DefaultFactorObservation Entity Result Factor}
      {environment : Environment} {program : Program} {request : Request}
      {event : Event} {factor : Factor} {result : Result},
    MissingDefaultCase (staticModel program) () →
    evaluate environment program request = .ran event →
    observations.outsideDefault.comparison.Performed request result →
    observations.outsideDefault.MultipleRequired request →
    observations.outsideDefault.required request factor →
    ¬ observations.outsideDefault.examined request factor →
    ComparisonWithMissingFactors (observations.comparisonAt environment program) request
) :=
@CWE.SwitchControlProtocol.missingDefault_omits_a_required_factor_on_reached_dispatch

end VulnologyTests.Proofs.SwitchComparisonFactors
