import Vulnology.CWE.AuthenticationPathCritical

namespace VulnologyTests.Proofs.AuthenticationPathCritical

theorem case_288_to_306_at_the_reached_alternate_path : (
open CWE in ∀ {Context Path Function Identity Evidence : Type}
    {paths : AuthenticationPaths Context Path Function} {context : Context}
    (critical : CriticalAuthentication (Context × Path) Identity Evidence Function)
    (weakness : AlternateAuthenticationPath paths context)
    (inScope : ∀ path, paths.inScope context → paths.available context path →
      critical.authentication.inScope (context, path))
    (observed : ∀ path, paths.admitted context path none →
      critical.authentication.reached (context, path) ∧ critical.authentication.check (context, path) = none)
    (sameFunction : ∀ path fn, paths.routes context path fn → critical.functionality (context, path) = fn)
    (criticality : ∀ fn, paths.required context fn →
      critical.requiresProvableIdentity fn ∨ critical.significantResources fn), ∃ path, path ≠ paths.primary context ∧ MissingCriticalAuthentication critical (context, path)
) :=
@CWE.alternatePath_with_reached_critical_function

end VulnologyTests.Proofs.AuthenticationPathCritical
