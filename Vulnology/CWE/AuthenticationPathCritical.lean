import Vulnology.CWE.AuthenticationPathModel
import Vulnology.CWE.AuthenticationModel

namespace CWE

theorem alternatePath_with_reached_critical_function
    {Context Path Function Identity Evidence : Type}
    {paths : AuthenticationPaths Context Path Function} {context : Context}
    (critical : CriticalAuthentication (Context × Path) Identity Evidence Function)
    (weakness : AlternateAuthenticationPath paths context)
    (inScope : ∀ path, paths.inScope context → paths.available context path →
      critical.authentication.inScope (context, path))
    (observed : ∀ path, paths.admitted context path none →
      critical.authentication.reached (context, path) ∧ critical.authentication.check (context, path) = none)
    (sameFunction : ∀ path fn, paths.routes context path fn → critical.functionality (context, path) = fn)
    (criticality : ∀ fn, paths.required context fn →
      critical.requiresProvableIdentity fn ∨ critical.significantResources fn) :
    ∃ path, path ≠ paths.primary context ∧ MissingCriticalAuthentication critical (context, path) := by
  rcases weakness with ⟨scope, path, fn, alternate, available, _, route, required, admitted⟩
  obtain ⟨reached, absent⟩ := observed path admitted
  exact ⟨path, alternate, inScope path scope available, reached,
    sameFunction path fn route ▸ criticality fn required, absent⟩

end CWE
