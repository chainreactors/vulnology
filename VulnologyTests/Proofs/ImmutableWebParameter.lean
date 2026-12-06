import Vulnology.CWE.ImmutableWebParameter

namespace VulnologyTests.Proofs.ImmutableWebParameter

theorem case_472_verified_value : (
open CWE in ∀ {I V : Type} {m : WebParameter I V}, (∀ i v, m.element.feasible i → m.admitted i = some v → v = m.element.original) → ¬ ExternalControlOfAssumedImmutableWebParameter m
) :=
fun sound => CWE.WebParameter.verified sound

theorem case_472_cookie_selection : (
open CWE in ∀ {I V : Type} {m : WebParameter I V} {cookie critical : Prop} {reference selected : I → Option V}, m.cookieReliance cookie critical reference selected → ExternalControlOfAssumedImmutableWebParameter m
) :=
fun h => CWE.WebParameter.of_cookieReliance h

end VulnologyTests.Proofs.ImmutableWebParameter
