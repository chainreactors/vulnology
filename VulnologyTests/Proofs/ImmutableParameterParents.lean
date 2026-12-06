import Vulnology.CWE.ImmutableParameterParents

namespace VulnologyTests.Proofs.ImmutableParameterParents

theorem case_472_to_471 : (
open CWE in ∀ {I V : Type} {m : WebParameter I V} {adversarial : Prop} {effective : I → Option V}, ExternalControlOfAssumedImmutableWebParameter m → adversarial → (∀ i v, m.element.feasible i → m.supplied i = some v → m.admitted i = some v → effective i = some v) → ModificationOfAssumedImmutableData m.element adversarial effective
) :=
fun bad actor write => CWE.WebParameter.to_modification bad actor write

theorem case_472_to_642 : (
open CWE in ∀ {I V O D L A B : Type} {m : WebParameter I V} {s : StoredState O D L A B} {o : O} {d : D} {l : L} {a : A} {b : B}, ExternalControlOfAssumedImmutableWebParameter m → s.stored o d l → s.critical o d → (∀ i v, m.element.feasible i → m.supplied i = some v → m.admitted i = some v → v ≠ m.element.original → s.accessible o l a b) → s.permitted o l a b = some false → ExternalControlOfCriticalStateData s o
) :=
fun bad stored critical access denied => CWE.WebParameter.to_critical_state bad stored critical access denied

end VulnologyTests.Proofs.ImmutableParameterParents
