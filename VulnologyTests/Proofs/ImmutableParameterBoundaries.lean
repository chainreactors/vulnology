import Vulnology.CWE.ImmutableParameterBoundaries

namespace VulnologyTests.Proofs.ImmutableParameterBoundaries

theorem case_472_accepted_without_change : (
open CWE in open ImmutableParameterExamples in ExternalControlOfAssumedImmutableWebParameter field ∧ ¬ ModificationOfAssumedImmutableData field.element True (fun _ => some false)
) :=
CWE.ImmutableParameterExamples.pinned

theorem case_472_without_critical_storage : (
open CWE in open ImmutableParameterExamples in ExternalControlOfAssumedImmutableWebParameter field ∧ ¬ ExternalControlOfCriticalStateData ordinaryState ()
) :=
CWE.ImmutableParameterExamples.ordinary

theorem case_471_with_controlled_lifetime : (
open CWE in open ImmutableParameterExamples in ModificationOfAssumedImmutableData field.element True field.admitted ∧ ¬ ImproperResourceControl controlled ()
) :=
CWE.ImmutableParameterExamples.independent_control

end VulnologyTests.Proofs.ImmutableParameterBoundaries
