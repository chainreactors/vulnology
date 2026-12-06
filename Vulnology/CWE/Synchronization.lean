import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem

/-! Shared-resource synchronization has an independent execution contract.
RequiresExclusive and requiresCoordination are approved resource obligations;
ordinary sharing alone does not create either obligation. Possible schedules
belong to one fixed program, resource environment and participant set. -/
namespace CWE

structure SynchronizationProtocol (Machine Event Resource Actor : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Resource → Prop
  shared : Resource → Prop
  requiresExclusive : Resource → Prop
  requiresCoordination : Resource → Prop
  overlaps : Machine → Resource → Actor → Actor → Prop
  used : Machine → Resource → Actor → Prop
  attempted : Machine → Resource → Actor → Prop
  coordinated : Machine → Resource → Prop

variable {Machine Event Resource Actor : Type}

abbrev SynchronizationProtocol.Exclusive (p : SynchronizationProtocol Machine Event Resource Actor)
    (state : Machine) (resource : Resource) : Prop :=
  ∀ first second, p.overlaps state resource first second → first = second

abbrev SynchronizationProtocol.Safe (p : SynchronizationProtocol Machine Event Resource Actor)
    (state : Machine) : Prop :=
  ∀ resource, p.inScope resource → p.shared resource → p.requiresExclusive resource → p.Exclusive state resource

abbrev SynchronizationProtocol.AllSchedulesCoordinated
    (p : SynchronizationProtocol Machine Event Resource Actor) (initial : Machine) (resource : Resource) : Prop :=
  ∀ events final, TransitionSystem.Runs p.step initial events final → p.coordinated final resource

/-- Lock correctness includes acquisition, ownership, resource coverage,
critical interval and release completion. It is independent of overlap alone. -/
structure LockingDiscipline (Machine Event Lock Actor : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Lock → Prop
  involved : Machine → Lock → Actor → Prop
  controlled : Machine → Lock → Actor → Prop
  unexpected : Machine → Lock → Actor → Prop

end CWE
