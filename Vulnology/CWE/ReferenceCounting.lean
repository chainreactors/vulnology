import Vulnology.CWE.ResourceLifetime

namespace CWE

/-- Accounting boundaries are actual completed reference-affecting operations,
including ones that omit a required counter change. Resource values identify
lifetime instances, not reused addresses. `manages` establishes the real role
of this counter; arithmetic syntax alone cannot establish it.

The independent update contract may depend on the event and original count.
It can describe ordinary strong references, weak references, batched changes
or approved sentinel schemes without assuming every event changes by one. -/
structure ReferenceCounting (State Event Resource : Type) where
  protocol : ResourceProtocol State Event Resource
  initial : State
  manages : State → Resource → Prop
  accountsFor : State → Event → State → Resource → Prop
  count : State → Resource → Int
  approved : Resource → Event → Int → Int → Prop

variable {State Event Resource : Type}

/-- A local violation retains the same lifetime, event and before/after values.
Reachability and actual execution are supplied separately by the caller. -/
def ReferenceCounting.IncorrectAt (m : ReferenceCounting State Event Resource)
    (before : State) (event : Event) (after : State) (resource : Resource) : Prop :=
  m.manages before resource ∧ m.accountsFor before event after resource ∧
    m.protocol.inScope after resource ∧
    ¬ m.approved resource event (m.count before resource) (m.count after resource)

/-- Ordinary exact accounting is one policy, not a restriction on all reference
count implementations. The delta comes from independent reference ownership
accounting, not from the implemented arithmetic expression. -/
def ReferenceCounting.ExactAdjustment (delta before after : Int) : Prop :=
  after = before + delta

theorem ReferenceCounting.unchangedCount_requires_zero_adjustment (delta count : Int) :
    ExactAdjustment delta count count ↔ delta = 0 := by
  unfold ExactAdjustment
  omega

end CWE
