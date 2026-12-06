import Vulnology.CWE.ExternalReference
import Vulnology.CWE.SessionIdentifierModel

namespace CWE.SessionIdentifierBinding

variable {O S I E A T N U : Type}

def reference (m : SessionIdentifierBinding O S I E A T N U) (intended : O → S → Prop) : ControlledReference O N S where
  reference := {
    inScope o := m.inScope o ∧ m.actual o ∧ m.role o = .protectedUse
    supplied o n := m.identifier o = some n
    resolves o n s := m.identifier o = some n ∧ m.resolved o = some s
    uses o n s := m.identifier o = some n ∧ m.resolved o = some s ∧ ∃ i, m.protectedEffect o s i
    intended := intended }
  externallyControlled o n := m.canPresent o (m.actor o) n ∧ ∃ origin link,
    m.actual origin ∧ m.actual link ∧ m.role origin = .preauthentication ∧ m.role link = .association ∧
    m.source link = some origin ∧ m.source o = some origin ∧ m.authority origin = m.authority o ∧
    m.authority link = m.authority o ∧ m.identifier origin = some n ∧
    m.identifier link = some n ∧ m.known origin (m.actor o) n ∧ m.canAssociate link (m.actor o) (m.actor link) n

theorem another_sphere {m : SessionIdentifierBinding O S I E A T N U} {origin link creation use}
    (intended : O → S → Prop)
    (authority : ∀ s i, m.lifecycle.AuthenticatedSession creation s i → intended use s →
      m.lifecycle.authentication.legitimate creation (m.actor use) i)
    (bad : SessionFixation m origin link creation use) :
    ExternallyControlledReferenceToAnotherSphere (m.reference intended) use := by
  obtain ⟨n,s,i,original,assigned,_,supplied,known,associated,present,authenticated,_,wrong,_,resolved,effect⟩ := bad.binding
  exact ⟨n,s,⟨bad.inScope.2,bad.actual.2.2.2,bad.roles.2.2.2⟩,supplied,
    ⟨present,origin,link,bad.actual.1,bad.actual.2.1,bad.roles.1,bad.roles.2.1,bad.associationSource,bad.useSource,
      bad.sameAuthority.1.trans bad.sameAuthority.2.2.symm,
      bad.sameAuthority.2.1.trans bad.sameAuthority.2.2.symm,original,assigned,known,associated⟩,⟨supplied,resolved⟩,
    ⟨supplied,resolved,i,effect⟩,fun allowed => wrong (authority s i authenticated allowed)⟩

/-- A per-user resource sphere limits use of a genuinely authenticated session
to identities legitimately available to the actor at this use. -/
def ownerSphere (m : SessionIdentifierBinding O S I E A T N U) (creation : O) : O → S → Prop :=
  fun use s => ∀ i, m.lifecycle.AuthenticatedSession creation s i →
    m.lifecycle.authentication.legitimate creation (m.actor use) i

theorem authenticated_sphere {m : SessionIdentifierBinding O S I E A T N U} {origin link creation use}
    (bad : SessionFixation m origin link creation use) :
    SessionFixation m origin link creation use ∧
    ExternallyControlledReferenceToAnotherSphere (m.reference (m.ownerSphere creation)) use :=
  ⟨bad,another_sphere _ (fun _ i auth allowed => allowed i auth) bad⟩

theorem broader_sphere {m : SessionIdentifierBinding O S I E A T N U} {origin link creation use}
    (bad : SessionFixation m origin link creation use) : SessionFixation m origin link creation use ∧
      ¬ ExternallyControlledReferenceToAnotherSphere (m.reference (fun _ _ => True)) use :=
  ⟨bad,ControlledReference.contained _ use (fun _ _ _ => trivial)⟩

end CWE.SessionIdentifierBinding
