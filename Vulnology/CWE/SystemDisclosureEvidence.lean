import Vulnology.CWE.SystemInformation

namespace CWE.SystemInformation

def DifferentAccess (policy : SystemInformation O I Actor System Level)
    (site : O) (system : System) (actor : Actor) : Prop :=
  ∃ recipient product, policy.accessLevel site system actor = some recipient ∧
    policy.accessLevel site system (policy.product site) = some product ∧ recipient ≠ product

theorem of_observed_field {m : InformationExposure O A I Actor} {policy : SystemInformation O I Actor System Level}
    {o artifact info actor system} (content : m.content.SensitiveAt o artifact info)
    (available : m.obtainable o artifact actor info) (denied : m.authorization actor info = some false)
    (data : policy.systemData o info system) (levels : policy.DifferentAccess o system actor) :
    ExposureOfSensitiveSystemInformation m policy o := by
  obtain ⟨recipient, product, knownRecipient, knownProduct, different⟩ := levels
  exact ⟨artifact, info, actor, content, available, denied, system, recipient, product,
    data, knownRecipient, knownProduct, different⟩

end CWE.SystemInformation
