import Vulnology.CWE.InitializerInput

namespace CWE

/-- The resource-identifying role belongs to this value at this particular use. -/
def InitializationWithHardCodedNetworkResourceConfigurationData (i : InitializerInput Site Value Symbol)
    (identifiesNetworkResource : Site → Value → Prop) : Prop :=
  i.fixedInCode = true ∧ identifiesNetworkResource i.site i.value

end CWE
