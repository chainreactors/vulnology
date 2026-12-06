import Vulnology.Theories.Material
import Vulnology.CWE.ServletTransport
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.WebTransport.Servlet

export ServletDescriptor (Report)

structure Observation where
  occurrence : String
  information : String
  channel : String
  resource : Resource
  deployment : String
  throughConfiguration : Bool
  outcome : Outcome
  payloadEncrypted : Bool
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  validatorRevision : String
  deployment : String
  occurrence : String
  information : String
  channel : String
  resource : Resource
  enterpriseApplication : Option Bool
  observation : Option Observation
  deriving Lean.FromJson

structure Site where
  selection : Selected
  enterpriseApplication : Bool

private def site (r : Report) (source sr rr : String) (a : Review) : Except Error Site := do
  let selected ← r.select source sr rr a.sourceRevision a.reportRevision a.validatorRevision a.deployment a.resource
  return ⟨selected,← CheckedInput.require .unknownDeployment a.enterpriseApplication⟩

def protectedWithoutConfidentiality : SourceInspection.Rule Report Review Error Site where
  inspect := site
  meaning e := e.enterpriseApplication = true ∧ e.selection.protectedPage = true ∧ e.selection.requiresConfidentiality = false
  decideMeaning _ := inferInstance

def transmission : SourceInspection.Rule Report Review Error Exchange where
  inspect r source sr rr a := do
    let selected ← site r source sr rr a
    let o ← CheckedInput.require .missingObservation a.observation
    if a.occurrence.isEmpty || a.information.isEmpty || a.channel.isEmpty || o.occurrence != a.occurrence ||
        o.information != a.information || o.channel != a.channel || o.resource != a.resource || o.deployment != a.deployment then
      throw .differentExchange
    if o.throughConfiguration && !selected.selection.consistent o.outcome then throw .inconsistentDisposition
    return ⟨selected.enterpriseApplication,o.throughConfiguration,o.outcome,o.payloadEncrypted⟩
  meaning := J2EETransmissionWithoutEncryption
  decideMeaning _ := inferInstance

end CWE.WebTransport.Servlet
