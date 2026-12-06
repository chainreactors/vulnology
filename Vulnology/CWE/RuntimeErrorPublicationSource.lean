import Vulnology.Theories.Material
import Vulnology.Mod.RuntimeErrorPublication
import Vulnology.CWE.JavaErrorTrials
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.DataTransform

namespace CWE.RuntimeErrorPublication.Java

structure Audience where
  mode : String
  handled : Bool
  recipient : String
  available : Option Bool
  authorized : Option Bool
  deriving Lean.FromJson

structure Review extends Selection where
  sensitive : Option Bool
  audience : Option Audience
  directlyControlledByApplication : Option Bool
  deriving Lean.FromJson

private def Mode.applicationOwned : Mode → Bool
  | .servletPage | .jvmHandler => true
  | .servletDetail | .servletMinimal | .jvmDefault => false

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  r.check source sr rr a.toSelection
  let sensitive ← CheckedInput.require .missingClassification a.sensitive
  let (mode,trial) ← r.select a.toSelection
  let audience ← CheckedInput.require .missingAudience a.audience
  if audience.mode != a.selectedMode || audience.handled != a.handled || audience.recipient.isEmpty then throw .differentAudience
  let available ← CheckedInput.require .unknownAvailability audience.available
  let controlled ← CheckedInput.require .missingControl a.directlyControlledByApplication
  if mode.applicationOwned && !controlled then throw .inconsistentControl
  let indicated := !trial.body.isEmpty && mode != .servletMinimal
  return ⟨if mode.isServlet then .servlet else .javaRuntime,trial.escaped.isSome,!trial.body.isEmpty,indicated,
    DataTransform.containsFragment r.marker.toList trial.body.toList,sensitive,available,audience.authorized,!mode.applicationOwned,!controlled⟩

private def rule (b : Boundary) : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning e := finding b e.model () ()
  decideMeaning _ := inferInstance

def servletRule := rule .servlet
def javaRule := rule .javaRuntime

end CWE.RuntimeErrorPublication.Java
