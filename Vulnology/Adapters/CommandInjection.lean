import Vulnology.Core.Verify
import Vulnology.CWE.NeutralizationModel

namespace Vulnology.Adapters.CommandInjection

open CWE Vulnology.Core

/-- Typed evidence for a command construction and interpretation occurrence. -/
structure CommandInjectionEvidence where
  inScope : Bool
  received : Bool
  externallyInfluenced : Bool
  constructed : Bool
  containsSpecialElement : Bool
  isOsCommand : Bool
  preservesIntendedMeaning : Bool
  deriving DecidableEq, Repr

def CommandInjectionEvidence.toCommandFlow (e : CommandInjectionEvidence) :
    CommandFlow Unit Unit Unit where
  elements := {
    flow := {
      inScope := fun _ => e.inScope = true
      produced := fun _ _ => True
      interpret := fun _ _ => True
      acceptable := fun _ _ => e.preservesIntendedMeaning = true
    }
    received := fun _ => e.received = true
    externallyInfluenced := fun _ => e.externallyInfluenced = true
    constructed := fun _ => e.constructed = true
    special := fun _ _ => e.containsSpecialElement = true
    intended := fun _ _ => e.preservesIntendedMeaning = true
  }
  language := fun _ => if e.isOsCommand then .operatingSystem else .other "non-os"
  interpretCommand := fun _ _ _ => True

/-- CWE-77: Command Injection. -/
def checkCommandInjection (e : CommandInjectionEvidence) : Bool :=
  e.inScope && e.received && e.externallyInfluenced && e.constructed &&
    e.containsSpecialElement && !e.preservesIntendedMeaning

theorem checkCommandInjection_sound (e : CommandInjectionEvidence) :
    checkCommandInjection e = true ↔ CommandInjection e.toCommandFlow () := by
  cases e with
  | mk inScope recv ext cons spec os pres =>
    cases inScope <;> cases recv <;> cases ext <;> cases cons <;>
      cases spec <;> cases os <;> cases pres <;>
      simp [checkCommandInjection, CommandInjection, InjectionInContext,
        SpecialElementChange, CommandInjectionEvidence.toCommandFlow]

instance : DecidableWeakness CommandInjectionEvidence (fun e => CommandInjection e.toCommandFlow ()) where
  check := checkCommandInjection
  sound := checkCommandInjection_sound

/-- CWE-78: OS Command Injection. -/
def checkOSCommandInjection (e : CommandInjectionEvidence) : Bool :=
  checkCommandInjection e && e.isOsCommand

theorem checkOSCommandInjection_sound (e : CommandInjectionEvidence) :
    checkOSCommandInjection e = true ↔ OSCommandInjection e.toCommandFlow () := by
  cases e with
  | mk inScope recv ext cons spec os pres =>
    cases inScope <;> cases recv <;> cases ext <;> cases cons <;>
      cases spec <;> cases os <;> cases pres <;>
      simp [checkOSCommandInjection, checkCommandInjection, OSCommandInjection,
        CommandInjection, InjectionInContext, SpecialElementChange,
        CommandInjectionEvidence.toCommandFlow]

instance : DecidableWeakness CommandInjectionEvidence (fun e => OSCommandInjection e.toCommandFlow ()) where
  check := checkOSCommandInjection
  sound := checkOSCommandInjection_sound

theorem lift_78_to_77 {e : CommandInjectionEvidence} (h : OSCommandInjection e.toCommandFlow ()) :
    CommandInjection e.toCommandFlow () :=
  osCommandInjection_implies_commandInjection h

theorem lift_77_to_74 {e : CommandInjectionEvidence} (h : CommandInjection e.toCommandFlow ()) :
    DownstreamInjection e.toCommandFlow.elements () :=
  injectionInContext_implies_downstreamInjection h

theorem lift_74_to_138 {e : CommandInjectionEvidence} (h : DownstreamInjection e.toCommandFlow.elements ()) :
    ImproperSpecialElementNeutralization e.toCommandFlow.elements () :=
  h.1

end Vulnology.Adapters.CommandInjection
