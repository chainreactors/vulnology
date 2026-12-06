import Vulnology.CWE.WebThreadManagement
import Vulnology.CWE.CWE695LowLevelFunctionality

namespace CWE.WebThreads

variable {S L T : Type} [DecidableEq S] [DecidableEq T]
variable {call : Invocation S L T} {spec : CodeUseSpecification.Model S L T}

theorem prohibited_use (direct : J2EEDirectUseOfThreads call) (entered : call.use ∈ spec.uses)
    (required : spec.required call.use) (prohibited : spec.policy.decision call.use = .ok .prohibited) :
    UseOfLowLevelFunctionality spec call.directAt :=
  ⟨call.use, entered, required, ⟨rfl, direct.2⟩, prohibited⟩

theorem permitted_use (allowed : spec.policy.decision call.use = .ok .permitted) :
    ¬ UseOfLowLevelFunctionality spec call.directAt := by
  rintro ⟨use, _, _, ⟨same, _⟩, prohibited⟩
  rw [same, allowed] at prohibited
  cases prohibited

end CWE.WebThreads
