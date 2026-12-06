import Vulnology.CWE.ErrorMessageProvenanceModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.ErrorMessageProvenanceRuntime

namespace CWE.ErrorMessageProvenanceRuntime

def publicValue (environment : Environment) (value : Nat) : Bool :=
  match environment.sensitivity with
  | none => false
  | some policy => match CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity value policy with
    | .ok false => true
    | .ok true | .error _ => false

def messagesPublic (environment : Environment) (state : Machine) : Bool :=
  (messages state).all (fun message => message.artifact.content.all (publicValue environment))
def readingsPublic (environment : Environment) (state : Machine) : Bool :=
  state.readings.all (fun entry => match entry.2 with
    | .obtained _ _ content => content.all (publicValue environment)
    | .notRequested | .notPublished | .denied => true)
abbrev Safe (environment : Environment) (state : Machine) : Prop :=
  ¬ SelfGeneratedSensitiveError (provenanceModel environment state) () ∧
  ¬ ExternallyGeneratedSensitiveError (provenanceModel environment state) ()

theorem publicValue_excludes_sensitivity (environment value) (public : publicValue environment value = true) :
    ¬ (contentModel environment state).sensitive value := by
  rintro ⟨policy,known,sensitive⟩
  simp only [publicValue,known,sensitive] at public
  cases public

theorem public_messages_exclude_sensitive_content (environment state) (public : messagesPublic environment state = true) :
    ∀ message value, ¬ (contentModel environment state).SensitiveAt () message value := by
  rintro message value ⟨_,produced,contained,sensitive⟩
  have each := List.all_eq_true.mp (List.all_eq_true.mp public message produced) value contained
  exact publicValue_excludes_sensitivity environment value each sensitive

theorem public_messages_exclude_209_210_211 (environment state) (public : messagesPublic environment state = true) :
    ¬ SensitiveErrorMessage (insertionModel environment state) () ∧ Safe environment state := by
  have noContent := public_messages_exclude_sensitive_content environment state public
  exact ⟨(noSensitiveContent_excludes_insertions noContent).1,no_sensitive_messages_excludes_210_211 noContent⟩

theorem public_readings_exclude_200 (environment state) (public : readingsPublic environment state = true) :
    ¬ ExposureOfSensitiveInformation (exposureModel environment state) () := by
  rintro ⟨message,value,actor,⟨_,_,_,sensitive⟩,⟨resource,content,obtained,contained⟩,_⟩
  have each := List.all_eq_true.mp public (message.id,.obtained resource actor content) obtained
  have safe := List.all_eq_true.mp each value contained
  exact publicValue_excludes_sensitivity environment value safe sensitive

theorem run_failed (program available requests state reason) (failed : state.failure = some reason) : run (evaluate program) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,evaluate_failed program available request state reason failed] using ih

end CWE.ErrorMessageProvenanceRuntime
