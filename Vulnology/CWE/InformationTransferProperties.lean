import Vulnology.CWE.InformationTransferModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.InformationTransferRuntime

namespace CWE.InformationTransferRuntime

def publicValue (environment : Environment) (information : Nat) : Bool :=
  match environment.sensitivity with
  | none => false
  | some policy => match CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity information policy with
    | .ok false => true
    | .ok true | .error _ => false
def outputsPublic (environment : Environment) (state : Machine) : Bool :=
  state.outputs.all (fun output => output.2.all (publicValue environment))
def readingsPublic (environment : Environment) (state : Machine) : Bool :=
  state.readings.all (fun entry => match entry.2 with
    | .obtained _ _ content => content.all (publicValue environment)
    | .notRequested | .notPublished | .denied => true)
def readingsAuthorized (environment : Environment) (state : Machine) : Bool :=
  state.readings.all (fun entry => match entry.2 with
    | .obtained _ who content => content.all (fun information => authorization environment who information == some true)
    | .notRequested | .notPublished | .denied => true)
def rejectingDeveloperEvidence (state : Machine) : Bool :=
  state.shares.all (fun event => event.developer.all (fun decision => !decision.2))
def deniedShares (environment : Environment) (state : Machine) : Bool :=
  state.shares.all (fun event => accessAuthorization environment event.receiver == some false)
abbrev Safe (environment : Environment) (state : Machine) : Prop :=
  ¬ ImproperRemovalBeforeStorageOrTransfer (removalModel environment state) () ∧
  ¬ ExposureDueToIncompatiblePolicies (policyModel environment state) ()

theorem publicValue_excludes_sensitivity (environment information) {state}
    (public : publicValue environment information = true) : ¬ (contentModel environment state).sensitive information := by
  rintro ⟨policy,known,sensitive⟩
  simp only [publicValue,known,sensitive] at public
  cases public
theorem public_outputs_exclude_sensitive_availability (environment state)
    (public : outputsPublic environment state = true) (snapshot receiver information)
    (present : available environment state snapshot receiver information) :
    ¬ (contentModel environment state).sensitive information := by
  rcases present with ⟨event,content,_,_,_,_,written,contained⟩
  have each := List.all_eq_true.mp (List.all_eq_true.mp public (event.id,content) written) information contained
  exact publicValue_excludes_sensitivity environment information (state := state) each
theorem public_outputs_exclude_212_213 (environment state) (public : outputsPublic environment state = true) :
    Safe environment state := by
  constructor
  · rintro ⟨_,snapshot,information,_,receiver,⟨_,_,_,sensitive⟩,_,_,_,⟨_,present⟩,_⟩
    exact public_outputs_exclude_sensitive_availability environment state public snapshot receiver information present sensitive
  · rintro ⟨snapshot,information,receiver,⟨_,_,_,sensitive⟩,_,_,present⟩
    exact public_outputs_exclude_sensitive_availability environment state public snapshot receiver information present sensitive
theorem public_outputs_exclude_201 (environment state) (public : outputsPublic environment state = true) :
    ¬ SensitiveInformationInSentData (sentModel environment state) () := by
  rintro ⟨artifact,information,_,⟨_,⟨_,_,written⟩,contained,sensitive⟩,_,_⟩
  have each := List.all_eq_true.mp (List.all_eq_true.mp public (artifact.1.id,artifact.2) written) information contained
  exact publicValue_excludes_sensitivity environment information (state := state) each sensitive
theorem no_transfer_shares_exclude_201 (environment state)
    (otherKind : state.shares.all (fun event => event.receiver.target.kind != .transfer) = true) :
    ¬ SensitiveInformationInSentData (sentModel environment state) () := by
  rintro ⟨artifact,_,_,⟨_,⟨verified,transfer,_⟩,_,_⟩,_,_⟩
  have each := List.all_eq_true.mp otherKind artifact.1 verified.1
  rw [transfer] at each
  cases each
def sentAuthorized (environment : Environment) (state : Machine) : Bool :=
  state.shares.all (fun event => state.outputs.all (fun output =>
    if output.1 == event.id then output.2.all (fun information => authorization environment event.receiver.actor information == some true) else true))
theorem authorized_sent_prefixes_exclude_201 (environment state) (authorized : sentAuthorized environment state = true) :
    ¬ SensitiveInformationInSentData (sentModel environment state) () := by
  rintro ⟨artifact,information,receiver,⟨_,⟨verified,_,written⟩,contained,_⟩,⟨same,_⟩,denied⟩
  have each := List.all_eq_true.mp (List.all_eq_true.mp authorized artifact.1 verified.1) (artifact.1.id,artifact.2) written
  simp only [beq_self_eq_true,↓reduceIte] at each
  have allowed : authorization environment artifact.1.receiver.actor information = some true := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp each information contained
  change authorization environment receiver.actor information = some false at denied
  rw [same] at allowed
  rw [allowed] at denied
  contradiction
theorem public_readings_exclude_200 (environment state) (public : readingsPublic environment state = true) :
    ¬ ExposureOfSensitiveInformation (exposureModel environment state) () := by
  rintro ⟨snapshot,information,receiver,⟨_,_,_,sensitive⟩,⟨event,resource,content,_,_,_,obtained,contained⟩,_⟩
  have each := List.all_eq_true.mp public (event.id,.obtained resource receiver.actor content) obtained
  have value := List.all_eq_true.mp each information contained
  exact publicValue_excludes_sensitivity environment information (state := state) value sensitive
theorem authorized_readings_exclude_200 (environment state) (authorized : readingsAuthorized environment state = true) :
    ¬ ExposureOfSensitiveInformation (exposureModel environment state) () := by
  rintro ⟨snapshot,information,receiver,_,⟨event,resource,content,_,_,_,obtained,contained⟩,denied⟩
  have each := List.all_eq_true.mp authorized (event.id,.obtained resource receiver.actor content) obtained
  have allowed : authorization environment receiver.actor information = some true := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp each information contained
  change authorization environment receiver.actor information = some false at denied
  rw [allowed] at denied
  contradiction
theorem rejecting_developer_evidence_excludes_213 (environment state)
    (rejected : rejectingDeveloperEvidence state = true) :
    ¬ ExposureDueToIncompatiblePolicies (policyModel environment state) () := by
  rintro ⟨_,information,_,_,⟨event,verified,_,_,intended⟩,_,_⟩
  have each := List.all_eq_true.mp (List.all_eq_true.mp rejected event verified.1) (information,true) intended
  cases each
theorem denied_shares_exclude_availability (environment state) (denied : deniedShares environment state = true)
    (snapshot receiver information) : ¬ available environment state snapshot receiver information := by
  rintro ⟨event,_,verified,_,same,allowed,_⟩
  have refused : accessAuthorization environment event.receiver = some false := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp denied event verified.1
  rw [same,allowed] at refused
  contradiction
theorem denied_shares_exclude_212_213 (environment state) (denied : deniedShares environment state = true) : Safe environment state := by
  constructor
  · rintro ⟨_,snapshot,information,_,receiver,_,_,_,_,⟨_,present⟩,_⟩
    exact denied_shares_exclude_availability environment state denied snapshot receiver information present
  · rintro ⟨snapshot,information,receiver,_,_,_,present⟩
    exact denied_shares_exclude_availability environment state denied snapshot receiver information present
theorem run_failed (program available requests state reason) (failed : state.failure = some reason) :
    run (evaluate program) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,evaluate_failed program available request state reason failed] using ih

end CWE.InformationTransferRuntime
