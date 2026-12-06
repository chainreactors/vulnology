import Vulnology.CWE.SecurityRecordingModel
import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.SecurityRecordingRuntime

namespace CWE.SecurityRecordingRuntime

/-- Finite inspection reads actual persisted cells. Original host requirements
are re-read here; changing a source-owned report or cached policy cannot erase
an obligation. An unavailable required field makes the certificate false. -/
def storedB (entries : List Entry) (information : Nat × Token) : Bool :=
  entries.any (fun entry => entry.key == information.1 && entry.tokens.contains (.event information.1) && entry.tokens.contains information.2)
def aboutB (entry : Entry) (actual : Actual) : Bool :=
  entry.key == actual.key && entry.tokens.contains (.event actual.key)
def eventRecordedB (state : Machine) (actual : Actual) : Bool := state.logs.any (fun entry => aboutB entry actual)

theorem storedB_true (entries information) : storedB entries information = true ↔ stored entries information := by
  simp [storedB,stored,List.any_eq_true,Bool.and_eq_true,and_assoc]
theorem aboutB_true (entry actual) : aboutB entry actual = true ↔ about entry actual := by
  simp [aboutB,about,Bool.and_eq_true]
theorem eventRecordedB_true (state actual) : eventRecordedB state actual = true ↔ ∃ entry ∈ state.logs, about entry actual := by
  simp [eventRecordedB,List.any_eq_true,aboutB_true]

def deliveredB (delivery : SecurityInformationDelivery) (recorded displayed : Bool) : Bool :=
  match delivery with
  | .record => recorded
  | .display => displayed
  | .either => recorded || displayed
  | .both => recorded && displayed

def informationComplete (environment : Environment) (state : Machine) : Bool :=
  state.events.all (fun actual => (environment.importantFields actual.kind).all (fun selected =>
    match expectedField environment actual selected with
    | .error _ => false
    | .ok token => deliveredB (environment.delivery actual.kind)
        (storedB state.logs (actual.key,token)) (storedB state.display (actual.key,token))))

def canonicalComplete (environment : Environment) (state : Machine) : Bool :=
  state.events.all (fun actual => match actual.entity with
    | none => true
    | some entity => match environment.directory entity with
      | none => false
      | some binding => state.logs.all (fun entry => !aboutB entry actual || entry.tokens.contains (.subject binding.canonical)))
def loggingComplete (environment : Environment) (state : Machine) : Bool :=
  state.events.all (fun actual => !environment.securityCritical actual.kind ||
    (eventRecordedB state actual && (environment.requiredDetails actual.kind).all (fun selected =>
      match expectedField environment actual selected with
      | .error _ => false
      | .ok token => storedB state.logs (actual.key,token))))
def certificate (environment : Environment) (state : Machine) : Bool :=
  informationComplete environment state && (canonicalComplete environment state &&
    (loggingComplete environment state && decide ((stream state).length ≤ environment.processingCapacity)))

abbrev Safe (environment : Environment) (state : Machine) : Prop :=
  ¬ OmissionOfSecurityRelevantInformation (informationModel environment state) () ∧
  ¬ ObscuredSecurityInformationByAlternateName (namingModel environment state) () ∧
  ¬ InsufficientLogging (loggingModel environment state) () ∧
  ¬ LoggingOfExcessiveData (handlingModel environment state) ()

theorem delivery_from_event (environment state actual) (present : actual ∈ state.events)
    (token) (important : importantToken environment actual token) :
    (informationModel environment state).requiredDelivery () (actual.key,token) (environment.delivery actual.kind) :=
  ⟨actual,present,rfl,important,rfl⟩

theorem information_complete_excludes_223 (environment state) (complete : informationComplete environment state = true) :
    ¬ OmissionOfSecurityRelevantInformation (informationModel environment state) () := by
  apply sufficient_security_information_excludes_223
  rintro ⟨key,token⟩ delivery _ ⟨actual,present,same,⟨selected,required,computed⟩,approved⟩
  change key = actual.key at same
  subst key
  have each := List.all_eq_true.mp (List.all_eq_true.mp complete actual present) selected required
  simp only [computed] at each
  change DeliveredAsRequired delivery (stored state.logs (actual.key,token)) (stored state.display (actual.key,token))
  cases delivery <;> simpa [approved,deliveredB,DeliveredAsRequired,storedB_true] using each

theorem canonical_complete_excludes_224 (environment state) (complete : canonicalComplete environment state = true) :
    ¬ ObscuredSecurityInformationByAlternateName (namingModel environment state) () := by
  apply canonical_names_exclude_224
  intro entry entity canonical written _ affected _ bound
  rcases affected with ⟨actual,present,affected,related⟩
  have each := List.all_eq_true.mp complete actual present
  change actual.entity = some entity at affected
  simp only [affected] at each
  cases binding : environment.directory entity with
  | none => simp [binding] at each
  | some bindingValue =>
    simp only [binding] at each
    have recorded := List.all_eq_true.mp each entry written
    have connected := (aboutB_true _ _).mpr related
    have named : Token.subject bindingValue.canonical ∈ entry.tokens := by simpa [connected] using recorded
    change (environment.directory entity).map Binding.canonical = some canonical at bound
    have canonicalEq : bindingValue.canonical = canonical := by simpa [binding] using bound
    change Token.subject canonical ∈ entry.tokens
    exact canonicalEq ▸ named

theorem logging_complete_excludes_778 (environment state) (complete : loggingComplete environment state = true) :
    ¬ InsufficientLogging (loggingModel environment state) () := by
  apply complete_security_logging_excludes_778
  intro actual present critical
  have each := List.all_eq_true.mp complete actual present
  change environment.securityCritical actual.kind = true at critical
  simp only [critical,Bool.not_true,Bool.false_or,Bool.and_eq_true] at each
  refine ⟨(eventRecordedB_true _ _).mp each.1,?_⟩
  rintro ⟨key,token⟩ ⟨same,selected,required,computed⟩
  change key = actual.key at same
  subst key
  have detail := List.all_eq_true.mp each.2 selected required
  simp only [computed] at detail
  exact ⟨rfl,(storedB_true _ _).mp detail⟩

theorem certificate_sound (environment state) (checked : certificate environment state = true) : Safe environment state := by
  have all : informationComplete environment state = true ∧ canonicalComplete environment state = true ∧
      loggingComplete environment state = true ∧ (stream state).length ≤ environment.processingCapacity := by
    simpa only [certificate,Bool.and_eq_true,decide_eq_true_eq] using checked
  exact ⟨information_complete_excludes_223 environment state all.1,
    canonical_complete_excludes_224 environment state all.2.1,
    logging_complete_excludes_778 environment state all.2.2.1,
    acceptable_log_amount_excludes_779 all.2.2.2⟩

theorem public_log_content_excludes_532 (environment state)
    (public : ∀ entry ∈ state.logs, ∀ token ∈ entry.tokens, environment.sensitive token = false) :
    ¬ SensitiveInformationInLog (insertionModel environment state) () := by
  rintro ⟨entry,token,⟨_,written,contained,sensitive⟩,_⟩
  have allowed := public entry written token contained
  change environment.sensitive token = true at sensitive
  rw [allowed] at sensitive
  cases sensitive

theorem logging_implies_omission_with_required_detail_alignment (environment state)
    (nonempty : ∀ actual ∈ state.events, environment.securityCritical actual.kind = true → ∃ token, requiredToken environment actual token)
    (alignment : ∀ actual ∈ state.events, environment.securityCritical actual.kind = true →
      ∀ token, requiredToken environment actual token → importantToken environment actual token)
    (noDisplay : state.display = [])
    (missing : InsufficientLogging (loggingModel environment state) ()) :
    OmissionOfSecurityRelevantInformation (informationModel environment state) () := by
  apply insufficient_logging_implies_omission_under_alignment (logging := loggingModel environment state) trivial ?_ ?_ ?_ ?_ ?_ ?_ missing
  · intro actual occurred critical
    obtain ⟨token,required⟩ := nonempty actual occurred critical
    exact ⟨(actual.key,token),rfl,required⟩
  · rintro actual ⟨key,token⟩ occurred critical ⟨same,required⟩
    exact ⟨actual,occurred,same,alignment actual occurred critical token required⟩
  · rintro actual ⟨key,token⟩ occurred critical ⟨same,required⟩
    exact ⟨environment.delivery actual.kind,actual,occurred,same,alignment actual occurred critical token required,rfl⟩
  · rintro actual ⟨key,token⟩ ⟨same,_⟩ present
    change key = actual.key at same
    subst key
    exact ⟨rfl,present⟩
  · rintro actual ⟨key,token⟩ ⟨_,entry,written,keyed,event,_⟩
    exact ⟨entry,written,keyed,event⟩
  · intro actual information _ _ _
    change ¬ stored state.display information
    simp [stored,noDisplay]

theorem run_failed (program available requests state reason) (failed : state.failure = some reason) :
    run (evaluate program) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,evaluate_failed program available request state reason failed] using ih

end CWE.SecurityRecordingRuntime
