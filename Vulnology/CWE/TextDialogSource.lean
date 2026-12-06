import Vulnology.Theories.Material
import Vulnology.CWE.UserIntervention
import Vulnology.CWE.TextDialogObservation
import Vulnology.Theories.CheckedAssessment

namespace CWE.TextDialog

structure ConsentPolicy where
  owner : String
  keyboardUser : String
  presetOwner : String
  proxies : List String
  operation : String
  emittedLine : String
  question : String
  otherMessages : List String
  questionAction : String
  presetAction : String
  critical : Bool
  requiresHuman : Bool
  deriving Lean.FromJson

structure NoticePolicy where
  warning : String
  otherMessages : List String
  dangerousOrSensitive : Bool
  requiresPause : Bool
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  entry : String
  consent : Option ConsentPolicy
  notice : Option NoticePolicy
  deriving Lean.FromJson

inductive Rule where | consultation | warning
inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentReport | differentEntry
  | invalidProgram | unknownEntry | duplicateEntry | incompleteInput | invalidPreset | inconsistentTrace
  | inconsistentStream | missingPolicy | invalidPolicy | unreviewedMessage | unreviewedOutput | repeatedOutput | repeatedWarning
  deriving DecidableEq

private def ruleError : ObservationError → Error
  | .wrongFormat => .wrongFormat
  | .missingInterpreter => .missingInterpreter
  | .differentSource => .differentSource
  | .differentReport => .differentReport
  | .differentEntry => .differentEntry
  | .invalidProgram => .invalidProgram
  | .unknownEntry => .unknownEntry
  | .duplicateEntry => .duplicateEntry
  | .incompleteInput => .incompleteInput
  | .invalidPreset => .invalidPreset
  | .inconsistentTrace => .inconsistentTrace
  | .inconsistentStream => .inconsistentStream

private def checkMessages (message : String) (others : List String) (events : List Step) : Except Error Unit := do
  if message.isEmpty || others.contains message || !others.Nodup then throw .invalidPolicy
  let reviewed := (message :: others).map (· ++ "\n")
  if events.any (fun s => s.1 == "screen" && !reviewed.contains s.2) then throw .unreviewedMessage

private def ConsentPolicy.observe (p : ConsentPolicy) (events : List Step) :
    Except Error (HumanAuthorization String String) := do
  if !([p.owner, p.keyboardUser, p.presetOwner, p.operation, p.emittedLine, p.question, p.questionAction,
      p.presetAction] ++ p.proxies).all (fun x => !x.isEmpty) then throw .invalidPolicy
  checkMessages p.question p.otherMessages events
  if events.any (fun s => s.1 == "output" && s.2 != p.emittedLine ++ "\n") then throw .unreviewedOutput
  let occurrences := events.zipIdx.filterMap fun (s, i) =>
    if s == ("output", p.emittedLine ++ "\n") then some i else none
  let step ← match occurrences with
    | [] => pure none
    | [i] => pure (some i)
    | _ => throw .repeatedOutput
  let decisions := events.zipIdx.filterMap fun (s, i) =>
    if s.1 == "preset" then some (UserDecision.mk p.presetOwner p.presetAction i (s.2 == "allow"))
    else if s == ("screen", p.question ++ "\n") then
      match events[i + 1]? with
      | some ("reply", "yes\n") => some ⟨p.keyboardUser, p.questionAction, i + 1, true⟩
      | some ("reply", "no\n") => some ⟨p.keyboardUser, p.questionAction, i + 1, false⟩
      | _ => none
    else none
  return ⟨p.owner, p.proxies, p.operation, p.critical, p.requiresHuman, step, decisions⟩

/-- For this adapter the independently reviewed attention criterion is whether
the text stream must pause for input immediately after displaying the warning. -/
private def NoticePolicy.observe (p : NoticePolicy) (events : List Step) :
    Except Error (OperationWarning Bool) := do
  checkMessages p.warning p.otherMessages events
  let occurrences := events.zipIdx.filterMap fun (s, i) =>
    if s == ("screen", p.warning ++ "\n") then some i else none
  let presentation ← match occurrences with
    | [] => pure none
    | [i] => pure (some ((events[i+1]?).any fun s => s.1 == "reply"))
    | _ => throw .repeatedWarning
  return ⟨p.dangerousOrSensitive, presentation, fun paused => !p.requiresPause || paused⟩

inductive Evidence where
  | consultation (e : HumanAuthorization String String)
  | warning (e : OperationWarning Bool)

def Evidence.meaning : Evidence → Prop
  | .consultation e => MissingUserInteraction e
  | .warning e => InsufficientUIWarning e

instance (e : Evidence) : Decidable e.meaning := by cases e <;> unfold Evidence.meaning <;> infer_instance

def inspect (q : Rule) (r : Report) (source sr rr : String) (a : Option Approval) : Except Error Evidence := do
  r.checkHeader.mapError ruleError
  let p ← CheckedInput.require .missingApproval a
  (r.checkInvocation source sr rr p.sourceRevision p.reportRevision p.entry).mapError ruleError
  match q with
  | .consultation => return .consultation (← (← CheckedInput.require .missingPolicy p.consent).observe r.events)
  | .warning => return .warning (← (← CheckedInput.require .missingPolicy p.notice).observe r.events)

def assess (q r source sr rr a) := (inspect q r source sr rr a).map (fun e => decide e.meaning)

theorem positive_iff (q r source sr rr a) : assess q r source sr rr a = .ok true ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (q r source sr rr a) : assess q r source sr rr a = .ok false ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (q r source sr rr a reason) : assess q r source sr rr a = .error reason ↔
    inspect q r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.TextDialog
