import Vulnology.Theories.Material
import Vulnology.CWE.UiInterpretation
import Vulnology.CWE.TextDialogSource
import Vulnology.Theories.SourceInspectionRule

namespace CWE.UIInterpretation.Source

open TextDialog (Report Step)

structure Candidate where
  label : String
  meaning : String
  readers : List String
  deriving Lean.FromJson

structure Message where
  line : String
  /-- The approved meanings about which this message asks the user. -/
  asks : List String
  /-- The exact reply may name a meaning or merely acknowledge the message. -/
  answers : List (String × Option String)
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  entry : String
  token : String
  candidates : Option (List Candidate)
  messages : Option (List Message)
  notice : Option TextDialog.NoticePolicy
  deriving Lean.FromJson

inductive Error where
  | observation (cause : TextDialog.ObservationError) | notice (cause : TextDialog.Error)
  | noCandidates | invalidCandidates | differentCandidates | differentInput | noMessages
  | invalidMessages | unknownMessage | unknownAnswer | invalidSequence | conflictingChoice | unknownSelection
  | differentEvidence
  deriving DecidableEq

private def checkedCandidates (a : Review) : Except Error (List Candidate) := do
  let entries ← CheckedInput.require .noCandidates a.candidates
  if entries.isEmpty || !(entries.map (·.meaning)).Nodup || entries.any (fun c =>
      c.label.isEmpty || c.meaning.isEmpty || !c.readers.Nodup || c.readers.any String.isEmpty ||
      c.label.toList.contains '|' || c.meaning.toList.contains '|') then throw .invalidCandidates
  return entries

private def checkedMessages (a : Review) (meanings : List String) : Except Error (List Message) := do
  let messages ← CheckedInput.require .noMessages a.messages
  if !(messages.map (·.line)).Nodup || messages.any (fun m =>
      m.line.isEmpty || !m.asks.Nodup || !m.asks.all meanings.contains || !(m.answers.map Prod.fst).Nodup ||
      !m.answers.all fun ans => ans.2.all meanings.contains) then throw .invalidMessages
  return messages

structure Resolution where
  output : Option String := none
  named : Option String := none
  addressed : List String := []
  message : Option Message := none

private def observe (messages : List Message) (meanings : List String) (s : Resolution)
    (step : Step) : Except Error Resolution := do
  let (event,line) := step
  match event with
  | "screen" =>
    let some m := messages.find? (fun item => line == item.line ++ "\n") | throw .unknownMessage
    return {s with message := some m}
  | "reply" =>
    let m ← CheckedInput.require .unknownAnswer s.message
    let some answer := m.answers.find? (fun p => line == p.1 ++ "\n") | throw .unknownAnswer
    if s.output.isSome then return {s with message := none}
    if s.named.isSome && answer.2.isSome then throw .conflictingChoice
    return {s with message := none, named := answer.2.orElse (fun _ => s.named), addressed := s.addressed ++ m.asks}
  | "output" =>
    if s.output.isSome then throw .invalidSequence
    let some chosen := meanings.find? (fun id => line == id ++ "\n") | throw .unknownSelection
    if s.named.any (· != chosen) then throw .conflictingChoice
    return {s with output := some chosen, message := none}
  | _ => throw .invalidSequence

def selection : SourceInspection.Rule Report Review Error Assessment where
  inspect r src sr rr a := do
    r.checkHeader.mapError Error.observation
    (r.checkInvocation src sr rr a.sourceRevision a.reportRevision a.entry).mapError Error.observation
    let inventory ← checkedCandidates a
    let (menu,rest) := r.events.span (fun step => step.1 == "screen")
    if menu != inventory.map (fun c => ("screen",c.label ++ " | " ++ c.meaning ++ "\n")) then throw .differentCandidates
    let first :: events := rest | throw .differentInput
    if a.token.isEmpty || first != ("reply",a.token ++ "\n") then throw .differentInput
    let candidates := inventory.filter (fun c => c.label == a.token)
    let meanings := candidates.map (·.meaning)
    let messages ← checkedMessages a (inventory.map (·.meaning))
    let trace ← events.foldlM (observe messages meanings) {}
    let comparisons := candidates.flatMap fun x => candidates.filterMap fun y =>
      if x.readers.all y.readers.contains then some (x.meaning,y.meaning) else none
    let resolver := if trace.named.isSome then Resolver.user else Resolver.product
    return ⟨meanings, comparisons, trace.output.map (resolver,·), trace.addressed⟩
  meaning e := MultipleInterpretationsOfUIInput e.model ()
  decideMeaning _ := inferInstance

def userSelection : SourceInspection.Rule Report Review Error Assessment :=
  {selection with
    meaning := fun e => e.selection.map Prod.fst = some .user
    decideMeaning := fun _ => inferInstance}

/-- Evaluate the independently supplied attention criterion with the existing
CWE-357 rule on the same full source, input, release and IO receipt. -/
def warning : SourceInspection.Rule Report Review Error (OperationWarning Bool) where
  inspect r src sr rr a := do
    let w ← (TextDialog.inspect .warning r src sr rr
      (some ⟨a.sourceRevision,a.reportRevision,a.entry,none,a.notice⟩)).mapError Error.notice
    let .warning result := w | throw .differentEvidence
    return result
  meaning := InsufficientUIWarning
  decideMeaning _ := inferInstance

end CWE.UIInterpretation.Source
