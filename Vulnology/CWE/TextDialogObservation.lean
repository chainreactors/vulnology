import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

namespace CWE.TextDialog

abbrev Step := String × String
abbrev Entry := String × List Step

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  program : List Entry
  entry : String
  replies : List String
  preset : String
  events : List Step
  screen : String
  output : String
  deriving Lean.FromJson

inductive ObservationError where
  | wrongFormat | missingInterpreter | differentSource | differentReport | differentEntry
  | invalidProgram | unknownEntry | duplicateEntry | incompleteInput | invalidPreset | inconsistentTrace | inconsistentStream
  deriving DecidableEq

private def plain (text : String) : Bool :=
  text.length ≤ 120 && text.toList.all (fun c => ' ' ≤ c && c ≤ '~' && c != '"' && c != '\\')

private def renderStep (s : Step) : Except ObservationError String := do
  let (op, text) := s
  if !plain text then throw .invalidProgram
  match op with
  | "screen" | "output" => return "    " ++ op ++ ".write(\"" ++ text ++ "\\n\")\n"
  | "reply" => return "    if keyboard.readline() != \"" ++ text ++ "\\n\":\n        return\n"
  | "preset" =>
    if !text.isEmpty then throw .invalidProgram
    return "    if not preset():\n        return\n"
  | _ => throw .invalidProgram

private def render (entry : Entry) : Except ObservationError String := do
  let (name, steps) := entry
  if name.isEmpty || name.length > 24 || !name.toList.all (fun c => 'a' ≤ c && c ≤ 'z') ||
      steps.isEmpty || steps.length > 16 then throw .invalidProgram
  return "def " ++ name ++ "(screen, keyboard, preset, output):\n" ++ String.join (← steps.mapM renderStep)

private def replaySteps (preset : String) : List Step → List String → Except ObservationError (List Step)
  | [], _ => pure []
  | (op, text) :: rest, replies => do
    match op with
    | "screen" | "output" => return (op, text ++ "\n") :: (← replaySteps preset rest replies)
    | "reply" =>
      let value :: remaining := replies | throw .incompleteInput
      let tail ← if value == text then replaySteps preset rest remaining else pure []
      return (op, value ++ "\n") :: tail
    | "preset" =>
      let tail ← if preset == "allow" then replaySteps preset rest replies else pure []
      return (op, preset) :: tail
    | _ => throw .invalidProgram

private def Report.validate (r : Report) (source : String) : Except ObservationError Unit := do
  if r.program.isEmpty || r.program.length > 12 || !(r.program.map Prod.fst).Nodup then throw .invalidProgram
  if String.intercalate "\n" (← r.program.mapM render) != source then throw .invalidProgram
  let steps ← CheckedInput.lookupUnique .unknownEntry .duplicateEntry r.entry r.program
  if r.preset != "allow" && r.preset != "deny" then throw .invalidPreset
  if r.replies.length > 16 || !r.replies.all plain then throw .incompleteInput
  if (← replaySteps r.preset steps r.replies) != r.events then throw .inconsistentTrace
  let stream := fun name => String.join ((r.events.filter fun e => e.1 == name).map Prod.snd)
  if stream "screen" != r.screen || stream "output" != r.output then throw .inconsistentStream

def Report.checkHeader (r : Report) : Except ObservationError Unit := do
  if r.format != "witness-python-text-dialog/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter

def Report.checkInvocation (r : Report) (source sr rr reviewedSource reviewedReport entry : String) :
    Except ObservationError Unit := do
  if r.source_sha256 != sr || reviewedSource != sr then throw .differentSource
  if reviewedReport != rr then throw .differentReport
  if entry != r.entry then throw .differentEntry
  r.validate source

end CWE.TextDialog
