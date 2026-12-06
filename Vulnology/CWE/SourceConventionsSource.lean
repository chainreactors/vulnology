import Vulnology.Theories.Material
import Vulnology.Mod.SourceConventions
import Vulnology.Theories.SourcePhysicalLines
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.SourceConventionsText

namespace CWE.Conventions.Text.Source

structure RuleInput where
  id : String
  check : String
  lines : Option (List String)
  deriving Lean.FromJson

structure Policy where
  format : String
  scope : String
  rules : List RuleInput
  deriving Lean.FromJson

inductive PolicyError where
  | wrongFormat (format : String)
  | missingScope
  | scopeMismatch (expected observed : String)
  | noRules
  | duplicateRule (id : String)
  | invalidRule (id check : String)
  | missingRule (id : String)
  deriving DecidableEq

private def headerLine (s : String) : Bool :=
  s.toList.all fun c => c != '\n' && c != '\r' && c != '\u2028' && c != '\u2029'

def RuleInput.requirement (input : RuleInput) : Except PolicyError Requirement := do
  if input.id.isEmpty then throw (.invalidRule input.id input.check)
  match input.check, input.lines with
  | "spaces-only-indentation", none => pure (.indentation ' ')
  | "tabs-only-indentation", none => pure (.indentation '\t')
  | "no-trailing-space", none => pure .noTrailingSpace
  | "standard-prologue", some text =>
      let lines := text.map String.toList
      if text.all headerLine && lines.any (fun line => line.any (fun c => !horizontalSpace c)) then
        pure (.standardPrologue lines)
      else throw (.invalidRule input.id input.check)
  | _, _ => throw (.invalidRule input.id input.check)

def Policy.assess (policy : Policy) (file : File) : Except PolicyError (Assessment File Nat Text.Error) := do
  if policy.format != "witness-source-conventions-policy/1" then throw (.wrongFormat policy.format)
  if policy.scope.isEmpty then throw .missingScope
  if policy.scope != file.scope then throw (.scopeMismatch policy.scope file.scope)
  if policy.rules.isEmpty then throw .noRules
  let approved ← policy.rules.foldlM (fun prior row => do
    if prior.any (fun rule : Rule File Nat Text.Error => rule.id == row.id) then throw (.duplicateRule row.id)
    let requirement ← row.requirement
    return requirement.rule row.id policy.scope :: prior) []
  return ⟨file, .sourceCode, approved.reverse⟩

def assessmentCheck (assessment : Assessment File Nat Text.Error) (id : String) :
    Except PolicyError (Except (CheckError Text.Error) (List Nat)) := do
  let rule ← CheckedInput.require (.missingRule id) (assessment.approved.find? (·.id == id))
  return rule.check assessment.artifact

def check (policy : Policy) (file : File) (id : String) :
    Except PolicyError (Except (CheckError Text.Error) (List Nat)) := do
  assessmentCheck (← policy.assess file) id

end CWE.Conventions.Text.Source
