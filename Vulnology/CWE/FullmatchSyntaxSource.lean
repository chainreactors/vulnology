import Vulnology.Theories.Material
import Vulnology.CWE.SyntaxObservation
import Vulnology.CWE.PythonFullmatchObservation
import Vulnology.Theories.CheckedAssessment

namespace CWE.FullmatchSyntax

/-- One production with literal terminal alternatives, approved independently
of the regex source and bound to the function whose return value checks syntax. -/
structure Grammar where
  sourceRevision : String
  entry : String
  required : Bool
  terminals : List String
  deriving Lean.FromJson

inductive Error where
  | replay (reason : PythonFullmatch.Error)
  | missingGrammar | differentSource | differentEntry
  deriving DecidableEq

structure Evidence where
  replay : PythonFullmatch.Evidence
  grammar : Grammar

def Evidence.tree (e : Evidence) : Option String :=
  if e.grammar.terminals.contains e.replay.input then some e.replay.input else none

def Evidence.validation (e : Evidence) :=
  SyntaxValidation.observed e.tree e.grammar.required (some e.replay.matched)

def Evidence.incorrect (e : Evidence) := e.grammar.required && e.replay.matched != e.tree.isSome

theorem Evidence.correct (e : Evidence) :
    e.incorrect = true ↔ ImproperSyntaxValidation e.validation () := by
  rw [validation, SyntaxValidation.observation_iff]
  simp [incorrect]

def inspect (r : PythonFullmatch.Report) (source sr rr : String) (approval : Option PythonFullmatch.Approval)
    (grammar : Option Grammar) : Except Error Evidence := do
  let receipt ← (PythonFullmatch.inspect r source sr rr approval).mapError Error.replay
  let g ← CheckedInput.require .missingGrammar grammar
  if g.sourceRevision != sr then throw .differentSource
  if g.entry != r.entry then throw .differentEntry
  return ⟨receipt, g⟩

def assess (r source sr rr a grammar) := (inspect r source sr rr a grammar).map Evidence.incorrect

theorem positive_iff (r source sr rr a g) : assess r source sr rr a g = .ok true ↔
    ∃ e, inspect r source sr rr a g = .ok e ∧ ImproperSyntaxValidation e.validation () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r source sr rr a g) : assess r source sr rr a g = .ok false ↔
    ∃ e, inspect r source sr rr a g = .ok e ∧ ¬ ImproperSyntaxValidation e.validation () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r source sr rr a g reason) : assess r source sr rr a g = .error reason ↔
    inspect r source sr rr a g = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.FullmatchSyntax
