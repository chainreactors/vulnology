import Vulnology.CWE.ParserModelCoverage

namespace CWE.ParserModelAssessment

open ParserDifferentialInput ParserDifferentialRuntime ParserModelCoverage

inductive Failure where
  | unknownTopology
  | sourceUnavailable (reason : ParserDifferentialInput.Failure)
  | unboundTopology
  deriving DecidableEq

def assessKnown (program : Program) (topology : Topology) (known : Known) : Except Failure Bool :=
  if Bound topology known then .ok (decide (Incomplete program topology known)) else .error .unboundTopology

/-- The complete source binding must establish both program identity and the
admitted metadata. This is an assessment of model coverage over all inputs,
not of the particular observation's agreement flag or successful action. -/
def assess (topology : Option Topology) (program : Program) (result : Result) : Except Failure Bool := do
  let topology ← CheckedInput.require .unknownTopology topology
  match result with
  | .unavailable reason _ => throw (.sourceUnavailable reason)
  | .completed known _ => assessKnown program topology known

def execute (occurrence : Nat) (topology : Option Topology) (program : Program) (result : Result)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence (assess topology program result) history

theorem positive_assessment_iff (program topology known) :
    assessKnown program topology known = .ok true ↔
      IncompleteEndpointModel (model program topology known) () := by
  rw [incomplete_iff]
  by_cases bound : Bound topology known
  · simp [assessKnown, bound]
  · simp [assessKnown, bound, Incomplete]

theorem negative_assessment_requires_bound_model (program topology known) :
    assessKnown program topology known = .ok false ↔
      Bound topology known ∧ ¬ IncompleteEndpointModel (model program topology known) () := by
  rw [incomplete_iff]
  by_cases bound : Bound topology known
  · simp [assessKnown, bound]
  · simp [assessKnown, bound]

theorem positive_result_assessment_iff (topology program result) :
    assess (some topology) program result = .ok true ↔
      ∃ known observation, result = .completed known observation ∧
        IncompleteEndpointModel (model program topology known) () := by
  cases result <;>
    simp [assess, CheckedInput.require, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      positive_assessment_iff]

theorem negative_result_assessment_iff (topology program result) :
    assess (some topology) program result = .ok false ↔
      ∃ known observation, result = .completed known observation ∧
        Bound topology known ∧ ¬ IncompleteEndpointModel (model program topology known) () := by
  cases result <;>
    simp [assess, CheckedInput.require, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      negative_assessment_requires_bound_model]

theorem all_assessments_preserve_history (occurrence topology program result history) :
    (execute occurrence topology program result history).2 =
      history ++ [⟨occurrence, assess topology program result⟩] := rfl

end CWE.ParserModelAssessment
