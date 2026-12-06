import Vulnology.CWE.ParserInputInterpretation

namespace CWE.ParserInputAssessment

open ParserDifferentialInput ParserDifferentialRuntime ParserInputInterpretation

inductive Failure where
  | unknownSpecification
  | sourceUnavailable (reason : ParserDifferentialInput.Failure)
  | noParse (reason : Option ParserDifferentialInput.Failure)
  | invalidReceipts
  | missingComponent
  | ambiguousComponent
  | unboundSpecification
  deriving DecidableEq

def assessReceipt (receipt : Receipt) (specification : Specification) : Except Failure Bool :=
  if Bound specification receipt then
    .ok (decide (project specification.field receipt.parsed ≠
      project specification.field (parse specification.algorithm receipt.input)))
  else .error .unboundSpecification

def observedReceipt (component : Key) (result : Result) : Except Failure Receipt := do
  match result with
  | .unavailable reason _ => throw (.sourceUnavailable reason)
  | .completed known observation =>
    let pair ← CheckedInput.require (.noParse observation.failure) observation.actual
    if pair ≠ receipts known then throw .invalidReceipts
    CheckedInput.lookupUnique .missingComponent .ambiguousComponent component
      [(pair.1.component, pair.1), (pair.2.component, pair.2)]

/-- Assess only a complete source result and the independently supplied policy.
Unknown specifications, unavailable source results, absent/forged receipts and
ambiguous metadata remain errors. None of these is returned as `ok false`. -/
def assess (specification : Option Specification) (result : Result) : Except Failure Bool := do
  let specification ← CheckedInput.require .unknownSpecification specification
  let receipt ← observedReceipt specification.component result
  assessReceipt receipt specification

/-- The shared audit stores the classification or exact error kind, without
copying input values or policy contents into the audit summary. -/
def execute (occurrence : Nat) (specification : Option Specification) (result : Result)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence (assess specification result) history

theorem receipt_assessment_iff (receipt specification) :
    assessReceipt receipt specification = .ok true ↔
      MisinterpretationOfInput (model receipt specification) () := by
  rw [misinterpretation_iff]
  by_cases bound : Bound specification receipt
  · simp [assessReceipt, bound, Mismatch]
  · simp [assessReceipt, bound, Mismatch]

theorem negative_receipt_assessment_requires_bound_agreement (receipt specification) :
    assessReceipt receipt specification = .ok false ↔
      Bound specification receipt ∧ project specification.field receipt.parsed =
        project specification.field (parse specification.algorithm receipt.input) := by
  by_cases bound : Bound specification receipt
  · simp [assessReceipt, bound]
  · simp [assessReceipt, bound]

theorem positive_assessment_iff (specification result) :
    assess (some specification) result = .ok true ↔
      ∃ receipt, observedReceipt specification.component result = .ok receipt ∧
        MisinterpretationOfInput (model receipt specification) () := by
  cases selected : observedReceipt specification.component result with
  | error reason => simp [assess, CheckedInput.require, selected, bind, Except.bind]
  | ok receipt =>
    simp [assess, CheckedInput.require, selected, bind, Except.bind, receipt_assessment_iff]

theorem negative_assessment_iff (specification result) :
    assess (some specification) result = .ok false ↔
      ∃ receipt, observedReceipt specification.component result = .ok receipt ∧
        Bound specification receipt ∧ project specification.field receipt.parsed =
          project specification.field (parse specification.algorithm receipt.input) := by
  cases selected : observedReceipt specification.component result with
  | error reason => simp [assess, CheckedInput.require, selected, bind, Except.bind]
  | ok receipt =>
    simp [assess, CheckedInput.require, selected, bind, Except.bind,
      negative_receipt_assessment_requires_bound_agreement]

theorem all_assessments_preserve_history (occurrence specification result history) :
    (execute occurrence specification result history).2 =
      history ++ [⟨occurrence, assess specification result⟩] := rfl

end CWE.ParserInputAssessment
