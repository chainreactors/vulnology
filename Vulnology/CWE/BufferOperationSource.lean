import Vulnology.CWE.BufferAccessSource

namespace CWE.BufferAccessSource

/-- The rule selects an existing CWE predicate. Each verdict is about the one
inspected byte event, including its operation, buffer identity and lifetime. -/
inductive OperationRule where
  | outsideRead | outsideWrite | overread | underread | underwrite

namespace OperationRule

def meaning (rule : OperationRule) (m : BufferAccess R B) (r : R) : Prop :=
  match rule with
  | .outsideRead => OutOfBoundsRead m r
  | .outsideWrite => OutOfBoundsWrite m r
  | .overread => BufferOverread m r
  | .underread => BufferUnderread m r
  | .underwrite => BufferUnderwrite m r

def check (rule : OperationRule) (e : Evidence) : Bool :=
  let below := e.crossed .beforeStart
  let above := e.crossed .afterEnd
  match rule, e.source.operation with
  | .outsideRead, .read | .outsideWrite, .write => below || above
  | .overread, .read => above
  | .underread, .read | .underwrite, .write => below
  | .outsideRead, .write | .outsideWrite, .read | .overread, .write
  | .underread, .write | .underwrite, .read => false

theorem check_iff (rule : OperationRule) (e : Evidence) : rule.check e = true ↔ rule.meaning e.model () := by
  cases rule <;> cases op : e.source.operation <;>
    simp [check, meaning, Evidence.model, Evidence.crossed, BufferBoundary.crossed, op,
      OutOfBoundsRead, OutOfBoundsWrite, BufferUnderread, BufferOverread, BufferUnderwrite, bufferPosition_invalid_iff]

theorem outsideRead_iff_children (e : Evidence) :
    check .outsideRead e = true ↔ check .overread e = true ∨ check .underread e = true := by
  rw [check_iff, check_iff, check_iff]
  exact outOfBoundsRead_iff_overread_or_underread

theorem outsideWrite_of_underwrite {e : Evidence} (bad : check .underwrite e = true) :
    check .outsideWrite e = true :=
  (check_iff ..).mpr (bufferUnderwrite_implies_outOfBoundsWrite ((check_iff ..).mp bad))

def assess (rule : OperationRule) (report input approval environment) :=
  (inspect report input approval environment).map rule.check

def execute (rule : OperationRule) (report input approval environment history) :=
  AuditedEvaluation.record id input.occurrence (rule.assess report input approval environment) history

theorem positive_iff (rule : OperationRule) (report input approval environment) :
    rule.assess report input approval environment = .ok true ↔
      ∃ e, inspect report input approval environment = .ok e ∧ rule.meaning e.model () :=
  CheckedAssessment.positive_iff _ _ _ rule.check_iff

theorem negative_iff (rule : OperationRule) (report input approval environment) :
    rule.assess report input approval environment = .ok false ↔
      ∃ e, inspect report input approval environment = .ok e ∧ ¬ rule.meaning e.model () :=
  CheckedAssessment.negative_iff _ _ _ rule.check_iff

theorem error_iff (rule : OperationRule) (report input approval environment reason) :
    rule.assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

end OperationRule
end CWE.BufferAccessSource
