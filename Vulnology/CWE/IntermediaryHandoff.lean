import Vulnology.CWE.IntermediaryOrigin
import Vulnology.CWE.DataPropagationRuntime

namespace CWE.Intermediary.Handoff

open DataPropagationInput DataPropagationRuntime

/-- For this handoff protocol the source identity comes from the reviewed
upstream connection. The directive and origin use distinct fields. The
receiver recognizes the source only from the single correct origin field. -/
structure Review where
  occurrence : Nat
  receiver : Key
  outside : Bool
  upstream : Nat
  directive : Cell
  originField : Nat

inductive Error where
  | missingReview | wrongOccurrence | wrongReceiver | overlappingFields
  | upstream (failure : Failure)
  | unknownDirective | uncorrelatedDelivery
  deriving DecidableEq

structure Evidence where
  review : Review
  delivery : Option (List Cell)

def Evidence.preserves (e : Evidence) (s : Nat) : Bool :=
  e.delivery.any fun cells =>
    cells.filter (fun cell => cell.1 == e.review.originField) == [(e.review.originField, s)]

def Evidence.model (e : Evidence) : Intermediary Unit Nat Cell Key where
  received _ s msg := s = e.review.upstream ∧ msg = e.review.directive
  forwarded _ msg r := msg = e.review.directive ∧ r = e.review.receiver ∧ e.delivery.isSome = true
  outside _ r := r = e.review.receiver ∧ e.review.outside = true
  preserves _ s _ _ := e.preserves s = true

def Evidence.check (e : Evidence) : Bool :=
  e.delivery.isSome && e.review.outside && !e.preserves e.review.upstream

theorem Evidence.check_iff (e : Evidence) :
    e.check = true ↔ UnintendedProxyOrIntermediary e.model () := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨sent, outside⟩, lost⟩
    exact ⟨e.review.upstream, e.review.directive, e.review.receiver, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, sent⟩, ⟨rfl, outside⟩, by simp [model, lost]⟩
  · rintro ⟨s, msg, r, ⟨rfl, rfl⟩, ⟨_, rfl, sent⟩, ⟨_, outside⟩, lost⟩
    exact ⟨⟨sent, outside⟩, Bool.eq_false_iff.mpr lost⟩

/-- The evaluator consumes this exact request. Its failure remains typed;
a confirmed stop or an internal state transition has no outbound control receipt. -/
def inspect (evaluate : Request → Machine × Result) (request : Request) (approval : Option Review) :
    Except Error Evidence := do
  let review ← CheckedInput.require .missingReview approval
  if review.occurrence != request.occurrence then throw .wrongOccurrence
  let key : Key := (request.snapshot, request.receiver, request.incarnation)
  if review.receiver != key then throw .wrongReceiver
  if review.directive.1 == review.originField then throw .overlappingFields
  let (known, observation) ← match (evaluate request).2 with
    | .unavailable failure _ => throw (.upstream failure)
    | .completed known observation => pure (known, observation)
  if known.key != key then throw .wrongReceiver
  if !known.source.contains review.directive then throw .unknownDirective
  match observation.actual with
  | none => pure ⟨review, none⟩
  | some receipt =>
    if receipt.receiver != key then throw .wrongReceiver
    if receipt.kind == .transition then return ⟨review, none⟩
    if !receipt.payload.contains review.directive then throw .uncorrelatedDelivery
    pure ⟨review, some receipt.payload⟩

def assess (evaluate : Request → Machine × Result) (request : Request) (approval : Option Review) :=
  (inspect evaluate request approval).map Evidence.check

def audit (evaluate : Request → Machine × Result) (request : Request) (approval : Option Review)
    (history : List (AuditedEvaluation.Audit (Except Error Bool))) :=
  AuditedEvaluation.record id request.occurrence (assess evaluate request approval) history

theorem positive_iff (evaluate request approval) :
    assess evaluate request approval = .ok true ↔
      ∃ e, inspect evaluate request approval = .ok e ∧ UnintendedProxyOrIntermediary e.model () := by
  cases h : inspect evaluate request approval with
  | error err => simp [assess, h, Except.map]
  | ok e => simp [assess, h, Except.map, e.check_iff]

theorem negative_iff (evaluate request approval) :
    assess evaluate request approval = .ok false ↔
      ∃ e, inspect evaluate request approval = .ok e ∧ ¬ UnintendedProxyOrIntermediary e.model () := by
  cases h : inspect evaluate request approval with
  | error err => simp [assess, h, Except.map]
  | ok e =>
    cases value : e.check <;> simp [assess, h, Except.map, ← e.check_iff, value]

end CWE.Intermediary.Handoff
