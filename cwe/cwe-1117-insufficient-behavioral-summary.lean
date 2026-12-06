namespace CWE.BehavioralSummary

inductive Aspect where
  | input | output | effect | assumption | returnCode
  deriving DecidableEq

structure Detail where
  aspect : Aspect
  subject : String
  deriving DecidableEq

inductive Channel where
  | signature | documentation | either
  deriving DecidableEq

structure Requirement where
  detail : Detail
  channel : Channel
  acceptable : List String

abbrev Claims := List (Detail × String)

structure Summary (Callable : Type) where
  callable : Callable
  signature : Option Claims
  documentation : Option Claims

structure Standard (Callable : Type) where
  callable : Callable
  required : List Requirement

inductive Review where
  | adequate | insufficient | unknown
  deriving DecidableEq

private def Requirement.accepts (rule : Requirement) (claims : Claims) : Bool :=
  claims.any fun (detail, text) => detail == rule.detail && text ∈ rule.acceptable

def Requirement.review {Callable : Type} (rule : Requirement) (summary : Summary Callable) : Review :=
  let descriptions := match rule.channel with
    | .signature => [summary.signature]
    | .documentation => [summary.documentation]
    | .either => [summary.signature, summary.documentation]
  if descriptions.any (·.any rule.accepts) then .adequate
  else if descriptions.all Option.isSome then .insufficient
  else .unknown

end CWE.BehavioralSummary

namespace CWE

/-- Only a known failed requirement supports the finding; missing evidence
is distinct from an observed summary that lacks a required detail. -/
def CallableWithInsufficientBehavioralSummary {Callable : Type} [DecidableEq Callable]
    (standard : BehavioralSummary.Standard Callable) (summary : BehavioralSummary.Summary Callable) : Prop :=
  standard.callable = summary.callable ∧
    ∃ required ∈ standard.required, required.review summary = .insufficient

instance {Callable : Type} [DecidableEq Callable]
    (standard : BehavioralSummary.Standard Callable) (summary : BehavioralSummary.Summary Callable) :
    Decidable (CallableWithInsufficientBehavioralSummary standard summary) := by
  unfold CallableWithInsufficientBehavioralSummary
  infer_instance

end CWE
