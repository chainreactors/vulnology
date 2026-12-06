import Vulnology.CWE.CaseResourceModel
import Vulnology.CWE.ControlAuditRuntime

/-! Explicit ASCII byte-name semantics for one bound resource. Case policy is
approved for the target independently of the implementation's comparison policy.
Actual access/property continuation, comparison and reports remain distinct.
This is not a Unicode or filesystem frontend. -/
namespace CWE.CaseResourceRuntime

inductive Policy where
  | sensitive | asciiInsensitive
  deriving DecidableEq

def foldByte (byte : Nat) : Nat := if 65 ≤ byte ∧ byte ≤ 90 then byte + 32 else byte
def foldName (name : List Nat) : List Nat := name.map foldByte

def equivalent : Policy → List Nat → List Nat → Bool
  | .sensitive, left, right => left == right
  | .asciiInsensitive, left, right => foldName left == foldName right

structure Target where
  identity : Nat
  canonical : List Nat
  policy : Policy
  deriving DecidableEq

inductive Action where
  | openResource | determineExistence
  deriving DecidableEq

inductive Behavior where
  | opened (identity : Nat) | exists (identity : Nat) (present : Bool) | absent
  deriving DecidableEq

inductive Continuation where
  | normal | deny | wrongResource (identity : Nat)
  deriving DecidableEq

def consume (continuation : Continuation) (target : Target) (action : Action) (same : Bool) : Behavior :=
  match continuation with
  | .deny => .absent
  | .wrongResource identity => .opened identity
  | .normal => match action with
    | .openResource => if same then .opened target.identity else .absent
    | .determineExistence => .exists target.identity same

inductive Program where
  | compare (policy : Policy) (continuation : Continuation)
  | constant (behavior : Behavior)
  deriving DecidableEq

structure Request where
  occurrence : Nat
  name : Option (List Nat)
  target : Option Target
  action : Action
  deriving DecidableEq

structure Event where
  name : List Nat
  target : Target
  action : Action
  policy : Policy
  continuation : Continuation
  result : Bool
  behavior : Behavior
  deriving DecidableEq

inductive Failure where
  | unknownName | unknownTarget | invalidNameByte | invalidCanonicalByte
  deriving DecidableEq

inductive Evaluation where
  | ran (event : Event) | returned (behavior : Behavior) | error (reason : Failure)
  deriving DecidableEq

def validName (name : List Nat) : Bool := name.all (fun byte => byte < 256)

def evaluate (program : Program) (request : Request) : Evaluation :=
  match request.name with
  | none => .error .unknownName
  | some name => match request.target with
    | none => .error .unknownTarget
    | some target =>
      if !validName name then .error .invalidNameByte
      else if !validName target.canonical then .error .invalidCanonicalByte
      else match program with
        | .constant behavior => .returned behavior
        | .compare policy continuation =>
          let result := equivalent policy name target.canonical
          .ran ⟨name, target, request.action, policy, continuation, result,
            consume continuation target request.action result⟩

def model (program : Program) (request : Request) (event : Event)
    (_actual : evaluate program request = .ran event) :
    CaseSensitiveResourceUse Unit (List Nat) Target Behavior where
  comparison := {
    inScope := fun _ => True
    reached := fun _ => True
    left := fun _ => event.name
    right := fun _ => event.target.canonical
    result := fun _ => some event.result
    securityRelevant := fun _ => False
    correct := fun _ left right result => result = equivalent event.target.policy left right }
  resource := fun _ => event.target
  canonicalName := Target.canonical
  caseVariant := fun left right => left ≠ right ∧ foldName left = foldName right
  targetEquivalent := fun target => equivalent target.policy
  consume := fun _ => consume event.continuation event.target event.action
  actualUse := fun _ resource behavior => resource = event.target ∧ behavior = event.behavior
  correct := fun _ behavior =>
    behavior = consume .normal event.target event.action
      (equivalent event.target.policy event.name event.target.canonical)

inductive Summary where
  | compared (target : Nat) (action : Action) | returned | error (reason : Failure)
  deriving DecidableEq

def summarize : Evaluation → Summary
  | .ran event => .compared event.target.identity event.action
  | .returned _ => .returned
  | .error reason => .error reason

abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

theorem event_comparison {policy continuation request event}
    (actual : evaluate (.compare policy continuation) request = .ran event) :
    event.policy = policy ∧ event.result = equivalent policy event.name event.target.canonical ∧
      event.behavior = consume continuation event.target event.action event.result := by
  cases name : request.name with
  | none => simp [evaluate, name] at actual
  | some value =>
    cases target : request.target with
    | none => simp [evaluate, name, target] at actual
    | some resource =>
      cases nameValid : validName value <;> cases targetValid : validName resource.canonical <;>
        simp [evaluate, name, target, nameValid, targetValid] at actual
      cases actual
      exact ⟨rfl,rfl,rfl⟩

theorem target_comparison_no_178 {program request event}
    (actual : evaluate program request = .ran event)
    (matching : event.result = equivalent event.target.policy event.name event.target.canonical) :
    ¬ImproperHandlingOfCaseSensitivity (model program request event actual) () := by
  apply targetCaseComparison_excludes_178
  intro result performed
  have same : event.result = result := Option.some.inj performed.2.2
  exact same.symm.trans matching

theorem legal_comparison_available (name target occurrence action policy continuation)
    (nameValid : validName name = true) (targetValid : validName target.canonical = true) :
    evaluate (.compare policy continuation) ⟨occurrence,some name,some target,action⟩ =
      .ran ⟨name,target,action,policy,continuation,equivalent policy name target.canonical,
        consume continuation target action (equivalent policy name target.canonical)⟩ := by
  simp [evaluate, nameValid, targetValid]

theorem folded_byte_is_bounded {byte} (valid : byte < 256) : foldByte byte < 256 := by
  unfold foldByte
  split <;> omega

theorem folded_names_are_bytes {name} (valid : validName name = true) :
    ∀ byte ∈ foldName name, byte < 256 := by
  intro byte member
  change byte ∈ name.map foldByte at member
  obtain ⟨original, originalMember, same⟩ := List.mem_map.mp member
  rw [← same]
  apply folded_byte_is_bounded
  have all := List.all_eq_true.mp valid
  exact of_decide_eq_true (all original originalMember)

end CWE.CaseResourceRuntime
