import Vulnology.Theories.Material
import Vulnology.CWE.FunctionArguments

/-! Closed call-by-value fixture. Callee signatures, type compatibility and
variable provenance are host-approved facts. Only the interpreter can produce
the actual invocation used by model. Reports are deliberately separate. -/
namespace CWE.FunctionArgumentsProtocol

inductive Value where
  | number (value : Nat) | flag (value : Bool) | opaque
  deriving DecidableEq, Lean.FromJson

inductive Tag where
  | numeric | boolean
  deriving DecidableEq, Lean.FromJson

def runtimeType : Value → Option Tag
  | .number _ => some .numeric
  | .flag _ => some .boolean
  | .opaque => none

inductive Variable where
  | source | destination | mirror | wrong | flag | opaque | unbound
  deriving DecidableEq, Lean.FromJson

inductive Role where
  | source | destination | other | literal
  deriving DecidableEq, Lean.FromJson

def variableRole : Variable → Role
  | .source => .source
  | .destination => .destination
  | _ => .other

structure Request where
  occurrence : Nat
  source : Option Value
  destination : Option Value
  mirror : Option Value
  wrong : Option Value
  flag : Option Value
  unknownValue : Option Value
  deriving DecidableEq, Lean.FromJson

def lookup (request : Request) : Variable → Option Value
  | .source => request.source
  | .destination => request.destination
  | .mirror => request.mirror
  | .wrong => request.wrong
  | .flag => request.flag
  | .opaque => request.unknownValue
  | .unbound => none

inductive Expression where
  | variable (reference : Option Variable)
  | literal (value : Value)
  deriving DecidableEq

structure Argument where
  value : Value
  typeTag : Tag
  reference : Option Variable
  role : Role
  deriving DecidableEq

inductive Failure where
  | missingSignature | missingReference | missingVariable (binding : Variable)
  | missingType | missingRequest | contractRejected | denied
  deriving DecidableEq

def argument (value : Value) (reference : Option Variable) (role : Role) : Except Failure Argument :=
  match runtimeType value with
  | none => .error .missingType
  | some tag => .ok ⟨value, tag, reference, role⟩

def evaluateExpression (request : Request) : Expression → Except Failure Argument
  | .literal value => argument value none .literal
  | .variable none => .error .missingReference
  | .variable (some binding) => match lookup request binding with
    | none => .error (.missingVariable binding)
    | some value => argument value (some binding) (variableRole binding)

def evaluateArguments (request : Request) : List Expression → Except Failure (List Argument)
  | [] => .ok []
  | head :: tail => do
    let operand ← evaluateExpression request head
    let rest ← evaluateArguments request tail
    pure (operand :: rest)

inductive Callee where
  | transfer | orderOnly | optional | variadic | compatible | destinationOnly | unknown
  deriving DecidableEq, Lean.FromJson

structure Slot where
  types : List Tag
  value : Option Value
  reference : Option Variable
  role : Option Role
  deriving DecidableEq, Lean.FromJson

structure Signature where
  required : List Slot
  optional : List Slot
  variadic : Option Slot
  deriving DecidableEq, Lean.FromJson

abbrev Registry := Callee → Option Signature

def sourceSlot : Slot := ⟨[.numeric], some (.number 3), some .source, some .source⟩
def destinationSlot : Slot := ⟨[.numeric], some (.number 7), some .destination, some .destination⟩
def numericSlot : Slot := ⟨[.numeric], none, none, none⟩

def approvedRegistry : Registry
  | .transfer => some ⟨[sourceSlot, destinationSlot], [], none⟩
  | .orderOnly => some ⟨[{ numericSlot with role := some .source },
      { numericSlot with role := some .destination }], [], none⟩
  | .optional => some ⟨[sourceSlot], [destinationSlot], none⟩
  | .variadic => some ⟨[sourceSlot], [], some numericSlot⟩
  | .compatible => some ⟨[⟨[.numeric, .boolean], none, none, none⟩], [], none⟩
  | .destinationOnly => some ⟨[destinationSlot], [], none⟩
  | .unknown => none

/-- An absent formal parameter stays absent. No zero, default value, type,
reference or variadic tail is manufactured. Optional arguments are not filled. -/
def slotAt (signature : Signature) (index : Nat) : Option Slot :=
  if index < signature.required.length then signature.required[index]?
  else if index < signature.required.length + signature.optional.length then
    signature.optional[index - signature.required.length]?
  else signature.variadic

def countAllowed (signature : Signature) (count : Nat) : Bool :=
  decide (signature.required.length ≤ count) &&
    (signature.variadic.isSome || decide (count ≤ signature.required.length + signature.optional.length))

def typeAllowed (slot : Slot) (tag : Tag) : Bool := slot.types.contains tag
def valueAllowed (slot : Slot) (value : Value) : Bool :=
  match slot.value with | none => true | some expected => decide (value = expected)
def referenceAllowed (slot : Slot) (reference : Option Variable) : Bool :=
  match slot.reference with | none => true | some expected => decide (reference = some expected)
def roleAllowed (slot : Slot) (role : Role) : Bool :=
  match slot.role with | none => true | some expected => decide (role = expected)

/-- Inspect constraints only at known formal slots of a complete signature.
An extra actual operand has a count defect, not an invented slot constraint. -/
def formalSlotsAllow (signature : Signature) (arguments : List Argument)
    (test : Slot → Argument → Bool) : Bool :=
  arguments.zipIdx.all fun (operand, index) => match slotAt signature index with
    | none => true
    | some slot => test slot operand

/-- This approved whole-call contract includes positional roles independently
of count, type, value and reference constraints. It describes actual supplied
arguments only; an absent optional argument has no synthesized operand. -/
def wellSpecified (registry : Registry) (callee : Callee) (arguments : List Argument) : Bool :=
  match registry callee with
  | none => false
  | some signature => countAllowed signature arguments.length &&
    arguments.zipIdx.all (fun (operand, index) => match slotAt signature index with
      | none => false
      | some slot => typeAllowed slot operand.typeTag && valueAllowed slot operand.value &&
        referenceAllowed slot operand.reference && roleAllowed slot operand.role)

inductive Program where
  | invoke (callee : Callee) (arguments : List Expression)
  | checkedInvoke (callee : Callee) (arguments : List Expression)
  | text (callee : Callee) (arguments : List Expression)
  | constant (value : Nat)
  | reject
  deriving DecidableEq

structure Invocation (request : Request) where
  callee : Callee
  arguments : List Argument
  deriving DecidableEq

inductive Evaluation (request : Request) where
  | called (invocation : Invocation request)
  | returned (value : Nat)
  | textOnly
  | error (reason : Failure)
  deriving DecidableEq

def evaluateCall (registry : Registry) (checked : Bool) (callee : Callee)
    (expressions : List Expression) (request : Request) : Evaluation request :=
  match registry callee with
  | none => .error .missingSignature
  | some _ => match evaluateArguments request expressions with
    | .error reason => .error reason
    | .ok arguments =>
      if checked && !wellSpecified registry callee arguments then .error .contractRejected
      else .called ⟨callee, arguments⟩

def evaluate (registry : Registry) (program : Program) (request : Request) : Evaluation request :=
  match program with
  | .constant value => .returned value
  | .text _ _ => .textOnly
  | .reject => .error .denied
  | .invoke callee expressions => evaluateCall registry false callee expressions request
  | .checkedInvoke callee expressions => evaluateCall registry true callee expressions request

theorem invocation_retains_callee_and_evaluated_operands {registry callee expressions request invocation}
    (actual : evaluate registry (.invoke callee expressions) request = .called invocation) :
    invocation.callee = callee ∧ evaluateArguments request expressions = .ok invocation.arguments := by
  cases approved : registry callee with
  | none => simp [evaluate, evaluateCall, approved] at actual
  | some signature =>
    cases operands : evaluateArguments request expressions with
    | error reason => simp [evaluate, evaluateCall, approved, operands] at actual
    | ok arguments =>
      simp [evaluate, evaluateCall, approved, operands] at actual
      cases actual
      exact ⟨rfl, rfl⟩

/-- The approved primitive returns the actual received operand list. This is
a mathematical fixture API, not a claimed frontend for a permissive language. -/
structure Receipt where
  callee : Callee
  arguments : List Argument
  deriving DecidableEq

def primitive (callee : Callee) (arguments : List Argument) : Receipt := ⟨callee, arguments⟩

inductive Return where
  | received (receipt : Receipt)
  | value (value : Nat)
  | textOnly
  | error (reason : Failure)
  deriving DecidableEq

inductive Reporting where
  | exact | erase | forge (callee : Callee)
  deriving DecidableEq

structure Output (occurrence : Nat) where
  result : Return
  reportedCallee : Option Callee
  deriving DecidableEq

def actualReturn {request : Request} : Evaluation request → Return
  | .called invocation => .received (primitive invocation.callee invocation.arguments)
  | .returned value => .value value
  | .textOnly => .textOnly
  | .error reason => .error reason

def actualCallee {request : Request} : Evaluation request → Option Callee
  | .called invocation => some invocation.callee
  | _ => none

def present {request : Request} (reporting : Reporting) (evaluation : Evaluation request) : Output request.occurrence :=
  ⟨actualReturn evaluation, match reporting with
    | .exact => actualCallee evaluation
    | .erase => none
    | .forge callee => some callee⟩

inductive AuditOutcome where
  | called (callee : Callee) (count : Nat)
  | returned | textOnly | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

def auditOutcome {occurrence : Nat} (output : Output occurrence) : AuditOutcome :=
  match output.result with
  | .received receipt => .called receipt.callee receipt.arguments.length
  | .value _ => .returned
  | .textOnly => .textOnly
  | .error reason => .error reason

structure RawInput where
  occurrence : Nat
  request : Option Request
  deriving DecidableEq

abbrev Operation := (request : Request) → Output request.occurrence

def execute (operation : Operation) (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  let output := match input.request with
    | none => { result := .error .missingRequest, reportedCallee := none }
    | some request => let actual := operation { request with occurrence := input.occurrence }
                      { result := actual.result, reportedCallee := actual.reportedCallee }
  (output, history ++ [⟨input.occurrence, auditOutcome output⟩])

/-- Specialized leaves inspect only a present approved formal parameter.
Extra operands are a count defect; absent slots do not fabricate type/value/
reference requirements. The whole-call contract still rejects the call. -/
def formalAllows (registry : Registry) (callee : Callee) (index : Nat) (test : Slot → Bool) : Prop :=
  ∀ signature slot, registry callee = some signature → slotAt signature index = some slot → test slot = true

theorem formalAllows_iff {registry callee signature index test}
    (approved : registry callee = some signature) :
    formalAllows registry callee index test ↔
      ∀ slot, slotAt signature index = some slot → test slot = true := by
  constructor
  · intro allowed slot present
    exact allowed signature slot approved present
  · intro allowed other slot otherApproved present
    have same : signature = other := Option.some.inj (approved.symm.trans otherApproved)
    cases same
    exact allowed slot present

theorem formalSlotsAllow_iff {registry callee signature arguments test}
    (approved : registry callee = some signature) :
    formalSlotsAllow signature arguments test = true ↔
      ∀ entry ∈ arguments.zipIdx, formalAllows registry callee entry.2 (fun slot => test slot entry.1) := by
  simp only [formalSlotsAllow, List.all_eq_true]
  apply forall_congr'
  intro entry
  apply forall_congr'
  intro _
  rw [formalAllows_iff approved]
  cases present : slotAt signature entry.2 with
  | none => simp [present]
  | some slot => simp [present, forall_eq']

theorem formalSlotsReject_iff {registry callee signature arguments test}
    (approved : registry callee = some signature) :
    (∃ entry ∈ arguments.zipIdx, ¬ formalAllows registry callee entry.2 (fun slot => test slot entry.1)) ↔
      formalSlotsAllow signature arguments test ≠ true := by
  constructor
  · rintro ⟨entry, member, wrong⟩ allowed
    exact wrong ((formalSlotsAllow_iff approved).mp allowed entry member)
  · intro wrong
    have notAll : ¬ ∀ entry ∈ arguments.zipIdx,
        formalAllows registry callee entry.2 (fun slot => test slot entry.1) :=
      fun allowed => wrong ((formalSlotsAllow_iff approved).mpr allowed)
    simpa only [Classical.not_forall, exists_prop] using notAll

theorem formalAllows_of {registry callee index signature slot test}
    (approved : registry callee = some signature) (present : slotAt signature index = some slot)
    (allowed : test slot = true) : formalAllows registry callee index test := by
  intro otherSignature otherSlot otherApproved otherPresent
  rw [approved] at otherApproved
  cases otherApproved
  rw [present] at otherPresent
  cases otherPresent
  exact allowed

theorem correct_components {registry callee arguments}
    (correct : wellSpecified registry callee arguments = true) :
    ∃ signature, registry callee = some signature ∧ countAllowed signature arguments.length = true ∧
      ∀ entry ∈ arguments.zipIdx, ∃ slot, slotAt signature entry.2 = some slot ∧
        typeAllowed slot entry.1.typeTag = true ∧ valueAllowed slot entry.1.value = true ∧
        referenceAllowed slot entry.1.reference = true ∧ roleAllowed slot entry.1.role = true := by
  cases approved : registry callee with
  | none => simp [wellSpecified, approved] at correct
  | some signature =>
    simp only [wellSpecified, approved, Bool.and_eq_true, List.all_eq_true] at correct
    refine ⟨signature, rfl, correct.1, ?_⟩
    intro entry member
    have atEntry := correct.2 entry member
    cases present : slotAt signature entry.2 with
    | none => simp [present] at atEntry
    | some slot =>
      simp only [present, Bool.and_eq_true] at atEntry
      exact ⟨slot, rfl, atEntry.1.1.1, atEntry.1.1.2, atEntry.1.2, atEntry.2⟩

def model (registry : Registry) (program : Program) (request : Request) (invocation : Invocation request)
    (_actual : evaluate registry program request = .called invocation) :
    FunctionArguments Unit Callee Argument Unit Receipt Tag Value Variable where
  use := {
    contract := {
      admissible := fun callee arguments => wellSpecified registry callee arguments = true
      environment := fun _ _ _ => True
      executes := fun callee arguments _ outcome => outcome = primitive callee arguments
      safe := fun callee arguments _ _ => wellSpecified registry callee arguments = true }
    inScope := fun _ => True
    invokes := fun _ callee arguments environment outcome =>
      callee = invocation.callee ∧ arguments = invocation.arguments ∧ environment = () ∧
        outcome = primitive invocation.callee invocation.arguments }
  typeOf := Argument.typeTag
  valueOf := Argument.value
  referenceOf := Argument.reference
  correct := fun _ callee arguments => wellSpecified registry callee arguments = true
  countAllowed := fun _ callee count => ∃ signature, registry callee = some signature ∧ countAllowed signature count = true
  typeAllowed := fun _ callee index tag => formalAllows registry callee index (fun slot => typeAllowed slot tag)
  valueAllowed := fun _ callee index value => formalAllows registry callee index (fun slot => valueAllowed slot value)
  referenceAllowed := fun _ callee index reference => formalAllows registry callee index (fun slot => referenceAllowed slot (some reference))

theorem refines (registry program request invocation actual) :
    (model registry program request invocation actual).Refines where
  count := by
    intro call callee arguments correct wrong
    rcases correct_components correct with ⟨signature, approved, count, _⟩
    exact wrong ⟨signature, approved, count⟩
  types := by
    intro call callee arguments correct wrong
    rcases correct_components correct with ⟨signature, approved, _, each⟩
    rcases wrong with ⟨entry, member, defect⟩
    rcases each entry member with ⟨slot, present, allowed, _⟩
    exact defect (formalAllows_of approved present allowed)
  values := by
    intro call callee arguments correct wrong
    rcases correct_components correct with ⟨signature, approved, _, each⟩
    rcases wrong with ⟨entry, member, defect⟩
    rcases each entry member with ⟨slot, present, _, allowed, _⟩
    exact defect (formalAllows_of approved present allowed)
  references := by
    intro call callee arguments correct wrong
    rcases correct_components correct with ⟨signature, approved, _, each⟩
    rcases wrong with ⟨entry, member, reference, same, defect⟩
    rcases each entry member with ⟨slot, present, _, _, allowed, _⟩
    have actualReference : entry.1.reference = some reference := same
    rw [actualReference] at allowed
    exact defect (formalAllows_of approved present allowed)

theorem checked_correct {registry callee expressions request invocation}
    (actual : evaluate registry (.checkedInvoke callee expressions) request = .called invocation) :
    wellSpecified registry invocation.callee invocation.arguments = true := by
  cases approved : registry callee with
  | none => simp [evaluate, evaluateCall, approved] at actual
  | some signature =>
    cases operands : evaluateArguments request expressions with
    | error reason => simp [evaluate, evaluateCall, approved, operands] at actual
    | ok arguments =>
      by_cases correct : wellSpecified registry callee arguments = true
      · have same : (⟨callee, arguments⟩ : Invocation request) = invocation :=
          Evaluation.called.inj (by simpa [evaluate, evaluateCall, approved, operands, correct] using actual)
        cases same
        exact correct
      · simp [evaluate, evaluateCall, approved, operands, correct] at actual

theorem checked_no_628 {registry callee expressions request invocation}
    (actual : evaluate registry (.checkedInvoke callee expressions) request = .called invocation) :
    ¬ FunctionCallWithIncorrectlySpecifiedArguments
      (model registry (.checkedInvoke callee expressions) request invocation actual) () := by
  rintro ⟨_, function, arguments, environment, outcome, ⟨⟨rfl, rfl, rfl, rfl⟩, _, _⟩, wrong⟩
  exact wrong (checked_correct actual)

theorem invoked {registry program request invocation actual} :
    (model registry program request invocation actual).Invoked () invocation.callee invocation.arguments ()
      (primitive invocation.callee invocation.arguments) := ⟨⟨rfl, rfl, rfl, rfl⟩, trivial, rfl⟩

theorem defect_iff {registry program request invocation actual} (defect : Callee → List Argument → Prop) :
    (model registry program request invocation actual).ObservedDefect () defect ↔
      defect invocation.callee invocation.arguments := by
  constructor
  · rintro ⟨_, callee, arguments, environment, outcome, ⟨⟨rfl, rfl, rfl, rfl⟩, _, _⟩, wrong⟩
    exact wrong
  · intro wrong
    exact ⟨trivial, _, _, (), _, invoked, wrong⟩

theorem incorrect_iff {registry program request invocation actual} :
    FunctionCallWithIncorrectlySpecifiedArguments (model registry program request invocation actual) () ↔
      wellSpecified registry invocation.callee invocation.arguments ≠ true := by
  constructor
  · rintro ⟨_, callee, arguments, environment, outcome, ⟨⟨rfl, rfl, rfl, rfl⟩, _, _⟩, wrong⟩
    exact wrong
  · intro wrong
    exact ⟨trivial, _, _, (), _, invoked, wrong⟩

theorem execute_audit (operation input history) :
    (execute operation input history).2 = history ++
      [⟨input.occurrence, auditOutcome (execute operation input history).1⟩] := rfl

theorem constant_no_invocation (registry value request invocation) :
    evaluate registry (.constant value) request ≠ .called invocation := by intro impossible; cases impossible

theorem text_no_invocation (registry callee arguments request invocation) :
    evaluate registry (.text callee arguments) request ≠ .called invocation := by intro impossible; cases impossible

theorem rejection_no_invocation (registry request invocation) :
    evaluate registry .reject request ≠ .called invocation := by intro impossible; cases impossible

end CWE.FunctionArgumentsProtocol
