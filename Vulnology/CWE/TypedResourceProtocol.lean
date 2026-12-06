import Vulnology.CWE.TypedResourceModel
import Vulnology.Theories.TransitionSystem

/-! A closed symbolic typed heap. Instance ids are allocated by the machine;
address reuse does not reuse identity. Actual typing comes from allocation OR
initialization, authoritative lookup supplies the accessed instance, and casts
are distinct from accesses. Approved layout/compatibility tables describe this
target, not universal C/C++ aliasing or undefined-behavior rules. -/
namespace CWE.TypedResourceProtocol

inductive TypeTag where
  | scalar | structure (name : Nat) | opaque
  deriving DecidableEq

inductive Shape where
  | scalar | structure
  deriving DecidableEq

structure Layout where
  id : Nat
  shape : Shape
  cells : Nat
  alignment : Nat

structure View where
  type : TypeTag
  layout : Option Nat
  deriving DecidableEq

inductive Command where
  | scalar | field (index : Nat)
  deriving DecidableEq

structure Rule where
  originalType : TypeTag
  originalLayout : Nat
  accessedType : TypeTag
  accessedLayout : Nat
  command : Command
  deriving DecidableEq

/-- `none` is unavailable approved metadata, not a known empty rule table. -/
structure Environment where
  layouts : Option (List Layout)
  rules : Option (List Rule)

structure Pointer where
  address : Nat
  lifetime : Nat
  view : View
  cast : Option Nat
  deriving DecidableEq

structure Resource where
  lifetime : Nat
  address : Nat
  type : TypeTag
  layout : Nat
  words : List Int
  origin : Nat
  originKind : TypedResourceOriginKind
  live : Bool

structure OriginRequest where
  address : Nat
  type : TypeTag
  layout : Nat
  words : List Int

inductive Intent where
  | inspect | use (command : Command)

structure CastRequest where
  pointer : Pointer
  target : View
  intent : Intent

structure AccessRequest where
  pointer : Pointer
  command : Command

inductive Failure where
  | unknownLayouts | unknownRules | unknownLayout | unknownTarget | unknownType | unknownPointer
  | unknownOutcome | inconsistentOutcome
  | invalidLayout | invalidPayload | addressInUse | released | staleLifetime
  | invalidField | notDereferenceable | incompatibleType | invalidCastOrigin
  deriving DecidableEq

inductive ReadOutcome where
  | value (word : Int)
  | undefined
  deriving DecidableEq

structure CastExecution where
  occurrence : Nat
  resource : Resource
  request : CastRequest
  pointer : Pointer

structure AccessExecution where
  occurrence : Nat
  resource : Resource
  request : AccessRequest
  outcome : ReadOutcome

inductive Result where
  | originated (pointer : Pointer)
  | casted (execution : CastExecution)
  | accessed (execution : AccessExecution)
  | released
  | error (reason : Failure)

structure OriginRecord where
  occurrence : Nat
  lifetime : Nat
  address : Nat
  type : TypeTag
  layout : Nat
  kind : TypedResourceOriginKind

inductive EventRecord where
  | origin (record : OriginRecord)
  | cast (execution : CastExecution)
  | access (execution : AccessExecution)
  | release (occurrence lifetime : Nat)

inductive AuditOutcome where
  | originated | casted | accessed | undefinedAccess | released
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  lifetime : Option Nat
  outcome : AuditOutcome

structure State where
  nextLifetime : Nat
  nextOccurrence : Nat
  resources : List Resource
  events : List EventRecord
  audit : List Audit

abbrev initial : State := ⟨1, 0, [], [], []⟩

def lookupAddress : List Resource → Nat → Option Resource
  | [], _ => none
  | resource :: rest, address => if resource.address = address then some resource else lookupAddress rest address

def lookupLayout : List Layout → Nat → Option Layout
  | [], _ => none
  | layout :: rest, id => if layout.id = id then some layout else lookupLayout rest id

def replaceResource : List Resource → Resource → List Resource
  | [], _ => []
  | resource :: rest, replacement =>
    if resource.lifetime = replacement.lifetime then replacement :: rest else resource :: replaceResource rest replacement

def record (state : State) (lifetime : Option Nat) (outcome : AuditOutcome)
    (result : Result) (event : Option EventRecord := none) : State × Result :=
  ({ state with nextOccurrence := state.nextOccurrence + 1
                events := match event with | none => state.events | some event => state.events ++ [event]
                audit := state.audit ++ [⟨state.nextOccurrence, lifetime, outcome⟩] }, result)

def fail (state : State) (lifetime : Option Nat) (reason : Failure) : State × Result :=
  record state lifetime (.error reason) (.error reason)

def retainObservation {Value : Type} (result : Except Failure Value) (history : List Failure) :
    Except Failure Value × List Failure :=
  (result, match result with | .ok _ => history | .error reason => history ++ [reason])

structure ObservedPointer where
  address : Nat
  lifetime : Nat
  type : Option TypeTag
  layout : Option Nat
  cast : Option Nat

/-- Known opaque/void views are explicit `some .opaque`. Missing type data
never becomes an opaque pointer, and missing typed layout never gets a default. -/
def interpretPointer (observed : Option ObservedPointer) : Except Failure Pointer :=
  match observed with
  | none => .error .unknownPointer
  | some pointer => match pointer.type with
    | none => .error .unknownType
    | some type => match type, pointer.layout with
      | .opaque, layout => .ok ⟨pointer.address, pointer.lifetime, ⟨type, layout⟩, pointer.cast⟩
      | _, none => .error .unknownLayout
      | _, some layout => .ok ⟨pointer.address, pointer.lifetime, ⟨type, some layout⟩, pointer.cast⟩

def observePointer (observed : Option ObservedPointer) (history : List Failure) :
    Except Failure Pointer × List Failure := retainObservation (interpretPointer observed) history

def layout (environment : Environment) (id : Nat) : Except Failure Layout :=
  match environment.layouts with
  | none => .error .unknownLayouts
  | some layouts => match lookupLayout layouts id with
    | none => .error .unknownLayout
    | some layout =>
      if layout.cells = 0 ∨ layout.alignment = 0 then .error .invalidLayout else .ok layout

def validShape (type : TypeTag) (layout : Layout) : Bool :=
  match type with
  | .scalar => layout.shape == .scalar && layout.cells == 1
  | .structure _ => layout.shape == .structure
  | .opaque => false

def viewLayout (environment : Environment) (view : View) : Except Failure Layout :=
  match view.type, view.layout with
  | .opaque, _ => .error .notDereferenceable
  | _, none => .error .unknownLayout
  | _, some id => match layout environment id with
    | .error reason => .error reason
    | .ok layout => if validShape view.type layout then .ok layout else .error .invalidLayout

/-- An explicit approved table decides compatibility for this operation and
these actual layouts. Nominal equality alone proves neither acceptance nor
incompatibility; different types can have an approved view rule. -/
def compatibility (environment : Environment) (resource : Resource) (view : View) (command : Command) :
    Except Failure Bool :=
  match environment.rules with
  | none => .error .unknownRules
  | some rules => match viewLayout environment view with
    | .error reason => .error reason
    | .ok target =>
      if resource.address % target.alignment ≠ 0 then .error .invalidLayout
      else
        let wellFormed : Bool := match command with
          | .scalar => view.type == .scalar
          | .field index => target.shape == .structure && decide (index < target.cells)
        if wellFormed = false then .error .invalidField
        else .ok (decide (⟨resource.type, resource.layout, view.type, target.id, command⟩ ∈ rules))

def resolve (state : State) (pointer : Pointer) : Except Failure Resource :=
  match lookupAddress state.resources pointer.address with
  | none => .error .unknownTarget
  | some resource =>
    if resource.live = false then .error .released
    else if pointer.lifetime ≠ resource.lifetime then .error .staleLifetime
    else .ok resource

def originate (environment : Environment) (kind : TypedResourceOriginKind) (state : State)
    (request : OriginRequest) : State × Result :=
  let rejected := fun reason => fail state none reason
  match layout environment request.layout with
  | .error reason => rejected reason
  | .ok settings =>
    if validShape request.type settings = false then rejected .invalidLayout
    else if request.address % settings.alignment ≠ 0 then rejected .invalidLayout
    else if request.words.length ≠ settings.cells then rejected .invalidPayload
    else if (lookupAddress state.resources request.address).isSome &&
        ((lookupAddress state.resources request.address).map Resource.live = some true) then rejected .addressInUse
    else
      let pointer : Pointer := ⟨request.address, state.nextLifetime, ⟨request.type, some request.layout⟩, none⟩
      let resource : Resource := ⟨state.nextLifetime, request.address, request.type, request.layout,
        request.words, state.nextOccurrence, kind, true⟩
      let event : OriginRecord := ⟨state.nextOccurrence, state.nextLifetime, request.address,
        request.type, request.layout, kind⟩
      record { state with nextLifetime := state.nextLifetime + 1, resources := resource :: state.resources }
        (some resource.lifetime) .originated (.originated pointer) (some (.origin event))

abbrev allocate (environment : Environment) := originate environment .allocation
abbrev initializeResource (environment : Environment) := originate environment .initialization

inductive Mode where
  | checked | unchecked
  deriving DecidableEq

def castWith (mode : Mode) (environment : Environment) (state : State) (request : CastRequest) : State × Result :=
  let rejected := fun reason => fail state (some request.pointer.lifetime) reason
  match resolve state request.pointer with
  | .error reason => rejected reason
  | .ok resource =>
    let converted := fun (_ : Unit) =>
      let pointer := { request.pointer with view := request.target, cast := some state.nextOccurrence }
      let execution : CastExecution := ⟨state.nextOccurrence, resource, request, pointer⟩
      record state (some resource.lifetime) .casted (.casted execution) (some (.cast execution))
    let permitted : Except Failure Bool := match request.intent with
      | .inspect => match request.target.type with
        | .opaque => .ok true
        | _ => match viewLayout environment request.target with
          | .error reason => .error reason
          | .ok settings => if request.pointer.address % settings.alignment = 0 then .ok true else .error .invalidLayout
      | .use command => compatibility environment resource request.target command
    match permitted with
    | .error reason => rejected reason
    | .ok compatible => if mode = .checked ∧ compatible = false then rejected .incompatibleType else converted ()

abbrev cast := castWith .checked
abbrev uncheckedCast := castWith .unchecked

theorem checked_cast_intended_use_compatible {environment state request execution command}
    (actual : (cast environment state request).2 = .casted execution)
    (intent : request.intent = .use command) :
    compatibility environment execution.resource execution.pointer.view command = .ok true := by
  simp only [cast, castWith, intent] at actual
  split at actual
  · simp [fail, record] at actual
  · split at actual
    · simp [fail, record] at actual
    · rename_i compatible permitted
      split at actual
      · simp [fail, record] at actual
      · rename_i accepted
        simp only [record] at actual
        cases actual
        cases compatible with
        | false => simp at accepted
        | true => exact permitted

def castOriginKnown (state : State) (pointer : Pointer) : Prop :=
  match pointer.cast with
  | none => True
  | some occurrence => ∃ execution,
      EventRecord.cast execution ∈ state.events ∧ execution.occurrence = occurrence ∧ execution.pointer = pointer

/-- The ledger search is executable and returns the actual cast, rather than
turning a request's provenance id into an asserted causal event. -/
def lookupCast : List EventRecord → Pointer → Bool
  | [], _ => false
  | .cast execution :: rest, pointer =>
    if execution.pointer = pointer ∧ pointer.cast = some execution.occurrence then true else lookupCast rest pointer
  | _ :: rest, pointer => lookupCast rest pointer

def primitive (resource : Resource) (request : AccessRequest) (compatible : Bool) : ReadOutcome :=
  if compatible = false then .undefined
  else
    let index := match request.command with | .scalar => 0 | .field index => index
    match resource.words[index]? with
    | none => .undefined
    | some value => .value value

def accessWith (mode : Mode) (environment : Environment) (state : State) (request : AccessRequest) : State × Result :=
  let rejected := fun reason => fail state (some request.pointer.lifetime) reason
  match resolve state request.pointer with
  | .error reason => rejected reason
  | .ok resource =>
    if request.pointer.cast.isSome ∧ lookupCast state.events request.pointer = false then rejected .invalidCastOrigin
    else match compatibility environment resource request.pointer.view request.command with
    | .error reason => rejected reason
    | .ok compatible =>
      if mode = .checked ∧ compatible = false then rejected .incompatibleType
      else
        let execution : AccessExecution := ⟨state.nextOccurrence, resource, request, primitive resource request compatible⟩
        let outcome := match execution.outcome with | .undefined => .undefinedAccess | .value _ => .accessed
        record state (some resource.lifetime) outcome (.accessed execution)
          (some (.access execution))

abbrev access := accessWith .checked
abbrev uncheckedAccess := accessWith .unchecked

theorem checked_access_compatible {environment state request execution}
    (actual : (access environment state request).2 = .accessed execution) :
    compatibility environment execution.resource execution.request.pointer.view execution.request.command = .ok true := by
  simp only [access, accessWith] at actual
  split at actual
  · simp [fail, record] at actual
  · split at actual
    · simp [fail, record] at actual
    · split at actual
      · simp [fail, record] at actual
      · rename_i compatible permitted
        split at actual
        · simp [fail, record] at actual
        · rename_i accepted
          simp only [record] at actual
          cases actual
          cases compatible with
          | false => simp at accepted
          | true => exact permitted

def release (state : State) (pointer : Pointer) : State × Result :=
  match resolve state pointer with
  | .error reason => fail state (some pointer.lifetime) reason
  | .ok resource => record { state with resources := replaceResource state.resources { resource with live := false } }
      (some resource.lifetime) .released .released (some (.release state.nextOccurrence resource.lifetime))

inductive Event where
  | allocate (request : OriginRequest)
  | initialization (request : OriginRequest)
  | cast (request : CastRequest)
  | access (request : AccessRequest)
  | release (pointer : Pointer)

abbrev CastOperation := Environment → State → CastRequest → State × Result
abbrev AccessOperation := Environment → State → AccessRequest → State × Result

def dispatch (createCast : CastOperation) (performAccess : AccessOperation)
    (environment : Environment) (state : State) : Event → State × Result
  | .allocate request => allocate environment state request
  | .initialization request => initializeResource environment state request
  | .cast request => createCast environment state request
  | .access request => performAccess environment state request
  | .release pointer => release state pointer

abbrev Step (createCast : CastOperation) (performAccess : AccessOperation)
    (environment : Environment) (state : State) (event : Event) (next : State) : Prop :=
  next = (dispatch createCast performAccess environment state event).1

end CWE.TypedResourceProtocol
