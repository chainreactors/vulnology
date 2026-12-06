import Vulnology.CWE.EntityRelianceCore
import Vulnology.CWE.FunctionEvolutionCore

/-! A closed, two-element enumeration interpreter. Its fixed program actually
consumes a function/data-structure result. Complete platform specifications,
deployment scope, guarantees and API lifecycle are trusted observations, not
editable request fields. Known missing functions and unknown observations have
different representations. Every failure is retained in a redacted audit. -/
namespace CWE.EntityBehaviorProtocol

inductive Platform where
  | oldVersion | newVersion
  deriving DecidableEq

inductive Function where
  | enumerate | legacy
  deriving DecidableEq

inductive Entity where
  | api (function : Function) | dataStructure
  deriving DecidableEq

inductive Implementation where
  | ascending | descending | missing
  deriving DecidableEq

structure Specification where
  implementation : Implementation
  obsolete : Bool
  deriving DecidableEq

structure Environment where
  current : Platform
  deployments : List Platform
  specifications : Platform → Entity → Option Specification
  minimumGuaranteed : Entity → Option Bool

structure Request where
  occurrence : Nat
  first : Option Nat
  second : Option Nat

inductive Strategy where
  | head | sorted
  deriving DecidableEq

inductive Program where
  | use (entity : Entity) (strategy : Strategy)
  | constant (value : Nat) | deny
  deriving DecidableEq

inductive Failure where
  | unknownEnvironment | currentOutsideDeployment | unknownSpecification
  | unknownGuarantee | inconsistentGuarantee | unavailableFunction
  | missingFirst | missingSecond | denied
  deriving DecidableEq

structure Receipt where
  occurrence : Nat
  platform : Platform
  entity : Entity
  strategy : Strategy
  first : Nat
  second : Nat
  enumerated : Nat × Nat
  value : Nat
  deriving DecidableEq

inductive Result where
  | used (receipt : Receipt) | number (value : Nat) | error (reason : Failure)
  deriving DecidableEq

def checkSpecifications (environment : Environment) (entity : Entity) (guaranteed : Bool) :
    List Platform → Except Failure Unit
  | [] => .ok ()
  | platform :: rest => match environment.specifications platform entity with
    | none => .error .unknownSpecification
    | some specification =>
      if guaranteed && specification.implementation != .ascending then .error .inconsistentGuarantee
      else checkSpecifications environment entity guaranteed rest

def checkEnvironment (environment : Environment) (entity : Entity) : Except Failure Unit := do
  if environment.current ∈ environment.deployments then pure ()
  else throw .currentOutsideDeployment
  match environment.minimumGuaranteed entity with
  | none => throw .unknownGuarantee
  | some guaranteed => checkSpecifications environment entity guaranteed environment.deployments

def enumerate (implementation : Implementation) (first second : Nat) : Except Failure (Nat × Nat) :=
  match implementation with
  | .ascending => .ok (min first second, max first second)
  | .descending => .ok (max first second, min first second)
  | .missing => .error .unavailableFunction

def consume (strategy : Strategy) (items : Nat × Nat) : Nat :=
  match strategy with
  | .head => items.1
  | .sorted => min items.1 items.2

def useEntity (environment : Environment) (entity : Entity) (strategy : Strategy)
    (request : Request) : Result :=
  match checkEnvironment environment entity with
  | .error reason => .error reason
  | .ok () => match environment.specifications environment.current entity with
    | none => .error .unknownSpecification
    | some specification => match request.first with
      | none => .error .missingFirst
      | some first => match request.second with
        | none => .error .missingSecond
        | some second => match enumerate specification.implementation first second with
          | .error reason => .error reason
          | .ok items => .used ⟨request.occurrence, environment.current, entity, strategy,
              first, second, items, consume strategy items⟩

def run (program : Program) (available : Option Environment) (request : Request) : Result :=
  match program with
  | .constant value => .number value
  | .deny => .error .denied
  | .use entity strategy => match available with
    | none => .error .unknownEnvironment
    | some environment => useEntity environment entity strategy request

inductive AuditOutcome where
  | used (entity : Entity) (strategy : Strategy)
  | number | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

def outcome : Result → AuditOutcome
  | .used receipt => .used receipt.entity receipt.strategy
  | .number _ => .number
  | .error reason => .error reason

abbrev Operation := Option Environment → Request → Result

def execute (operation : Operation) (environment : Option Environment) (request : Request)
    (history : List Audit) : Result × List Audit :=
  let result := operation environment request
  (result, history ++ [⟨request.occurrence, outcome result⟩])

inductive Property where
  | minimumFirst
  deriving DecidableEq

def relianceModel (program : Program) (environment : Environment) (request : Request) :
    EntityReliance Unit Entity Strategy Environment Receipt Property where
  inScope := fun _ => True
  uses := fun _ entity strategy observed receipt => observed = environment ∧
    run program (some observed) request = .used receipt ∧
      receipt.entity = entity ∧ receipt.strategy = strategy
  relies := fun _ entity strategy _ _ _ => program = .use entity strategy ∧ strategy = .head
  guaranteed := fun entity _ observed _ => observed.minimumGuaranteed entity = some true

def functionUse (program : Program) (environment : Environment) (request : Request) :
    FunctionUse Unit Function Strategy Environment Receipt where
  contract := {
    admissible := fun _ _ => True
    environment := fun _ _ observed => observed = environment
    executes := fun function strategy observed receipt =>
      run (.use (.api function) strategy) (some observed) request = .used receipt
    safe := fun _ _ _ receipt => receipt.value = min receipt.first receipt.second }
  inScope := fun _ => True
  invokes := fun _ function strategy observed receipt =>
    run program (some observed) request = .used receipt ∧
      receipt.entity = .api function ∧ receipt.strategy = strategy

def evolutionModel (program : Program) (environment : Environment) (request : Request) :
    FunctionEvolution Unit Function Strategy Environment Receipt Platform (Option Implementation) where
  use := functionUse program environment request
  platform := fun observed => observed.current
  deployment := fun _ platform => platform ∈ environment.deployments
  implementation := fun function platform =>
    (environment.specifications platform (.api function)).map Specification.implementation
  obsolete := fun function platform =>
    ∃ specification, environment.specifications platform (.api function) = some specification ∧
      specification.obsolete = true

theorem sorted_no_reliance (entity environment request) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel (.use entity .sorted) environment request) () := by
  rintro ⟨_, _, _, _, _, _, _, ⟨equal, head⟩, _⟩
  cases equal
  cases head

theorem noActualUse_no_reliance (program environment request)
    (absent : ∀ receipt, run program (some environment) request ≠ .used receipt) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel program environment request) () := by
  rintro ⟨_, _, _, observed, receipt, _, ⟨equal, used, _⟩, _⟩
  subst observed
  exact absent receipt used

theorem noActualUse_no_function_evolution (program environment request)
    (absent : ∀ receipt, run program (some environment) request ≠ .used receipt) :
    ¬ UseOfFunctionWithInconsistentImplementations (evolutionModel program environment request) () ∧
    ¬ UseOfObsoleteFunction (evolutionModel program environment request) () := by
  constructor
  · rintro ⟨_, _, _, observed, receipt, ⟨⟨used, _⟩, equal, _⟩, _⟩
    change observed = environment at equal
    subst observed
    exact absent receipt used
  · rintro ⟨_, _, _, observed, receipt, ⟨⟨used, _⟩, equal, _⟩, _⟩
    change observed = environment at equal
    subst observed
    exact absent receipt used

theorem pinnedGuarantee_no_reliance (program environment request)
    (guaranteed : ∀ entity, environment.minimumGuaranteed entity = some true) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel program environment request) () := by
  apply guaranteedActualReliance_excludes_758
  intro entity _ observed _ _ used _
  rcases used with ⟨equal, _⟩
  subst observed
  exact guaranteed entity

theorem singletonDeployment_no_inconsistency (program environment request)
    (single : environment.deployments = [environment.current]) :
    ¬ UseOfFunctionWithInconsistentImplementations (evolutionModel program environment request) () := by
  apply consistentDeployment_excludes_474
  intro function first second a b
  change first ∈ environment.deployments at a
  change second ∈ environment.deployments at b
  rw [single] at a b
  simp only [List.mem_singleton] at a b
  rw [a, b]

theorem currentSpecification_no_obsolete (program environment request)
    (current : ∀ function specification,
      environment.specifications environment.current (.api function) = some specification →
      specification.obsolete = false) :
    ¬ UseOfObsoleteFunction (evolutionModel program environment request) () := by
  apply currentFunctions_exclude_477
  intro function strategy observed receipt invoked
  rcases invoked with ⟨_, equal, _⟩
  change observed = environment at equal
  subst observed
  rintro ⟨specification, known, deprecated⟩
  have fresh := current function specification known
  rw [fresh] at deprecated
  cases deprecated

theorem execute_audit (operation environment request history) :
    (execute operation environment request history).2 = history ++
      [⟨request.occurrence, outcome (execute operation environment request history).1⟩] := rfl

end CWE.EntityBehaviorProtocol
