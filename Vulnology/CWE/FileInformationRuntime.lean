import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput

/-! A finite in-memory file system executes actual structural path walks,
single-hop aliases, writes/creation, opens, raw reads and directory listing.
Directory data are actual entry names. Source files contain a small AST; an
include role is witnessed by resolving a real include statement to that source.
This is a symbolic direct-Lean fragment, not a host filesystem or PHP frontend.
Every command either changes the real store/trace or returns its first typed
error while retaining all preceding effects. No unknown path/ACL/alias defaults. -/
namespace CWE.FileInformationRuntime

abbrev Path := List Nat
inductive Token where
  | binding (value : Nat) | emit (value : Nat) | include (path : Path)
  deriving DecidableEq, BEq
inductive Body where
  | directory | data (values : List Nat) | source (code : List Token)
  deriving DecidableEq, BEq
structure Node where
  id : Nat
  parent : Option Nat
  name : Nat
  body : Body
  deriving DecidableEq, BEq
abbrev Store := List Node
inductive Route where | direct | alias (target : Path) deriving DecidableEq
inductive Access where | open | read | list | execute deriving DecidableEq, BEq
inductive Handler where | raw | protectSource deriving DecidableEq
structure Policy where
  routes : List (Path × Route)
  capabilities : List ((Nat × Path × Access) × Bool)
  writable : List (Path × Bool)
  sensitivity : List (Nat × Bool)
  informationAuthorization : List ((Nat × Nat) × Bool)
  containerAuthorization : List ((Nat × Path) × Bool)
  intendedSourceAccess : List ((Nat × Path) × Bool)
  handlers : List (Path × Handler)
  documentRoot : Option (Option Path)
  deriving DecidableEq
inductive Failure where
  | unknownStore | unknownPolicy | unknownActor | unknownPath | ambiguousPath
  | unknownAlias | ambiguousAlias | unsupportedAlias | unknownPermission | ambiguousPermission | denied
  | unknownInformation | ambiguousInformation | unknownAuthorization | ambiguousAuthorization
  | unknownSourceIntent | ambiguousSourceIntent | unknownHandler | ambiguousHandler
  | unknownDocumentRoot | notDirectory | notFile | unknownHandle | ambiguousHandle
  | sourceProtected | unknownInclude | notSource | duplicateName | duplicateNode | sensitiveName | sensitiveOutput
  | executionBudget | notExecutable
  deriving DecidableEq

abbrev require (failure : Failure) (value : Option Value) : Except Failure Value :=
  CheckedInput.require failure value
abbrev unique [BEq Key] (missing ambiguous : Failure) (key : Key)
    (entries : List (Key × Value)) : Except Failure Value :=
  CheckedInput.lookupUnique missing ambiguous key entries
def nodeById (store : Store) (id : Nat) : Except Failure Node :=
  unique .unknownPath .ambiguousPath id (store.map fun node => (node.id, node))
def walk (store : Store) : Node → Path → Except Failure Node
  | node, [] => .ok node
  | node, name :: rest => do
      if node.body != .directory then throw .notDirectory
      let child ← unique .unknownPath .ambiguousPath name
        ((store.filter (fun entry => entry.parent == some node.id)).map fun entry => (entry.name, entry))
      let checked ← nodeById store child.id
      if checked != child then throw .ambiguousPath
      walk store child rest
structure Resolved where
  canonical : Path
  node : Node
  deriving DecidableEq
/-- Reuse the actual path walker without supplying unrelated disclosure policy. -/
def resolveWithRoutes (routes : List (Path × Route)) (store : Store) (path : Path) : Except Failure Resolved := do
  let route ← unique .unknownAlias .ambiguousAlias path routes
  let canonical ← match route with
    | .direct => pure path
    | .alias target => do
        let bound ← unique .unknownAlias .ambiguousAlias target routes
        match bound with
        | .direct => pure target
        | .alias _ => throw .unsupportedAlias
  let root ← nodeById store 0
  if root.parent != none || root.body != .directory then throw .ambiguousPath
  let node ← walk store root canonical
  pure ⟨canonical, node⟩
def resolve (policy : Policy) (store : Store) (path : Path) : Except Failure Resolved :=
  resolveWithRoutes policy.routes store path
def authorizeWith (capabilities : List ((Nat × Path × Access) × Bool)) (actor : Nat) (path : Path) (access : Access) : Except Failure Unit := do
  let allowed ← unique .unknownPermission .ambiguousPermission (actor, path, access) capabilities
  if !allowed then throw .denied

def authorize (policy : Policy) (actor : Nat) (path : Path) (access : Access) : Except Failure Unit :=
  authorizeWith policy.capabilities actor path access
def Token.values : Token → List Nat
  | .binding value | .emit value => [value] | .include path => path
def Body.values : Body → List Nat
  | .directory => [] | .data values => values | .source code => code.flatMap Token.values
def directoryValues (store : Store) (node : Node) : List Nat :=
  (store.filter fun entry => entry.parent == some node.id).map Node.name
def contents (store : Store) (node : Node) : List Nat :=
  match node.body with | .directory => directoryValues store node | body => body.values
def validateValues (policy : Policy) (actor : Nat) : List Nat → Except Failure Unit
  | [] => .ok ()
  | value :: rest =>
      match unique .unknownInformation .ambiguousInformation value policy.sensitivity with
      | .error reason => .error reason
      | .ok _ =>
          match unique .unknownAuthorization .ambiguousAuthorization (actor, value) policy.informationAuthorization with
          | .error reason => .error reason
          | .ok _ => validateValues policy actor rest
def validateContainer (policy : Policy) (actor : Nat) (path : Path) : Except Failure Unit := do
  let _ ← unique .unknownAuthorization .ambiguousAuthorization (actor, path) policy.containerAuthorization
  let _ ← unique .unknownSourceIntent .ambiguousSourceIntent (actor, path) policy.intendedSourceAccess
/-- Unknown entries are rejected by validateValues before this projection.
This Boolean recognizes only a proved public decision; it never supplies a
default authorization decision. -/
def knownPublic (policy : Policy) (value : Nat) : Bool :=
  match unique .unknownInformation .ambiguousInformation value policy.sensitivity with
  | .ok false => true | _ => false
def knownSensitive (policy : Policy) (value : Nat) : Bool :=
  match unique .unknownInformation .ambiguousInformation value policy.sensitivity with
  | .ok true => true | _ => false
def cleanValues (policy : Policy) (values : List Nat) : List Nat :=
  values.filter (knownPublic policy)
def cleanBody (policy : Policy) : Body → Body
  | .directory => .directory | .data values => .data (cleanValues policy values)
  | .source code => .source (code.filter fun token => token.values.all fun value =>
      knownPublic policy value)
structure Artifact where
  path : Path
  body : Body
  values : List Nat
  deriving DecidableEq
def artifact (store : Store) (resolved : Resolved) : Artifact :=
  ⟨resolved.canonical, resolved.node.body, contents store resolved.node⟩
/-- Execution builds a private buffer. No emit token performs external I/O;
only a successful complete command commits an executed event. This finite
evaluation budget is not an environmental resource allowance. -/
def renderWithRoutes (routes : List (Path × Route)) (store : Store) : Nat → List Token → Except Failure (List Nat)
  | 0, _ => .error .executionBudget
  | budget + 1, code => code.foldlM (fun buffer token => do
      let values ← match token with
        | .binding _ => pure []
        | .emit value => pure [value]
        | .include path => do
            let target ← resolveWithRoutes routes store path
            match target.node.body with
            | .source nested => renderWithRoutes routes store budget nested
            | _ => throw .notSource
      pure (buffer ++ values)) []
def render (policy : Policy) (store : Store) (budget : Nat) (code : List Token) : Except Failure (List Nat) :=
  renderWithRoutes policy.routes store budget code
structure Handle where
  number : Nat
  path : Path
  node : Nat
  deriving DecidableEq
inductive Availability where
  | available | blocked (reason : Failure)
  deriving DecidableEq
inductive Event where
  | placed (artifact : Artifact) (snapshot : Store) (availability : Availability) (underRoot : Bool) | opened (handle : Handle)
  | read (actor : Nat) (artifact : Artifact) | listed (actor : Nat) (artifact : Artifact)
  | executed (actor : Nat) (path : Path) (output : List Nat)
  | included (target : Path) | failed (reason : Failure)
  deriving DecidableEq
structure State where
  store : Store
  handles : List Handle
  trace : List Event
  deriving DecidableEq
inductive Command where
  | write (path : Path) (body : Body)
  | create (directory : Path) (name id : Nat) (body : Body)
  | open (path : Path) (handle : Nat)
  | read (handle : Nat) | list (handle : Nat)
  | execute (handle budget : Nat)
  | include (importer target : Path)
  deriving DecidableEq

def rawReadWith (capabilities : List ((Nat × Path × Access) × Bool))
    (handlers : List (Path × Handler)) (actor : Nat) (store : Store) (resolved : Resolved) : Except Failure Artifact := do
  authorizeWith capabilities actor resolved.canonical .open
  authorizeWith capabilities actor resolved.canonical .read
  match resolved.node.body with
  | .directory => throw .notFile
  | .data _ => pure (artifact store resolved)
  | .source _ =>
      let handler ← unique .unknownHandler .ambiguousHandler resolved.canonical handlers
      match handler with | .raw => pure (artifact store resolved) | .protectSource => throw .sourceProtected

def rawRead (policy : Policy) (actor : Nat) (store : Store) (resolved : Resolved) : Except Failure Artifact :=
  rawReadWith policy.capabilities policy.handlers actor store resolved
def rawListWith (capabilities : List ((Nat × Path × Access) × Bool)) (actor : Nat) (store : Store) (resolved : Resolved) : Except Failure Artifact := do
  authorizeWith capabilities actor resolved.canonical .open
  authorizeWith capabilities actor resolved.canonical .list
  if resolved.node.body != .directory then throw .notDirectory
  let values := directoryValues store resolved.node
  if values.eraseDups != values then throw .ambiguousPath
  pure (artifact store resolved)

def rawList (policy : Policy) (actor : Nat) (store : Store) (resolved : Resolved) : Except Failure Artifact :=
  rawListWith policy.capabilities actor store resolved
def view (policy : Policy) (actor : Nat) (store : Store) (resolved : Resolved) : Except Failure Artifact :=
  match resolved.node.body with
  | .directory => rawList policy actor store resolved
  | _ => rawRead policy actor store resolved
/-- Only explicit policy denial or a configured source handler is known
inaccessibility. Every unknown/malformed capability error propagates. -/
def assess (policy : Policy) (actor : Nat) (store : Store) (target : Resolved) : Except Failure Availability :=
  match view policy actor store target with
  | .ok _ => .ok .available
  | .error .denied => .ok (.blocked .denied)
  | .error .sourceProtected => .ok (.blocked .sourceProtected)
  | .error reason => .error reason
def underRoot (policy : Policy) (store : Store) (target : Resolved) : Except Failure Bool := do
  let approved ← require .unknownDocumentRoot policy.documentRoot
  match approved with
  | none => pure false
  | some path =>
      let root ← resolve policy store path
      if root.node.body != .directory then throw .notDirectory
      let suffix := target.canonical.drop root.canonical.length
      if root.canonical ++ suffix != target.canonical then return false
      let reached ← walk store root.node suffix
      pure (reached == target.node)
def held (state : State) (number : Nat) : Except Failure Resolved := do
  let handle ← unique .unknownHandle .ambiguousHandle number (state.handles.map fun h => (h.number, h))
  let node ← nodeById state.store handle.node
  pure ⟨handle.path, node⟩
def replace (store : Store) (id : Nat) (body : Body) : Store :=
  store.map fun node => if node.id == id then {node with body := body} else node
/-- Product writability remains distinct from an actor's intended authority. -/
def permissionToWriteWith (writable : List (Path × Bool)) (path : Path) : Except Failure Unit := do
  let allowed ← unique .unknownPermission .ambiguousPermission path writable
  if !allowed then throw .denied
def permissionToWrite (policy : Policy) (path : Path) : Except Failure Unit :=
  permissionToWriteWith policy.writable path

def perform (scrub : Bool) (policy : Policy) (actor : Nat) (state : State) (command : Command) : Except Failure State := do
  match command with
  | .write path body =>
      let target ← resolve policy state.store path
      if target.node.body == .directory || body == .directory then throw .notFile
      permissionToWrite policy target.canonical
      validateContainer policy actor target.canonical
      validateValues policy actor body.values
      let body := if scrub then cleanBody policy body else body
      let store := replace state.store target.node.id body
      let target := {target with node := {target.node with body := body}}
      let placed := artifact store target
      let availability ← assess policy actor store target
      let under ← underRoot policy store target
      pure {state with store := store, trace := [.placed placed store availability under]}
  | .create path name id body =>
      let directory ← resolve policy state.store path
      if directory.node.body != .directory then throw .notDirectory
      permissionToWrite policy directory.canonical
      validateContainer policy actor directory.canonical
      validateContainer policy actor (directory.canonical ++ [name])
      validateValues policy actor (name :: body.values)
      validateValues policy actor (directoryValues state.store directory.node)
      if (state.store.any fun node => node.id == id) then throw .duplicateNode
      if (directoryValues state.store directory.node).contains name then throw .duplicateName
      if scrub && !(name :: directoryValues state.store directory.node).all
          (fun value => knownPublic policy value) then
        throw .sensitiveName
      let body := if scrub then cleanBody policy body else body
      let node : Node := ⟨id, some directory.node.id, name, body⟩
      let store := state.store ++ [node]
      let created := artifact store ⟨directory.canonical ++ [name], node⟩
      let listing := artifact store directory
      let child : Resolved := ⟨directory.canonical ++ [name], node⟩
      let _ ← resolve policy store child.canonical
      let childAccess ← assess policy actor store child
      let directoryAccess ← assess policy actor store directory
      let childUnder ← underRoot policy store child
      let directoryUnder ← underRoot policy store directory
      pure {state with store := store, trace := [.placed created store childAccess childUnder,
        .placed listing store directoryAccess directoryUnder]}
  | .open path number =>
      let target ← resolve policy state.store path
      authorize policy actor target.canonical .open
      if state.handles.any (fun handle => handle.number == number) then throw .ambiguousHandle
      let handle : Handle := ⟨number, target.canonical, target.node.id⟩
      pure {state with handles := state.handles ++ [handle], trace := [.opened handle]}
  | .read number =>
      let target ← held state number
      let obtained ← rawRead policy actor state.store target
      validateContainer policy actor target.canonical
      validateValues policy actor obtained.values
      pure {state with trace := [.read actor obtained]}
  | .list number =>
      let target ← held state number
      let obtained ← rawList policy actor state.store target
      validateContainer policy actor target.canonical
      validateValues policy actor obtained.values
      pure {state with trace := [.listed actor obtained]}
  | .execute number budget =>
      let target ← held state number
      authorize policy actor target.canonical .open
      authorize policy actor target.canonical .execute
      let handler ← unique .unknownHandler .ambiguousHandler target.canonical policy.handlers
      match handler, target.node.body with
      | .protectSource, .source code =>
          let output ← render policy state.store budget code
          pure {state with trace := [.executed actor target.canonical output]}
      | .raw, _ => throw .notExecutable
      | _, _ => throw .notSource
  | .include importer target =>
      let source ← resolve policy state.store importer
      let included ← resolve policy state.store target
      match source.node.body, included.node.body with
      | .source code, .source _ =>
          if !code.contains (.include target) then throw .unknownInclude
          pure {state with trace := [.included included.canonical]}
      | _, _ => throw .notSource

/-- A public-content guard is shared by writes, raw source reads and listings.
Each command is atomic. Prior commands are never rolled back on rejection. -/
def eventPublic (policy : Policy) : Event → Bool
  | .placed artifact _ _ _ | .read _ artifact | .listed _ artifact =>
      artifact.values.all (knownPublic policy)
  | .executed _ _ output => output.all (knownPublic policy)
  | _ => true
def validateEvents (policy : Policy) (actor : Nat) : List Event → Except Failure Unit
  | [] => .ok ()
  | event :: rest =>
      let checked := match event with
        | .placed artifact _ _ _ | .read _ artifact | .listed _ artifact =>
            validateValues policy actor artifact.values
        | .executed _ _ output => validateValues policy actor output
        | _ => .ok ()
      match checked with
      | .error reason => .error reason
      | .ok _ => validateEvents policy actor rest
def step (scrub : Bool) (policy : Policy) (actor : Nat) (state : State) (command : Command) : Except Failure State :=
  match perform scrub policy actor state command with
  | .error reason => .error reason
  | .ok next =>
      match validateEvents policy actor next.trace with
      | .error reason => .error reason
      | .ok _ =>
          if scrub && !next.trace.all (eventPublic policy) then .error .sensitiveOutput
          else .ok {next with trace := state.trace ++ next.trace}

inductive Outcome where | done | error (reason : Failure) deriving DecidableEq
structure Result where
  state : State
  outcome : Outcome
  deriving DecidableEq
def run (scrub : Bool) (policy : Policy) (actor : Nat) : State → List Command → Result
  | state, [] => ⟨state, .done⟩
  | state, command :: rest =>
      match step scrub policy actor state command with
      | .error reason => ⟨{state with trace := state.trace ++ [.failed reason]}, .error reason⟩
      | .ok next => run scrub policy actor next rest
structure Request where
  occurrence : Nat
  store : Option Store
  policy : Option Policy
  actor : Option Nat
  commands : List Command
  deriving DecidableEq
def initial (store : Store) : State := ⟨store, [], []⟩
def initialFailure (store : Store) (reason : Failure) : Result :=
  ⟨{initial store with trace := [.failed reason]}, .error reason⟩
def evaluate (scrub : Bool) (request : Request) : Result :=
  match request.store, request.policy, request.actor with
  | none, _, _ => initialFailure [] .unknownStore
  | some store, none, _ => initialFailure store .unknownPolicy
  | some store, some _, none => initialFailure store .unknownActor
  | some store, some policy, some actor => run scrub policy actor (initial store) request.commands

inductive SummaryEvent where
  | placed (availability : Availability) | opened | read | listed | included | executed
  | failed (reason : Failure)
  deriving DecidableEq
def summarizeEvent : Event → SummaryEvent
  | .placed _ _ availability _ => .placed availability
  | .opened _ => .opened | .read _ _ => .read | .listed _ _ => .listed
  | .executed _ _ _ => .executed
  | .included _ => .included | .failed reason => .failed reason
structure Summary where
  outcome : Outcome
  events : List SummaryEvent
  deriving DecidableEq
def summarize (result : Result) : Summary :=
  ⟨result.outcome, result.state.trace.map summarizeEvent⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Request → Result) (request : Request) (history : List Audit) : Result × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.FileInformationRuntime
