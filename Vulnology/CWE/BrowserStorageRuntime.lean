import Vulnology.CWE.BrowserStorageModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.DataCarrierOperations
import Vulnology.CWE.CookieSecurityProtocol

/-! Closed typed HTTP/browser fragment. The content and carrier interpreters
are reused unchanged. Cache-Control and cookie lifetime support only the
explicit cases below; this is not a byte/header/date parser or host browser.
Entry writes are atomic; earlier committed entries survive the first error. -/
namespace CWE.BrowserStorageRuntime

abbrev Carrier := DataProtectionProtocol.Carrier
abbrev Attributes := CookieSecurityProtocol.Attributes
abbrev Context := CookieSecurityProtocol.Context
inductive Reuse where | revalidate | fresh (seconds : Nat) deriving DecidableEq
structure Extent where
  store : Bool
  shared : Bool
  reuse : Reuse
  deriving DecidableEq
inductive Directive where
  | noStore | noCache | privateCache | publicCache | maxAge (seconds : Nat) | unsupported
  deriving DecidableEq
inductive Expiration where | maxAge (seconds : Int) | expires (time : Nat) | unsupported deriving DecidableEq
inductive Lifetime where | session | persistent (expiresAt : Nat) | delete deriving DecidableEq
abbrev Representation := DataProtectionProtocol.Representation
inductive Component where | page | field (id : Nat) deriving DecidableEq
structure Requirement where
  allowStorage : Bool
  allowShared : Bool
  requireRevalidation : Bool
  maximumAge : Nat
  deriving DecidableEq
structure Field where
  id : Nat
  expression : InformationExposureRuntime.Expr
  deriving DecidableEq
structure PageSource where
  id : Nat
  values : List (Nat × Nat)
  body : InformationExposureRuntime.Expr
  fields : List Field
  headers : Option (List Directive)
  representation : Option Representation
  deriving DecidableEq
structure CookieSource where
  request : Nat
  cookie : Nat
  context : Context
  values : List (Nat × Nat)
  expression : InformationExposureRuntime.Expr
  attributes : Option Attributes
  expiration : Option (List Expiration)
  representation : Option Representation
  deriving DecidableEq
structure Policy where
  sensitivity : Option (List (Nat × Bool))
  requirements : Option (List ((Nat × Component) × Requirement))
  actors : Option (List Nat)
  spheres : Option (List (Nat × Nat))
  intended : Option (List (Nat × Nat))
  access : Option (List ((Nat × Nat) × Bool))
  browserDefault : Option Extent
  transport : Option Bool
  knownKeys : Option (List (Nat × Nat))
  now : Option Nat
  capacity : Option Nat
  deriving DecidableEq
inductive Failure where
  | content (reason : InformationExposureRuntime.Failure)
  | unknownPolicy | unknownHeaders | unsupportedPolicy | ambiguousDirective | conflictingScope
  | unknownRequirement | ambiguousRequirement | duplicateField
  | unknownRepresentation | unknownAttributes | unknownExpiration | unsupportedExpiration | ambiguousExpiration
  | unknownClock | unsupportedCookieContent | setterFailed
  | unknownActors | duplicateActor | unknownActor | ambiguousActor | unknownSphere | ambiguousSphere | unknownIntended | ambiguousIntended
  | unknownAccess | ambiguousAccess | denied | unknownBrowserDefault
  | unknownTransport | transportFailed | unknownWriter | writerFull | duplicateResource
  | missingResponse | ambiguousResponse | missingPacket | ambiguousPacket | notReceived
  | missingEntry | ambiguousEntry | wrongKind | privateCache | notStored
  | revalidationRequired | unknownRevalidation | revalidationFailed | expired
  | unknownKeys | notRead | inappropriatePolicy | sensitiveOutsideCache | sensitivePersistentCookie
  deriving DecidableEq
instance {Value : Type} [DecidableEq Value] : DecidableEq (Except Failure Value) := fun left right =>
  match left,right with
  | .ok left,.ok right =>
      if same : left = right then isTrue (congrArg Except.ok same)
      else isFalse (fun sameResult => same (Except.ok.inj sameResult))
  | .error left,.error right =>
      if same : left = right then isTrue (congrArg Except.error same)
      else isFalse (fun sameResult => same (Except.error.inj sameResult))
  | .ok _,.error _ => isFalse (fun same => Except.noConfusion same)
  | .error _,.ok _ => isFalse (fun same => Except.noConfusion same)

abbrev require {Value : Type} (reason : Failure) : Option Value → Except Failure Value := CheckedInput.require reason
abbrev lookup {Key Value : Type} [BEq Key] (missing ambiguous : Failure) (key : Key) (entries : List (Key × Value)) : Except Failure Value :=
  CheckedInput.lookupUnique missing ambiguous key entries

def classify (policy : Policy) (information : Nat) : Except Failure Bool := do
  let entries ← require (.content .unknownSensitivity) policy.sensitivity
  lookup (.content .unknownSensitivity) (.content .ambiguousSensitivity) information entries

/-- Semantic projection, not decoding: a sealed carrier still carries its
original information even when the independent recovery relation is false. -/
abbrev represented := DataProtectionProtocol.Carrier.information
abbrev represent := DataProtectionProtocol.represent

def render (policy : Policy) (occurrence : Nat) (values : List (Nat × Nat))
    (expression : InformationExposureRuntime.Expr) : Except Failure (List Nat) := do
  let request : InformationExposureRuntime.Request :=
    ⟨occurrence,some values,policy.sensitivity,none,none,some none,some .message,none,none,[]⟩
  let prepared ← (InformationExposureRuntime.prepare ⟨expression,false⟩ request).mapError Failure.content
  pure (InformationExposureRuntime.build false prepared request).artifact.content

def policyExtent (headers : Option (List Directive)) : Except Failure (Option Extent) := do
  let directives ← require .unknownHeaders headers
  if Directive.unsupported ∈ directives then throw .unsupportedPolicy
  let ages := directives.filterMap (fun directive => match directive with | .maxAge age => some age | _ => none)
  if directives.eraseDups.length != directives.length || ages.length > 1 then throw .ambiguousDirective
  if Directive.privateCache ∈ directives ∧ Directive.publicCache ∈ directives then throw .conflictingScope
  let shared := !decide (Directive.privateCache ∈ directives)
  if Directive.noStore ∈ directives then return some ⟨false,shared,.revalidate⟩
  if Directive.noCache ∈ directives then return some ⟨true,shared,.revalidate⟩
  match ages with
  | [age] => pure (some ⟨true,shared,.fresh age⟩)
  | [] => if directives.isEmpty then pure none else throw .unsupportedPolicy
  | _ => throw .ambiguousDirective

def adequate (requirement : Requirement) (extent : Extent) : Bool :=
  (!extent.store || requirement.allowStorage) &&
  (!extent.shared || requirement.allowShared || !extent.store) &&
  match extent.reuse with
  | .revalidate => true
  | .fresh age => !extent.store || (!requirement.requireRevalidation && decide (age ≤ requirement.maximumAge))

def lifetime (now : Option Nat) (configuration : Option (List Expiration)) : Except Failure Lifetime := do
  let entries ← require .unknownExpiration configuration
  if .unsupported ∈ entries then throw .unsupportedExpiration
  let ages := entries.filterMap (fun entry => match entry with | .maxAge age => some age | _ => none)
  let expires := entries.filterMap (fun entry => match entry with | .expires time => some time | _ => none)
  if ages.length > 1 || expires.length > 1 then throw .ambiguousExpiration
  match ages with
  | [age] =>
      if age ≤ 0 then pure .delete
      else
        let time ← require .unknownClock now
        pure (.persistent (time + age.toNat))
  | [] => match expires with
      | [] => pure .session
      | [expiresAt] =>
          let time ← require .unknownClock now
          pure (if expiresAt ≤ time then .delete else .persistent expiresAt)
      | _ => throw .ambiguousExpiration
  | _ => throw .ambiguousExpiration

structure Part where
  component : Component
  payload : List Carrier
  requirement : Requirement
  deriving DecidableEq
structure Response where
  id : Nat
  page : Nat
  parts : List Part
  policy : Option Extent
  deriving DecidableEq

def partPermitted (response : Response) (part : Part) : Bool :=
  match response.policy with | none => false | some extent => adequate part.requirement extent

def renderPart (policy : Policy) (version : Nat) (source : PageSource)
    (requirements : List ((Nat × Component) × Requirement)) (representation : Representation)
    (input : Component × InformationExposureRuntime.Expr) : Except Failure Part := do
  let requirement ← lookup .unknownRequirement .ambiguousRequirement (source.id,input.1) requirements
  let values ← render policy version source.values input.2
  pure ⟨input.1,values.map (represent representation),requirement⟩

def validateFields (source : PageSource) : Except Failure Unit :=
  let ids := source.fields.map Field.id
  if ids.eraseDups.length != ids.length then .error .duplicateField else .ok ()

def response (policy : Policy) (version : Nat) (source : PageSource) : Except Failure Response := do
  let extent ← policyExtent source.headers
  let representation ← require .unknownRepresentation source.representation
  let requirements ← require .unknownRequirement policy.requirements
  validateFields source
  let components := (Component.page,source.body) :: source.fields.map (fun field => (.field field.id,field.expression))
  let parts ← components.mapM (renderPart policy version source requirements representation)
  pure ⟨version,source.id,parts,extent⟩

structure Packet where
  id : Nat
  setter : CookieSecurityProtocol.UnboundOutput
  payload : Carrier
  lifetime : Lifetime
  deriving DecidableEq

def cookie (protect : Bool) (policy : Policy) (now : Option Nat) (version : Nat)
    (source : CookieSource) : Except Failure Packet := do
  let values ← render policy version source.values source.expression
  let information ← match values with | [value] => pure value | _ => throw .unsupportedCookieContent
  let sensitive ← classify policy information
  let attributes ← require .unknownAttributes source.attributes
  let representation ← require .unknownRepresentation source.representation
  let configured ← lifetime now source.expiration
  let selected := match configured with
    | .persistent _ => if protect && sensitive then Lifetime.session else configured
    | .session | .delete => configured
  let request : CookieSecurityProtocol.Request :=
    ⟨source.request,source.cookie,source.context,information,sensitive,
      ⟨some attributes.secure,some attributes.httpOnly,some attributes.sameSite⟩⟩
  match CookieSecurityProtocol.emit request attributes with
  | .error _ => throw .setterFailed
  | .set output => pure ⟨version,
      ⟨source.request,source.cookie,source.context.id,output.information,some output.attributes⟩,
      represent representation information,selected⟩

structure Reader where
  actor : Nat
  sphere : Nat
  allowed : Bool
  deriving DecidableEq
structure Stored where
  id : Nat
  version : Nat
  payload : List Carrier
  deriving DecidableEq
structure Cache extends Stored where
  response : Response
  intended : Nat
  readers : List Reader
  disk : Bool
  extent : Extent
  freshUntil : Option Nat
  validated : Bool
  deriving DecidableEq
structure Cookie extends Stored where
  packet : Packet
  disk : Bool
  expiresAt : Option Nat
  deriving DecidableEq
inductive Entry where | cache (value : Cache) | cookie (value : Cookie) deriving DecidableEq

def Entry.stored : Entry → Stored
  | .cache storedCache => Cache.toStored storedCache
  | .cookie storedCookie => Cookie.toStored storedCookie
inductive Target where | cache (id : Nat) | cookie (id : Nat) deriving DecidableEq

def Target.id : Target → Nat | .cache id | .cookie id => id

def readers (policy : Policy) (id : Nat) : Except Failure (Nat × List Reader) := do
  let intended ← require .unknownIntended policy.intended
  let intended ← lookup .unknownIntended .ambiguousIntended id intended
  let actors ← require .unknownActors policy.actors
  if actors.eraseDups.length != actors.length then throw .duplicateActor
  let spheres ← require .unknownSphere policy.spheres
  let access ← require .unknownAccess policy.access
  let readers ← actors.mapM fun actor => do
    let sphere ← lookup .unknownSphere .ambiguousSphere actor spheres
    let allowed ← lookup .unknownAccess .ambiguousAccess (actor,id) access
    pure ⟨actor,sphere,allowed⟩
  pure (intended,readers)

def sensitivePayload (policy : Policy) (payload : List Carrier) : Bool :=
  payload.any (fun carrier => decide (classify policy (represented carrier) = .ok true))
def outsideReadable (cache : Cache) : Bool :=
  cache.readers.any (fun reader => reader.allowed && decide (reader.sphere ≠ cache.intended))
def unsafeCache (policy : Policy) (cache : Cache) : Bool := sensitivePayload policy cache.payload && outsideReadable cache
def unsafeCookie (policy : Policy) (cookie : Cookie) : Bool := cookie.disk && sensitivePayload policy cookie.payload
inductive Operation where
  | respond | issue | deliverPage | deliverCookie | cache | storeCookie | writeCache | read | recover | revalidate | reuse | restart | clock
  deriving DecidableEq
inductive Event where
  | attempt (operation : Operation)
  | responded (response : Response) | issued (packet : Packet)
  | receivedPage (response : Nat) | receivedCookie (packet : Nat)
  | cacheStored (cache : Cache) | cookieStored (cookie : Cookie)
  | noStore | deleted (id : Nat) | restarted | clock (time : Nat)
  | revalidated (id : Nat)
  | read (target : Target) (version actor : Nat) (payload : List Carrier)
  | recovered (target : Target) (actor : Nat) (values : List Nat)
  | failed (reason : Failure)
  deriving DecidableEq

def permitted (policy : Policy) : Event → Bool
  | .responded response => response.parts.all (partPermitted response)
  | .cacheStored cache => !unsafeCache policy cache
  | .cookieStored cookie => !unsafeCookie policy cookie
  | _ => true

def checkEvents (protect : Bool) (policy : Policy) : List Event → Except Failure Unit
  | [] => .ok ()
  | event :: rest =>
      if protect && !permitted policy event then
        match event with
        | .responded _ => .error .inappropriatePolicy
        | .cacheStored _ => .error .sensitiveOutsideCache
        | .cookieStored _ => .error .sensitivePersistentCookie
        | _ => .error .inappropriatePolicy
      else checkEvents protect policy rest

structure State where
  version : Nat
  responses : List Response
  packets : List Packet
  receivedPages : List Nat
  receivedCookies : List Nat
  entries : List Entry
  now : Option Nat
  /-- Remaining whole-entry write credits; deleting an entry does not mint new credits. -/
  capacity : Option Nat
  trace : List Event
  deriving DecidableEq

def initial (policy : Policy) : State := ⟨0,[],[],[],[],[],policy.now,policy.capacity,[]⟩
def entry (state : State) (target : Target) : Except Failure Entry := do
  let found ← lookup .missingEntry .ambiguousEntry target.id (state.entries.map (fun entry => (entry.stored.id,entry)))
  match target,found with
  | .cache _,.cache _ | .cookie _,.cookie _ => pure found
  | _,_ => throw .wrongKind

def commit (state : State) (value : Entry) : Except Failure State := do
  if state.entries.any (fun current => current.stored.id == value.stored.id) then throw .duplicateResource
  let capacity ← require .unknownWriter state.capacity
  if capacity = 0 then throw .writerFull
  let event := match value with | .cache cache => Event.cacheStored cache | .cookie cookie => .cookieStored cookie
  pure {state with entries := state.entries ++ [value],capacity := some (capacity-1),trace := state.trace ++ [event]}

def effectiveExtent (policy : Policy) (response : Response) : Except Failure Extent :=
  match response.policy with
  | some extent => .ok extent
  | none => require .unknownBrowserDefault policy.browserDefault

def cache (policy : Policy) (state : State) (responseId resource : Nat) (shared disk : Bool) : Except Failure State := do
  let response ← lookup .missingResponse .ambiguousResponse responseId (state.responses.map (fun response => (response.id,response)))
  if responseId ∉ state.receivedPages then throw .notReceived
  let extent ← effectiveExtent policy response
  if !extent.store then return {state with trace := state.trace ++ [.noStore]}
  if shared && !extent.shared then throw .privateCache
  let (intended,readers) ← readers policy resource
  let expiresAt ← match extent.reuse with
    | .revalidate => pure none
    | .fresh age => do
        let now ← require .unknownClock state.now
        pure (some (now+age))
  commit state (.cache ⟨⟨resource,state.version,response.parts.flatMap Part.payload⟩,
    response,intended,readers,disk,extent,expiresAt,false⟩)

def storeCookie (state : State) (packetId resource : Nat) : Except Failure State := do
  let packet ← lookup .missingPacket .ambiguousPacket packetId (state.packets.map (fun packet => (packet.id,packet)))
  if packetId ∉ state.receivedCookies then throw .notReceived
  match packet.lifetime with
  | .delete =>
      -- Cookie deletion addresses the actual cookie/context identity. It must
      -- neither depend on a new writer nor delete an unrelated cache entry.
      let retained := state.entries.filter fun entry => match entry with
        | .cache _ => true
        | .cookie value => !(value.packet.setter.cookie == packet.setter.cookie &&
            value.packet.setter.context == packet.setter.context)
      pure {state with entries := retained,trace := state.trace ++ [.deleted resource]}
  | .session => commit state (.cookie ⟨⟨resource,state.version,[packet.payload]⟩,packet,false,none⟩)
  | .persistent expiresAt =>
      let now ← require .unknownClock state.now
      if expiresAt ≤ now then throw .expired
      commit state (.cookie ⟨⟨resource,state.version,[packet.payload]⟩,packet,true,some expiresAt⟩)

def access (policy : Policy) (actor resource : Nat) : Except Failure Bool := do
  let entries ← require .unknownAccess policy.access
  lookup .unknownAccess .ambiguousAccess (actor,resource) entries

def replace (state : State) (value : Entry) : State :=
  {state with entries := state.entries.map (fun current => if current.stored.id == value.stored.id then value else current)}

def boundReader (cache : Cache) (actor : Nat) : Except Failure Reader :=
  lookup .unknownActor .ambiguousActor actor (cache.readers.map (fun reader => (reader.actor,reader)))

def rawRead (policy : Policy) (state : State) (target : Target) (actor : Nat) : Except Failure State := do
  let value ← entry state target
  let allowed ← match value with
    | .cache cache => do
        let reader ← boundReader cache actor
        pure reader.allowed
    | .cookie _ => access policy actor target.id
  if !allowed then throw .denied
  pure {state with trace := state.trace ++ [.read target value.stored.version actor value.stored.payload]}

def recover (policy : Policy) (state : State) (target : Target) (actor : Nat) : Except Failure State := do
  let value ← entry state target
  if Event.read target value.stored.version actor value.stored.payload ∉ state.trace then throw .notRead
  let recovered ← value.stored.payload.mapM (DataProtectionProtocol.recoverCarrier .unknownKeys policy.knownKeys actor)
  pure {state with trace := state.trace ++ [.recovered target actor (recovered.filterMap id)]}

def restart (state : State) : Except Failure State := do
  let retained ← state.entries.filterMapM fun entry => match entry with
    | .cache cache => pure (if cache.disk then some entry else none)
    | .cookie cookie =>
        if !cookie.disk then pure none
        else match cookie.expiresAt with
          | none => throw .unknownExpiration
          | some expiresAt => do
              let now ← require .unknownClock state.now
              pure (if now < expiresAt then some entry else none)
  pure {state with entries := retained,trace := state.trace ++ [.restarted]}

inductive Command where
  | respond (source : PageSource) | issue (source : CookieSource)
  | deliverPage (response : Nat) | deliverCookie (packet : Nat)
  | cache (response resource : Nat) (shared disk : Bool) | storeCookie (packet resource : Nat)
  | read (target : Target) (actor : Nat) | recover (target : Target) (actor : Nat)
  | writeCache (resource : Nat) (values : List (Nat × Nat)) (expression : InformationExposureRuntime.Expr) (representation : Option Representation)
  | revalidate (resource : Nat) (approved : Option Bool) | reuse (resource actor : Nat)
  | restart | clock (time : Nat)
  deriving DecidableEq

def Command.operation : Command → Operation
  | .respond _ => .respond | .issue _ => .issue | .deliverPage _ => .deliverPage | .deliverCookie _ => .deliverCookie
  | .cache _ _ _ _ => .cache | .storeCookie _ _ => .storeCookie | .read _ _ => .read | .recover _ _ => .recover
  | .writeCache _ _ _ _ => .writeCache
  | .revalidate _ _ => .revalidate | .reuse _ _ => .reuse | .restart => .restart | .clock _ => .clock

def perform (protect : Bool) (policy : Policy) (state : State) : Command → Except Failure State
  | .respond source => do
      let response ← response policy state.version source
      pure {state with responses := state.responses ++ [response],trace := [.responded response]}
  | .issue source => do
      let packet ← cookie protect policy state.now state.version source
      pure {state with packets := state.packets ++ [packet],trace := [.issued packet]}
  | .deliverPage id => do
      let _ ← lookup .missingResponse .ambiguousResponse id (state.responses.map (fun response => (response.id,response)))
      let available ← require .unknownTransport policy.transport
      if !available then throw .transportFailed
      pure {state with receivedPages := state.receivedPages ++ [id],trace := [.receivedPage id]}
  | .deliverCookie id => do
      let _ ← lookup .missingPacket .ambiguousPacket id (state.packets.map (fun packet => (packet.id,packet)))
      let available ← require .unknownTransport policy.transport
      if !available then throw .transportFailed
      pure {state with receivedCookies := state.receivedCookies ++ [id],trace := [.receivedCookie id]}
  | .cache id resource shared disk => cache policy {state with trace := []} id resource shared disk
  | .storeCookie id resource => storeCookie {state with trace := []} id resource
  | .read target actor => rawRead policy {state with trace := []} target actor
  | .recover target actor => do
      let next ← recover policy state target actor
      pure {next with trace := next.trace.drop state.trace.length}
  | .restart => restart {state with trace := []}
  | .clock time => pure {state with now := some time,trace := [.clock time]}
  | .writeCache resource values expression choice => do
      let value ← entry state (.cache resource)
      match value with
      | .cookie _ => throw .wrongKind
      | .cache cache =>
          let choice ← require .unknownRepresentation choice
          let content ← render policy state.version values expression
          let next := {cache with version := state.version,payload := content.map (represent choice),validated := false}
          pure {(replace state (.cache next)) with trace := [.cacheStored next]}
  | .revalidate resource approved => do
      let value ← entry state (.cache resource)
      match value with
      | .cookie _ => throw .wrongKind
      | .cache cache =>
          let approved ← require .unknownRevalidation approved
          if !approved then throw .revalidationFailed
          let next := {cache with version := state.version,validated := true}
          pure {(replace state (.cache next)) with trace := [.revalidated resource,.cacheStored next]}
  | .reuse resource actor => do
      let value ← entry state (.cache resource)
      match value with
      | .cookie _ => throw .wrongKind
      | .cache cache =>
          match cache.extent.reuse with
          | .revalidate => if !cache.validated then throw .revalidationRequired
          | .fresh _ =>
              let now ← require .unknownClock state.now
              let expiresAt ← require .unknownClock cache.freshUntil
              if now > expiresAt then throw .expired
          let read ← rawRead policy {state with trace := []} (.cache resource) actor
          let next := {cache with version := state.version,validated := false}
          pure {(replace read (.cache next)) with trace := read.trace ++ [.cacheStored next]}

def step (protect : Bool) (policy : Policy) (state : State) (command : Command) : Except Failure State := do
  let staged ← perform protect policy state command
  checkEvents protect policy staged.trace
  pure {staged with version := state.version+1,trace := state.trace ++ [.attempt command.operation] ++ staged.trace}
inductive Outcome where | done | error (reason : Failure) deriving DecidableEq
structure Result where
  state : State
  outcome : Outcome
  deriving DecidableEq

def run (protect : Bool) (policy : Policy) : State → List Command → Result
  | state,[] => ⟨state,.done⟩
  | state,command :: rest => match step protect policy state command with
    | .error reason => ⟨{state with trace := state.trace ++ [.attempt command.operation,.failed reason]},.error reason⟩
    | .ok next => run protect policy next rest
structure Request where
  occurrence : Nat
  policy : Option Policy
  commands : List Command
  deriving DecidableEq

def evaluate (protect : Bool) (request : Request) : Result :=
  match request.policy with
  | some policy => run protect policy (initial policy) request.commands
  | none => ⟨⟨0,[],[],[],[],[],none,none,[.failed .unknownPolicy]⟩,.error .unknownPolicy⟩
inductive LifetimeSummary where | session | persistent | delete deriving DecidableEq
inductive SummaryEvent where
  | attempt (operation : Operation)
  | responded (parts cells : Nat) | issued (lifetime : LifetimeSummary)
  | receivedPage | receivedCookie | cacheStored (cells : Nat) (disk : Bool) | cookieStored (disk : Bool)
  | noStore | deleted | restarted | clock | revalidated | read (cells : Nat) | recovered (cells : Nat)
  | failed (reason : Failure)
  deriving DecidableEq

def redact : Event → SummaryEvent
  | .attempt operation => .attempt operation
  | .responded response => .responded response.parts.length (response.parts.flatMap Part.payload).length
  | .issued packet => .issued (match packet.lifetime with | .session => .session | .persistent _ => .persistent | .delete => .delete)
  | .receivedPage _ => .receivedPage | .receivedCookie _ => .receivedCookie
  | .cacheStored cache => .cacheStored cache.payload.length cache.disk
  | .cookieStored cookie => .cookieStored cookie.disk
  | .noStore => .noStore | .deleted _ => .deleted | .restarted => .restarted | .clock _ => .clock
  | .revalidated _ => .revalidated | .read _ _ _ payload => .read payload.length
  | .recovered _ _ values => .recovered values.length | .failed reason => .failed reason
structure Summary where
  outcome : Outcome
  trace : List SummaryEvent
  deriving DecidableEq

def summarize (result : Result) : Summary := ⟨result.outcome,result.state.trace.map redact⟩
abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Result) (request : Request) (history : List Audit) : Result × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.BrowserStorageRuntime
