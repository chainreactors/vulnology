import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.Mod.ErrorMessageProvenanceRuntime

namespace CWE.ErrorHandlingPolicyRuntime
namespace Actual
export ErrorMessageProvenanceRuntime (Argument FileKey File Result)
export InformationExposureRuntime (Expr Artifact Reading)
end Actual
open Actual

inductive Protocol where | http | library deriving DecidableEq
inductive Audience where | remote | onsite deriving DecidableEq
inductive Site where | calculation | document deriving DecidableEq
inductive Severity where | fatal | recoverable deriving DecidableEq
inductive ErrorCase where | notFound | runtime deriving DecidableEq
inductive CallInput where
  | divide (numerator denominator : Argument)
  | file (key : FileKey)
  deriving DecidableEq
inductive Command where
  | log (expression : Expr) | status (code : Nat) | value (code : Nat) | page | finish | unsupported
  deriving DecidableEq
abbrev Body := List Command
inductive Handler where | inline (body : Body) | invoke (definition : Nat) deriving DecidableEq
structure Code where
  handlers : List ((Site × Protocol) × Handler)
  definitions : List (Nat × Body)
  deriving DecidableEq
structure Strategy where
  id : Nat
  methods : List ((Severity × Protocol) × List Body)
  deriving DecidableEq
inductive PageKey where | ordinary | sensitive | unknown deriving DecidableEq
structure Page where
  expression : Expr
  values : List (Nat × Nat)
  deriving DecidableEq
structure J2EEConfig where
  statuses : List (Nat × PageKey)
  exceptions : List (ErrorCase × PageKey)
  lastChance : Option PageKey
  deriving DecidableEq
inductive Mode where | off | on | remoteOnly deriving DecidableEq
inductive Configuration where
  | j2ee (configuration : J2EEConfig)
  | aspNet (mode : Mode) (redirect : Option PageKey)
  deriving DecidableEq
structure Framework where
  detailed : Page
  restricted : Page
  deriving DecidableEq
structure Environment where
  files : List (FileKey × File)
  strategies : Option (List Strategy)
  severity : Option (List (Site × Severity))
  configuration : Option Configuration
  pages : List (PageKey × Page)
  framework : Option Framework
  initialStatus : Option Nat
  statusMeaning : Option (List (Nat × Bool))
  valueMeaning : Option (List (Nat × Bool))
  access : Option (List ((Nat × Nat) × Bool))
  deriving DecidableEq
inductive Input where
  | inspectCode | inspectConfiguration | inspectCoverage
  | invoke (call : CallInput) (protocol : Protocol) (audience : Audience)
  | unsupported
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Input
  observer : Option (Option Nat)
  publication : Option Nat
  deriving DecidableEq
inductive Failure where
  | unknownEnvironment | unknownInput | unsupported | unsupportedProtocol | unterminatedHandler
  | unknownFile | ambiguousFile | unknownHandler | ambiguousHandler | unknownDefinition | ambiguousDefinition
  | unknownStrategies | ambiguousStrategy | unknownSeverity | ambiguousSeverity | unknownMethod | ambiguousMethod
  | unknownConfiguration | unknownPage | ambiguousPage | ambiguousStatusMapping | ambiguousExceptionMapping
  | unknownFramework | unknownInitialStatus | unknownStatusMeaning | ambiguousStatusMeaning | unknownValueMeaning | ambiguousValueMeaning
  | unknownOutput | ambiguousOutput
  | unknownCase | ambiguousCase
  | content (reason : InformationExposureRuntime.Failure) | unknownWriter | writerFull
  | observation (reason : InformationExposureRuntime.Failure)
  deriving DecidableEq
structure SiteBody where
  site : Site
  protocol : Protocol
  severity : Severity
  body : Body
  deriving DecidableEq
structure CodeReport where
  code : Code
  bodies : List SiteBody
  strategies : List Strategy
  conformance : List (Nat × Bool)
  deriving DecidableEq
structure ConfigurationReport where
  configuration : Configuration
  configured : List PageKey
  deriving DecidableEq
structure CoverageReport where
  configuration : ConfigurationReport
  possible : List ErrorCase
  coverage : List (ErrorCase × Bool)
  deriving DecidableEq
structure Execution where
  id : Nat
  call : CallInput
  protocol : Protocol
  audience : Audience
  file : Option File
  result : Result
  deriving DecidableEq
inductive Factory where
  | developer (key : PageKey) | frameworkRestricted | frameworkDetailed
  deriving DecidableEq
structure Generated where
  execution : Nat
  factory : Factory
  artifact : Artifact
  deriving DecidableEq
structure Envelope where
  status : Option Nat
  value : Option Nat
  deriving DecidableEq
structure Response where
  execution : Execution
  envelope : Envelope
  page : Option Generated
  content : List Nat
  deriving DecidableEq
inductive Sink where | log (execution : Nat) | page (execution : Nat) deriving DecidableEq
inductive Trace where
  | attempt (occurrence : Nat) (input : Option Input)
  | inspectedCode (report : CodeReport)
  | inspectedConfiguration (report : ConfigurationReport)
  | inspectedCoverage (report : CoverageReport)
  | performed (execution : Execution)
  | identified (execution : Nat)
  | selected (execution : Nat) (body : Body)
  | status (execution code : Nat) | value (execution code : Nat)
  | generated (page : Generated)
  | logged (execution log : Nat) (cells : Nat)
  | written (sink : Sink) (value : Nat)
  | returned (response : Response)
  | signaled (execution : Nat) (failure : Bool)
  | observed (execution : Nat) (reading : Reading)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  codeReports : List CodeReport
  configurationReports : List ConfigurationReport
  coverageReports : List CoverageReport
  executions : List Execution
  logs : List (Nat × List Nat)
  generated : List Generated
  outputs : List (Nat × List Nat)
  responses : List Response
  readings : List (Nat × Reading)
  staged : Envelope
  activePage : Option Generated
  remainingCells : Option Nat
  pending : List Nat
  failure : Option Failure
  trace : List Trace
  deriving DecidableEq

def initial (credits : Option Nat) : Machine where
  codeReports := []
  configurationReports := []
  coverageReports := []
  executions := []
  logs := []
  generated := []
  outputs := []
  responses := []
  readings := []
  staged := ⟨none,none⟩
  activePage := none
  remainingCells := credits
  pending := []
  failure := none
  trace := []

def fail (state : Machine) (reason : Failure) : Machine :=
  { state with failure := if state.failure.isNone then some reason else state.failure,trace := state.trace ++ [.error reason] }
def site : CallInput → Site | .divide _ _ => .calculation | .file _ => .document
def errorCase : Result → Option ErrorCase
  | .divisionByZero => some .runtime | .missingFile _ => some .notFound | .value _ => none
def status : ErrorCase → Nat | .runtime => 500 | .notFound => 404

def resolve (code : Code) (site : Site) (protocol : Protocol) : Except Failure Body := do
  let handler ← CheckedInput.lookupUnique .unknownHandler .ambiguousHandler (site,protocol) code.handlers
  match handler with
  | .inline body => pure body
  | .invoke definition => CheckedInput.lookupUnique .unknownDefinition .ambiguousDefinition definition code.definitions

/-- Opaque commands cannot certify complete static semantics. Known erroneous
commands remain supported and may establish genuine nonconformance. -/
def validateBody (body : Body) : Except Failure Unit :=
  if body.contains .unsupported then .error .unsupported else .ok ()

def sites : List (Site × Protocol) :=
  [(.calculation,.http),(.calculation,.library),(.document,.http),(.document,.library)]
def inspectCode (code : Code) (environment : Environment) : Except Failure CodeReport := do
  let strategies ← CheckedInput.require .unknownStrategies environment.strategies
  for strategy in strategies do
    let _ ← CheckedInput.lookupUnique .unknownStrategies .ambiguousStrategy strategy.id (strategies.map fun item => (item.id,item))
    for severity in [Severity.fatal,.recoverable] do
      for protocol in [Protocol.http,.library] do
        let templates ← CheckedInput.lookupUnique .unknownMethod .ambiguousMethod (severity,protocol) strategy.methods
        for template in templates do
          let _ ← validateBody template
  let severity ← CheckedInput.require .unknownSeverity environment.severity
  let bodies ← sites.mapM fun entry => do
    let body ← resolve code entry.1 entry.2
    let _ ← validateBody body
    let severity ← CheckedInput.lookupUnique .unknownSeverity .ambiguousSeverity entry.1 severity
    pure (⟨entry.1,entry.2,severity,body⟩ : SiteBody)
  let conformance ← strategies.mapM fun strategy => do
    let each ← bodies.mapM fun body => do
      let methods ← CheckedInput.lookupUnique .unknownMethod .ambiguousMethod (body.severity,body.protocol) strategy.methods
      pure (methods.contains body.body)
    pure (strategy.id,each.and)
  pure ⟨code,bodies,strategies,conformance⟩
def standardized (report : CodeReport) : Bool := report.conformance.any Prod.snd

def perform (input : CallInput) (environment : Environment) : Except Failure (Option File × Result) := do
  match input with
  | .divide numerator denominator => pure (none,ErrorMessageProvenanceRuntime.call numerator.value denominator.value)
  | .file .unknown => throw .unknownFile
  | .file key =>
      let file ← CheckedInput.lookupUnique .unknownFile .ambiguousFile key environment.files
      pure (some file,ErrorMessageProvenanceRuntime.openFile file)
def domain : List CallInput :=
  ([.zero,.one,.two] : List Argument).flatMap (fun numerator => ([.zero,.one,.two] : List Argument).map (CallInput.divide numerator)) ++
    [.file .present,.file .missing]
def possibleCases (environment : Environment) : Except Failure (List ErrorCase) := do
  let actual ← domain.mapM fun input => do
    let (_,result) ← perform input environment
    pure (errorCase result)
  pure (actual.filterMap id).eraseDups

def optionalUnique [BEq Key] (ambiguous : Failure) (key : Key) (entries : List (Key × Value)) : Except Failure (Option Value) :=
  match entries.filter (fun entry => entry.1 == key) with
  | [] => .ok none | [entry] => .ok (some entry.2) | _ => .error ambiguous

def configuredPages : Configuration → List PageKey
  | .j2ee configuration => configuration.statuses.map Prod.snd ++ configuration.exceptions.map Prod.snd ++ configuration.lastChance.toList
  | .aspNet _ redirect => redirect.toList
def enabled (mode : Mode) : Audience → Bool
  | .remote => mode != .off | .onsite => mode == .on

def selectPage (configuration : Configuration) (audience : Audience) (error : ErrorCase) : Except Failure Factory := do
  match configuration with
  | .aspNet mode redirect =>
      if enabled mode audience then
        match redirect with
        | some key => pure (.developer key)
        | none => pure .frameworkRestricted
      else pure .frameworkDetailed
  | .j2ee configuration =>
      let exception ← optionalUnique .ambiguousExceptionMapping error configuration.exceptions
      let code ← optionalUnique .ambiguousStatusMapping (status error) configuration.statuses
      match exception,code,configuration.lastChance with
      | some key,_,_ | none,some key,_ | none,none,some key => pure (.developer key)
      | none,none,none => pure .frameworkDetailed

def customized : Factory → Bool
  | .developer _ | .frameworkRestricted => true | .frameworkDetailed => false

/-- Configuration-only checks require no call domain, file table or page body.
Only the separate coverage analysis consumes independently known possible cases. -/
def inspectConfiguration (environment : Environment) : Except Failure ConfigurationReport := do
  let configuration ← CheckedInput.require .unknownConfiguration environment.configuration
  match configuration with
  | .aspNet _ _ => pure ()
  | .j2ee configuration =>
      for entry in configuration.statuses do
        let _ ← optionalUnique .ambiguousStatusMapping entry.1 configuration.statuses
      for entry in configuration.exceptions do
        let _ ← optionalUnique .ambiguousExceptionMapping entry.1 configuration.exceptions
  pure ⟨configuration,configuredPages configuration⟩

def inspectCoverage (environment : Environment) : Except Failure CoverageReport := do
  let configuration ← inspectConfiguration environment
  let possible ← possibleCases environment
  let coverage ← possible.mapM fun error => do
    let factory ← selectPage configuration.configuration .remote error
    match factory with
    | .developer key =>
        let _ ← CheckedInput.lookupUnique .unknownPage .ambiguousPage key environment.pages
    | .frameworkDetailed | .frameworkRestricted => pure ()
    pure (error,customized factory)
  pure ⟨configuration,possible,coverage⟩

def decision (missing ambiguous : Failure) (policy : Option (List (Nat × Bool))) (key : Nat) : Except Failure Bool := do
  let policy ← CheckedInput.require missing policy
  CheckedInput.lookupUnique missing ambiguous key policy

def signal (environment : Environment) (reply : Envelope) : Except Failure Bool := do
  let status ← match reply.status with
    | none => pure false
    | some code => decision .unknownStatusMeaning .ambiguousStatusMeaning environment.statusMeaning code
  let value ← match reply.value with
    | none => pure false
    | some code => decision .unknownValueMeaning .ambiguousValueMeaning environment.valueMeaning code
  pure (status || value)

def pageDefinition (environment : Environment) (factory : Factory) : Except Failure (Page × InformationExposureRuntime.Origin) :=
  match factory with
    | .developer key => do
        let page ← CheckedInput.lookupUnique .unknownPage .ambiguousPage key environment.pages
        pure (page,InformationExposureRuntime.Origin.product)
    | .frameworkDetailed | .frameworkRestricted => do
        let framework ← CheckedInput.require .unknownFramework environment.framework
        pure ((if factory == .frameworkDetailed then framework.detailed else framework.restricted),InformationExposureRuntime.Origin.environment)
/-- Construct the actual page independently of classification, publication and
read admission. The real optional read is checked only after response commit. -/
def constructPage (environment : Environment) (factory : Factory) : Except Failure Artifact := do
  let (page,origin) ← pageDefinition environment factory
  let content ← (InformationExposureRuntime.construct page.values page.expression).mapError Failure.content
  pure (.error origin content)

def write (sink : Sink) : List Nat → Machine → Machine
  | [],state => { state with pending := [] }
  | value :: rest,state => match state.remainingCells with
    | none => fail state .unknownWriter
    | some 0 => fail state .writerFull
    | some (credits+1) =>
        let updated : Machine := match sink with
          | .log execution => { state with logs := state.logs.map (fun (entry : Nat × List Nat) => if entry.1 == execution then (entry.1,entry.2 ++ [value]) else entry) }
          | .page execution => { state with outputs := state.outputs.map (fun (entry : Nat × List Nat) => if entry.1 == execution then (entry.1,entry.2 ++ [value]) else entry) }
        write sink rest { updated with remainingCells := some credits,pending := rest,trace := state.trace ++ [.written sink value] }

def log (execution : Execution) (expression : Expr) (state : Machine) : Machine :=
  match (InformationExposureRuntime.construct [] expression).mapError Failure.content with
  | .error reason => fail state reason
  | .ok content =>
      let logId := state.logs.length
      write (.log logId) content { state with
        logs := state.logs ++ [(logId,[])]
        pending := content
        trace := state.trace ++ [.logged execution.id logId content.length] }

def render (environment : Environment) (execution : Execution) (error : ErrorCase) (state : Machine) : Machine :=
  match (show Except Failure (Factory × Artifact) from do
    let configuration ← CheckedInput.require .unknownConfiguration environment.configuration
    let factory ← selectPage configuration execution.audience error
    let artifact ← constructPage environment factory
    pure (factory,artifact)) with
  | .error reason => fail state reason
  | .ok (factory,artifact) =>
      let generated : Generated := ⟨execution.id,factory,artifact⟩
      write (.page execution.id) artifact.content { state with
        generated := state.generated ++ [generated]
        activePage := some generated
        outputs := state.outputs ++ [(execution.id,[])]
        pending := artifact.content
        trace := state.trace ++ [.generated generated] }

def finish (environment : Environment) (request : Request) (execution : Execution) (state : Machine) : Machine :=
  match (show Except Failure (List Nat) from do
    match state.activePage with
    | none => pure []
    | some _ => CheckedInput.lookupUnique .unknownOutput .ambiguousOutput execution.id state.outputs) with
  | .error reason => fail state reason
  | .ok content =>
      let response : Response := ⟨execution,state.staged,state.activePage,content⟩
      let returned := { state with responses := state.responses ++ [response],trace := state.trace ++ [.returned response] }
      match signal environment state.staged with
      | .error reason => fail returned reason
      | .ok failureSignal =>
        let signaled := { returned with trace := returned.trace ++ [.signaled execution.id failureSignal] }
        match state.activePage with
        | none => signaled
        | some _ =>
          let resource := InformationExposureRuntime.publish request.publication (some content)
          match (show Except Failure Reading from do
            let observer ← CheckedInput.require (.observation .unknownObservation) request.observer
            let access ← match observer,request.publication with
              | some actor,some resource => do
                  let policy ← CheckedInput.require (.observation .unknownAccess) environment.access
                  let allowed ← CheckedInput.lookupUnique (.observation .unknownAccess) (.observation .ambiguousAccess) (actor,resource) policy
                  pure (some allowed)
              | _,_ => pure none
            (InformationExposureRuntime.read resource observer access).mapError Failure.observation) with
          | .error reason => fail signaled reason
          | .ok reading => { signaled with readings := signaled.readings ++ [(execution.id,reading)],trace := signaled.trace ++ [.observed execution.id reading] }

def runBody (environment : Environment) (request : Request) (execution : Execution) (error : ErrorCase) : Body → Machine → Machine
  | [],state => match state.failure with
    | some _ => state
    | none => fail state .unterminatedHandler
  | command :: rest,state => match state.failure with
    | some _ => state
    | none => match command with
      | .unsupported => fail state .unsupported
      | .finish => finish environment request execution state
      | .log expression => runBody environment request execution error rest (log execution expression state)
      | .status code => match execution.protocol with
        | .library => fail state .unsupportedProtocol
        | .http => runBody environment request execution error rest { state with
            staged := { state.staged with status := some code },trace := state.trace ++ [.status execution.id code] }
      | .value code => match execution.protocol with
        | .http => fail state .unsupportedProtocol
        | .library => runBody environment request execution error rest { state with
            staged := { state.staged with value := some code },trace := state.trace ++ [.value execution.id code] }
      | .page => match execution.protocol with
        | .library => fail state .unsupportedProtocol
        | .http => runBody environment request execution error rest (render environment execution error state)

def invoke (code : Code) (environment : Environment) (request : Request) (input : CallInput) (protocol : Protocol) (audience : Audience) (state : Machine) : Machine :=
  match perform input environment with
  | .error reason => fail state reason
  | .ok (file,result) =>
      let execution : Execution := ⟨state.executions.length,input,protocol,audience,file,result⟩
      let performed := { state with executions := state.executions ++ [execution],trace := state.trace ++ [.performed execution] }
      match errorCase result with
      | none => performed
      | some error =>
          let identified := { performed with trace := performed.trace ++ [.identified execution.id] }
          match (show Except Failure (Body × Envelope) from do
            let body ← resolve code (site input) protocol
            let reply ← match protocol with
              | .library => pure (⟨none,none⟩ : Envelope)
              | .http => do
                  let code ← CheckedInput.require .unknownInitialStatus environment.initialStatus
                  pure (⟨some code,none⟩ : Envelope)
            pure (body,reply)) with
          | .error reason => fail identified reason
          | .ok (body,reply) => runBody environment request execution error body
              { identified with staged := reply,activePage := none,trace := identified.trace ++ [.selected execution.id body] }

def evaluate (code : Code) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none =>
      let attempted := { state with trace := state.trace ++ [.attempt request.occurrence request.input] }
      match (show Except Failure (Environment × Input) from do
        let environment ← CheckedInput.require .unknownEnvironment available
        let input ← CheckedInput.require .unknownInput request.input
        pure (environment,input)) with
      | .error reason => fail attempted reason
      | .ok (environment,input) => match input with
        | .unsupported => fail attempted .unsupported
        | .inspectCode => match inspectCode code environment with
          | .error reason => fail attempted reason
          | .ok report => { attempted with codeReports := state.codeReports ++ [report],trace := attempted.trace ++ [.inspectedCode report] }
        | .inspectConfiguration => match inspectConfiguration environment with
          | .error reason => fail attempted reason
          | .ok report => { attempted with configurationReports := state.configurationReports ++ [report],trace := attempted.trace ++ [.inspectedConfiguration report] }
        | .inspectCoverage => match inspectCoverage environment with
          | .error reason => fail attempted reason
          | .ok report => { attempted with coverageReports := state.coverageReports ++ [report],trace := attempted.trace ++ [.inspectedCoverage report] }
        | .invoke input protocol audience => invoke code environment request input protocol audience attempted

abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)

inductive SummaryEvent where
  | attempt | inspectedCode (sites strategies : Nat) | inspectedConfiguration (mappings : Nat) | inspectedCoverage (cases : Nat)
  | performed (protocol : Protocol) (failed : Bool) | identified | selected (commands : Nat)
  | status | value | generated (customized : Bool) (cells : Nat) | logged (cells : Nat)
  | written (page : Bool) | returned (httpStatus returnValue page : Bool) (cells : Nat)
  | signaled (failure : Bool) | observed (requested obtained : Bool) (cells : Nat)
  | error (reason : Failure)
  deriving DecidableEq
def redact : Trace → SummaryEvent
  | .attempt _ _ => .attempt
  | .inspectedCode report => .inspectedCode report.bodies.length report.strategies.length
  | .inspectedConfiguration report => .inspectedConfiguration report.configured.length
  | .inspectedCoverage report => .inspectedCoverage report.possible.length
  | .performed execution => .performed execution.protocol (errorCase execution.result).isSome
  | .identified _ => .identified
  | .selected _ body => .selected body.length
  | .status _ _ => .status | .value _ _ => .value
  | .generated generated => .generated (customized generated.factory) generated.artifact.content.length
  | .logged _ _ cells => .logged cells
  | .written sink _ => .written (match sink with | .page _ => true | .log _ => false)
  | .returned response => .returned response.envelope.status.isSome response.envelope.value.isSome response.page.isSome response.content.length
  | .signaled _ failure => .signaled failure
  | .observed _ reading => match reading with
    | .notRequested => .observed false false 0
    | .notPublished | .denied => .observed true false 0
    | .obtained _ _ content => .observed true true content.length
  | .error reason => .error reason
structure Summary where
  executions : Nat
  returned : Nat
  logged : Nat
  written : Nat
  pending : Nat
  failure : Option Failure
  trace : List SummaryEvent
  deriving DecidableEq
def summary (state : Machine) : Summary :=
  ⟨state.executions.length,state.responses.length,(state.logs.flatMap Prod.snd).length,(state.outputs.flatMap Prod.snd).length,
    state.pending.length,state.failure,state.trace.map redact⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Operation) (available : Option Environment) (request : Request) (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

theorem evaluate_failed (code available request state reason) (failed : state.failure = some reason) :
    evaluate code available request state = state := by simp only [evaluate,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) :
    execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history =
      (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

/-- Every public interpretation uses this complete replay seal. Frames capture
original admission inputs and immutable before/after state and audit snapshots. -/
structure Invocation where
  code : Code
  available : Option Environment
  request : Request
  deriving DecidableEq
structure Snapshot where
  state : Machine
  history : List Audit
  deriving DecidableEq
structure Frame where
  invocation : Invocation
  before : Snapshot
  after : Snapshot
  deriving DecidableEq

def replay : List Invocation → Snapshot → Snapshot × List Frame
  | [],snapshot => (snapshot,[])
  | invocation :: rest,snapshot =>
      let performed := execute (evaluate invocation.code) invocation.available invocation.request snapshot.state snapshot.history
      let next : Snapshot := ⟨performed.1,performed.2⟩
      let (result,frames) := replay rest next
      (result,⟨invocation,snapshot,next⟩ :: frames)

structure ActualRun where
  credits : Option Nat
  initialHistory : List Audit
  invocations : List Invocation
  result : Snapshot
  actual : (replay invocations ⟨initial credits,initialHistory⟩).1 = result

def capture (credits : Option Nat) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  ⟨credits,history,invocations,(replay invocations ⟨initial credits,history⟩).1,rfl⟩
def ActualRun.frames (execution : ActualRun) : List Frame :=
  (replay execution.invocations ⟨initial execution.credits,execution.initialHistory⟩).2

def atFrame (execution : ActualRun) (occurrence : Nat) (predicate : Frame → Environment → Prop) : Prop :=
  match execution.frames[occurrence]? with
  | none => False
  | some frame => match frame.invocation.available with
    | none => False
    | some environment => predicate frame environment

end CWE.ErrorHandlingPolicyRuntime
