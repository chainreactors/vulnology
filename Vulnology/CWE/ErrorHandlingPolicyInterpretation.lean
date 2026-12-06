import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.Mod.ErrorMessageProvenanceRuntime
import Vulnology.CWE.ErrorHandlingPolicyRuntime

namespace CWE.ErrorHandlingPolicyRuntime

/-- Replay only the actual returned fields, using the same concrete body and
protocol. Logs/pages are independently bound to their own actual effects. -/
def returnedEnvelope (protocol : Protocol) : Body → Envelope → Except Failure Envelope
  | [],_ => .error .unterminatedHandler
  | command :: rest,reply => match command with
    | .finish => .ok reply
    | .unsupported => .error .unsupported
    | .log _ => returnedEnvelope protocol rest reply
    | .status code => match protocol with
      | .http => returnedEnvelope protocol rest { reply with status := some code }
      | .library => .error .unsupportedProtocol
    | .value code => match protocol with
      | .library => returnedEnvelope protocol rest { reply with value := some code }
      | .http => .error .unsupportedProtocol
    | .page => match protocol with
      | .http => returnedEnvelope protocol rest reply
      | .library => .error .unsupportedProtocol

def requestedPage : Body → Bool
  | [] => false
  | .finish :: _ => false
  | .page :: _ => true
  | _ :: rest => requestedPage rest

def initialEnvelope (environment : Environment) : Protocol → Except Failure Envelope
  | .library => .ok ⟨none,none⟩
  | .http => do
      let code ← CheckedInput.require .unknownInitialStatus environment.initialStatus
      pure ⟨some code,none⟩

def verifiedExecution (environment : Environment) (state : Machine) (execution : Execution) : Prop :=
  execution ∈ state.executions ∧ Trace.performed execution ∈ state.trace ∧
  perform execution.call environment = .ok (execution.file,execution.result)

/-- Independent reconstruction consumes original configuration/templates and
actual operation results, never a reported custom-page or origin flag. -/
def expectedGenerated (environment : Environment) (response : Response) : Except Failure Generated := do
  let configuration ← CheckedInput.require .unknownConfiguration environment.configuration
  let error ← CheckedInput.require .unknownCase (errorCase response.execution.result)
  let factory ← selectPage configuration response.execution.audience error
  let (page,origin) ← pageDefinition environment factory
  let content ← (InformationExposureRuntime.construct page.values page.expression).mapError Failure.content
  pure ⟨response.execution.id,factory,.error origin content⟩

def verifiedGenerated (environment : Environment) (state : Machine) (response : Response) (generated : Generated) : Prop :=
  generated ∈ state.generated ∧ Trace.generated generated ∈ state.trace ∧ generated.execution = response.execution.id ∧
  expectedGenerated environment response = .ok generated ∧ generated.artifact.content = response.content ∧
  (response.execution.id,response.content) ∈ state.outputs

def verifiedResponse (code : Code) (environment : Environment) (state : Machine) (response : Response) : Prop :=
  response ∈ state.responses ∧ Trace.returned response ∈ state.trace ∧ verifiedExecution environment state response.execution ∧
  match resolve code (site response.execution.call) response.execution.protocol, initialEnvelope environment response.execution.protocol with
  | .ok body,.ok initial =>
      Trace.selected response.execution.id body ∈ state.trace ∧
      returnedEnvelope response.execution.protocol body initial = .ok response.envelope ∧
      (match response.page with
        | none => requestedPage body = false ∧ response.content = []
        | some generated => requestedPage body = true ∧ verifiedGenerated environment state response generated)
  | _,_ => False

/-- Internal predicates revalidate one historical frame. Public model entry
points accept only ActualRun and never an arbitrary caller-assembled Machine. -/
def producedResponse (execution : ActualRun) (occurrence : Nat) (response : Response) : Prop :=
  atFrame execution occurrence fun frame environment =>
    response ∈ frame.after.state.responses.drop frame.before.state.responses.length ∧
    verifiedResponse frame.invocation.code environment frame.after.state response

def producedExecution (execution : ActualRun) (occurrence : Nat) (event : Execution) : Prop :=
  atFrame execution occurrence fun frame environment =>
    event ∈ frame.after.state.executions.drop frame.before.state.executions.length ∧
    verifiedExecution environment frame.after.state event

def historicalSignal (execution : ActualRun) (reply : Nat × Response) : Option Bool :=
  match execution.frames[reply.1]? with
  | none => none
  | some frame => match frame.invocation.available with
    | none => none
    | some environment => (signal environment reply.2.envelope).toOption

abbrev producerModel (execution : ActualRun) : ErrorReplyReporting Nat Execution (Nat × Response) where
  inScope := fun occurrence => atFrame execution occurrence fun _ _ => True
  executed := producedExecution execution
  encounteredError := fun event => (errorCase event.result).isSome = true
  returned := fun occurrence event reply => reply.1 = occurrence ∧ reply.2.execution = event ∧ producedResponse execution occurrence reply.2
  indicatesFailure := historicalSignal execution
abbrev pageModel (execution : ActualRun) : ErrorPageBehavior Nat Execution (Nat × Response) Audience where
  inScope := fun occurrence => atFrame execution occurrence fun _ _ => True
  encounteredError := fun occurrence event => producedExecution execution occurrence event ∧ (errorCase event.result).isSome = true
  returned := fun occurrence event page audience => page.1 = occurrence ∧ page.2.execution = event ∧ event.protocol = .http ∧
    event.audience = audience ∧ producedResponse execution occurrence page.2
  customized := fun page => some (match page.2.page with | none => false | some generated => customized generated.factory)

def verifiedCodeReport (code : Code) (environment : Environment) (state : Machine) (report : CodeReport) : Prop :=
  report ∈ state.codeReports ∧ Trace.inspectedCode report ∈ state.trace ∧ inspectCode code environment = .ok report

def producedCodeReport (execution : ActualRun) (observation : Nat × CodeReport) : Prop :=
  atFrame execution observation.1 fun frame environment =>
    observation.2 ∈ frame.after.state.codeReports.drop frame.before.state.codeReports.length ∧
    verifiedCodeReport frame.invocation.code environment frame.after.state observation.2
abbrev standardModel (execution : ActualRun) : CodeErrorHandling (Nat × CodeReport) Strategy where
  inScope := producedCodeReport execution
  complete := producedCodeReport execution
  hasHandlingSites := fun observation => observation.2.bodies ≠ []
  approved := fun observation strategy => strategy ∈ observation.2.strategies
  usedThroughout := fun observation strategy => (strategy.id,true) ∈ observation.2.conformance

def verifiedConfigurationReport (environment : Environment) (state : Machine) (report : ConfigurationReport) : Prop :=
  report ∈ state.configurationReports ∧ Trace.inspectedConfiguration report ∈ state.trace ∧ inspectConfiguration environment = .ok report

def producedConfigurationReport (execution : ActualRun) (observation : Nat × ConfigurationReport) : Prop :=
  atFrame execution observation.1 fun frame environment =>
    observation.2 ∈ frame.after.state.configurationReports.drop frame.before.state.configurationReports.length ∧
    verifiedConfigurationReport environment frame.after.state observation.2
abbrev j2eeModel (execution : ActualRun) : J2EEErrorPages (Nat × ConfigurationReport) ErrorCase PageKey where
  inScope := producedConfigurationReport execution
  j2ee := fun observation => ∃ configuration, observation.2.configuration = .j2ee configuration
  complete := producedConfigurationReport execution
  configured := fun observation key => key ∈ observation.2.configured
  possible := fun _ _ => False
  covers := fun _ _ => none

def verifiedCoverageReport (environment : Environment) (state : Machine) (report : CoverageReport) : Prop :=
  report ∈ state.coverageReports ∧ Trace.inspectedCoverage report ∈ state.trace ∧ inspectCoverage environment = .ok report

def producedCoverageReport (execution : ActualRun) (observation : Nat × CoverageReport) : Prop :=
  atFrame execution observation.1 fun frame environment =>
    observation.2 ∈ frame.after.state.coverageReports.drop frame.before.state.coverageReports.length ∧
    verifiedCoverageReport environment frame.after.state observation.2
abbrev j2eeCoverageModel (execution : ActualRun) : J2EEErrorPages (Nat × CoverageReport) ErrorCase PageKey where
  inScope := producedCoverageReport execution
  j2ee := fun observation => ∃ configuration, observation.2.configuration.configuration = .j2ee configuration
  complete := producedCoverageReport execution
  configured := fun observation key => key ∈ observation.2.configuration.configured
  possible := fun observation error => error ∈ observation.2.possible
  covers := fun observation error => (CheckedInput.lookupUnique Failure.unknownCase .ambiguousCase error observation.2.coverage).toOption
abbrev aspNetModel (execution : ActualRun) : ASPNETCustomErrors (Nat × ConfigurationReport) Audience where
  inScope := producedConfigurationReport execution
  aspNet := fun observation => ∃ mode redirect, observation.2.configuration = .aspNet mode redirect
  complete := producedConfigurationReport execution
  relevant := fun _ audience => audience = .remote
  enabled := fun observation audience => match observation.2.configuration with
    | .j2ee _ => none
    | .aspNet mode _ => some (enabled mode audience)

end CWE.ErrorHandlingPolicyRuntime
